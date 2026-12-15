"""Replay the two-label and visit-frequency lemmas with their original dependencies."""


from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LEAN = ROOT / "lean"
SRC = HERE / "ThresholdHC" / "Deep"
SPEC = HERE / "Statements.lean"
RECORD = HERE / "audit.json"
sys.path.insert(0, str(ROOT / "tools"))
import verify_project_axioms as project


BASE = HERE.parents[1] / "2026-12-15-revisits" / "lean"
PRIOR = BASE / "ThresholdHC" / "Revisits"


def modules():
    files = {".".join(p.relative_to(HERE).with_suffix("").parts): p
             for p in sorted(SRC.glob("*.lean"))}
    for path in sorted(PRIOR.glob("*.lean")):
        files[".".join(path.relative_to(BASE).with_suffix("").parts)] = path
    return files


def dependencies(files):
    edges = {}
    for name, path in files.items():
        code = project.strip_comments(path.read_text(encoding="utf-8"))
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", code):
            raise ValueError(f"Forbidden declaration or proof shortcut in {name}")
        imports = project.imports(code)
        for imp in imports:
            if imp not in files and not imp.startswith("Mathlib."):
                raise ValueError(f"Unexpected import {imp} of {name}")
        edges[name] = [imp for imp in imports if imp in files]
    return edges


def sources(files):
    paths = [*files.values(), SPEC, Path(__file__).resolve(), LEAN / "lean-toolchain",
             LEAN / "lake-manifest.json", LEAN / "lakefile.toml",
             ROOT / "tools/verify_project_axioms.py", ROOT / "tools/verify_blind_upper_components.py"]
    return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in paths}


def run(args, cwd, env, source=None):
    task = subprocess.run(args, cwd=cwd, env=env, input=source, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if task.returncode or project.SORRY_WARNING.search(task.stdout):
        raise ValueError(f"{args} failed or reported a placeholder\n{task.stdout}")
    return task.stdout


def prepare(out):
    clean = os.environ.copy()
    clean.setdefault("LEAN_NUM_THREADS", "1")
    clean.pop("LEAN_PATH", None)
    raw = run(["lake", "env", sys.executable, "-c",
               'import json, os; print(json.dumps(dict(os.environ)))'], LEAN, clean)
    env = json.loads(raw.splitlines()[-1])
    local = (LEAN / ".lake/build/lib/lean").resolve()
    deps = [(LEAN / p).resolve() for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *(p for p in deps if p != local)]))
    return env


def build(name, files, out, env):
    obj = out / (name.replace(".", "/") + ".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    root = BASE if name.startswith("ThresholdHC.Revisits.") else HERE
    text = run(["lean", "-o", str(obj), str(files[name].relative_to(root))], root, env)
    if text.strip():
        print(text.rstrip(), flush=True)
    print("Built", name, flush=True)


def replay(name, out, env):
    text = run(["leanchecker", "-v", name], out, env)
    if f"replaying {name}" not in text.splitlines():
        raise ValueError(f"Missing replay of {name}: {text}")
    print("Replayed", name, flush=True)


def audit(files, out, env):
    run(["lean", SPEC.name], HERE, env)
    names = sorted(files)
    text = run(["lean", "--stdin"], out, env, project.audit_source(names))
    report = project.validate_report(text, 0, len(names))
    instances = sorted(project.INSTANCE.findall(text))
    for name, scope, priority, kind in instances:
        if (not name.startswith(("ThresholdHC.Deep.", "ThresholdHC.Revisits.")) or kind == "orphan"
                or scope != "global" or int(priority) != project.DEFAULT_PRIORITY):
            raise ValueError(f"Unexpected exported instance {name}, {scope}, {priority}, {kind}")
    return {"modules": names, "report": report, "instances": [list(i) for i in instances],
            "definitions": dict(sorted(project.definition_fingerprints(text).items())),
            "sha256": sources(files)}


def main():
    files = modules()
    expected = json.loads(RECORD.read_text(encoding="utf-8"))
    if expected["sha256"] != sources(files):
        raise ValueError("Source set or bytes differ from this checkpoint")
    with tempfile.TemporaryDirectory() as work:
        out = Path(work).resolve()
        env = prepare(out)
        for name in TopologicalSorter(dependencies(files)).static_order():
            build(name, files, out, env)
            replay(name, out, env)
        fresh = audit(files, out, env)
        if expected != fresh:
            raise ValueError("Module list, definition fingerprints or axiom report changed")
        print("Exact types, definition fingerprints and kernel replay verified.")
        print(json.dumps(fresh["report"]))


if __name__ == "__main__":
    main()

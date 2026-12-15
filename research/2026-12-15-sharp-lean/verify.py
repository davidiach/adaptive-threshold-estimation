"""Rebuild the sharp-constant research proofs, check their types and replay the kernel."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = ROOT / "lean"
sys.path.insert(0, str(ROOT / "tools"))
import verify_project_axioms as project

BASE = ("ThresholdHC.Tier6.HardPairModel", "ThresholdHC.StoppingProgram.Bellman",
        "ThresholdHC.Genie.UniformMoments")
PREFIX = "ThresholdHC.SharpConstants."
RECORD = HERE / "audit.json"
STATEMENTS = HERE / "Audit.lean"


def modules():
    found = {}
    for path in sorted((HERE / "ThresholdHC").rglob("*.lean")):
        name = ".".join(path.relative_to(HERE).with_suffix("").parts)
        if not name.startswith(PREFIX):
            raise ValueError(f"Unexpected package module {name}")
        found[name] = path
    if not found:
        raise ValueError("No research modules")
    if STATEMENTS.name == "Core.lean":
        # Keep the standalone paper reproducible with or without the companion notes.
        needed = set()
        pending = [STATEMENTS]
        while pending:
            imports = project.imports(project.strip_comments(pending.pop().read_text(encoding="utf-8")))
            for name in imports:
                if name.startswith(PREFIX) and name not in needed:
                    needed.add(name)
                    pending.append(found[name])
        found = {name: path for name, path in found.items() if name in needed}
    for path in [*found.values(), STATEMENTS]:
        code = project.strip_comments(path.read_text(encoding="utf-8"))
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", code):
            raise ValueError(f"Forbidden declaration or proof shortcut in {path}")
    return found


def graph(files):
    edges = {}
    for name, path in files.items():
        imports = project.imports(project.strip_comments(path.read_text(encoding="utf-8")))
        for imp in imports:
            if imp not in files and imp not in BASE and imp != "Mathlib" and not imp.startswith("Mathlib."):
                raise ValueError(f"Unknown dependency {imp} of {name}")
        edges[name] = [imp for imp in imports if imp in files]
    return edges


def sources(files):
    paths = [*files.values(), STATEMENTS, HERE / "verify.py",
             LEAN / "lean-toolchain", LEAN / "lake-manifest.json", LEAN / "lakefile.toml",
             ROOT / "tools/verify_project_axioms.py", ROOT / "tools/verify_blind_upper_components.py"]
    paths += [LEAN / (name.replace(".", "/") + ".lean") for name in BASE]
    return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in paths}


def run(args, cwd=LEAN, env=None, source=None):
    task = subprocess.run(args, cwd=cwd, env=env, input=source, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if task.returncode or project.SORRY_WARNING.search(task.stdout):
        raise ValueError(f"{args} failed or reported a placeholder\n{task.stdout}")
    return task.stdout


def prepare(out):
    # Use an isolated output directory. In particular no research olean from
    # a previous run can satisfy an import or a kernel check.
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    if set(project.import_closure(BASE)) != set(BASE):
        raise ValueError("Project dependency closure changed")
    run(["lake", "build", *BASE], env=env)
    raw = run(["lake", "env", sys.executable, "-c",
               'import json, os; print(json.dumps(dict(os.environ)))'], env=env)
    env = json.loads(raw.splitlines()[-1])
    local = LEAN / ".lake/build/lib/lean"
    for name in BASE:
        path = Path(name.replace(".", "/") + ".olean")
        (out / path.parent).mkdir(parents=True, exist_ok=True)
        shutil.copyfile(local / path, out / path)
    deps = [(LEAN / p).resolve() for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *(p for p in deps if p != local.resolve())]))
    return env


def build(name, files, out, env):
    obj = out / (name.replace(".", "/") + ".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    text = run(["lean", "-o", str(obj), str(files[name].relative_to(HERE))], HERE, env)
    if text.strip():
        print(text.rstrip(), flush=True)
    print("Built", name, flush=True)


def rebuild(files, out, env, jobs):
    deps = TopologicalSorter(graph(files))
    deps.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while deps.is_active():
            ready = deps.get_ready()
            list(pool.map(lambda name: build(name, files, out, env), ready))
            deps.done(*ready)


def replay(name, out, env):
    text = run(["leanchecker", "-v", name], out, env)
    if f"replaying {name}" not in text.splitlines():
        raise ValueError(f"Kernel replay did not cover {name}: {text}")
    print("Replayed", name, flush=True)


def audit(files, out, env):
    # The paper-facing declarations are stated again with all hypotheses.
    # Run the repository's full constant traversal on this import closure.
    run(["lean", STATEMENTS.name], HERE, env)
    names = sorted([*files, *BASE])
    output = run(["lean", "--stdin"], out, env, project.audit_source(names))
    report = project.validate_report(output, 0, len(names))
    instances = project.INSTANCE.findall(output)
    expected_instances = [
        ("ThresholdHC.StoppingProgram.stopTree_fintype", "global", "1000", "data"),
        ("ThresholdHC.StoppingProgram.stopTree_nonempty", "global", "1000", "prop"),
        (PREFIX + "instIsProbabilityMeasureBoolOrientationLaw", "global", "1000", "prop"),
        (PREFIX + "TwoGaps.State._sizeOf_inst", "global", "1000", "data"),
        (PREFIX + "RevealedTree._sizeOf_inst", "global", "1000", "data"),
        (PREFIX + "Five.Pay._sizeOf_inst", "global", "1000", "data"),
        (PREFIX + "Five.Prior._sizeOf_inst", "global", "1000", "data"),
        (PREFIX + "Five.Fixed.Rule._sizeOf_inst", "global", "1000", "data"),
        (PREFIX + "infiniteFlowBits_probability", "global", "1000", "prop"),
        (PREFIX + "TwoGaps.law_probability", "global", "1000", "prop"),
    ]
    if STATEMENTS.name == "Core.lean":
        expected_instances = [item for item in expected_instances if ".Five." not in item[0]]
    if sorted(instances) != sorted(expected_instances):
        raise ValueError(f"Unexpected exported instances: {instances}")
    defs = project.definition_fingerprints(output)
    locked = project.read_lock(project.DEFINITION_LOCK)["definitions"]
    for name, fingerprint in defs.items():
        if PREFIX not in name and locked.get(name) != fingerprint:
            raise ValueError(f"Project definition differs from its lock: {name}")
    return {"modules": names, "report": report, "definitions": dict(sorted(defs.items())),
            "sha256": sources(files)}


def main():
    global STATEMENTS, RECORD
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--core", action="store_true", help="Check just the standalone paper")
    args = parser.parse_args()
    if args.core or (not RECORD.exists() and not STATEMENTS.exists()):
        STATEMENTS = HERE / "Core.lean"
        RECORD = HERE / "core.json"
    files = modules()
    expected = json.loads(RECORD.read_text(encoding="utf-8"))
    if expected["sha256"] != sources(files):
        raise ValueError("Source set or bytes differ from this research checkpoint")
    with tempfile.TemporaryDirectory() as work:
        out = Path(work).resolve()
        env = prepare(out)
        rebuild(files, out, env, args.jobs)
        fresh = audit(files, out, env)
        if expected != fresh:
            raise ValueError("Module list, definition fingerprints or axiom report changed")
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(lambda name: replay(name, out, env), fresh["modules"]))
        print("Exact types, definition fingerprints and kernel replay verified.")
        print(json.dumps(fresh["report"]))


if __name__ == "__main__":
    main()

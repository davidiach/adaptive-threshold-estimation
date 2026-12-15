"""Check the transfer to the countable-coin experiment, separately from Audit.lean.

By default Lake builds the historical project modules. --grouped reduces
cold imports by compiling their unchanged declaration bodies in two sections
of the dependency graph, with the frozen gap space still imported directly.
"""

import argparse
import json
import os
import re
import shutil
import tempfile
from pathlib import Path

import verify as v

TARGET = "ThresholdHC.Tier6.Full"
BRIDGE = v.PREFIX + "BridgePrefixes"
ADAPTER = "Tier6Adapter"
THEOREMS = ["creationLaw_eq_hiddenLikelihood", "tier6_realizes", "tier6_hasAdaptivePrefixes",
            "prefixMinimax_le_maximalRMSRisk", "prefixMinimax_le_minimaxRisk"]


def bridge_sources():
    files = v.modules()
    graph = v.graph(files)
    needed = {BRIDGE}
    for name in reversed(list(v.TopologicalSorter(graph).static_order())):
        if name in needed:
            needed.update(graph[name])
    source_map = json.loads((v.HERE / "audit.json").read_text())["sha256"]
    selected = {name: files[name] for name in needed}
    for path, digest in v.sources(selected).items():
        if source_map.get(path) != digest:
            raise ValueError(f"Different source from research audit: {path}")
    return selected


def historical_sources():
    """Group imports for the pinned project. Preserve every theorem and proof."""
    seen = {"ThresholdHC.Tier6.HardPairModel"}
    imports = seen.copy()
    sections = []

    def visit(name):
        if name in seen:
            return
        if not name.startswith("ThresholdHC."):
            imports.add(name)
            return
        seen.add(name)
        path = v.LEAN / (name.replace(".", "/") + ".lean")
        source = path.read_text(encoding="utf-8")
        for dep in re.findall(r"^import (\S+)", source, re.M):
            visit(dep)
        body = re.sub(r"^import .*\n", "", source, flags=re.M)
        # Recreate the scope boundary at the end of each original file.
        depth = len(re.findall(r"^(?:noncomputable )?(?:section|namespace)\b", body, re.M))
        depth -= len(re.findall(r"^end\b", body, re.M))
        if depth not in (0, 1):
            raise ValueError(f"Unexpected file scope in {name}")
        sections.append(f"-- {name}\nsection\n{body}\n" + "end\n"*(depth+1))

    visit(TARGET)
    if seen != set(v.project.import_closure((TARGET,))):
        raise ValueError("Historical import graph changed")
    source = "".join(f"import {m}\n" for m in sorted(imports)) + "\n" + "\n".join(sections)
    # Keep pathProb and stepProb in different modules as in the original build.
    cut = source.index("-- ThresholdHC.Proofs.Tier2.TranscriptBase\n")
    return {"HistoricalSetup": source[:cut], "Historical": "import HistoricalSetup\n"+source[cut:]}


def compile_source(name, source, out, env):
    path = out / (name + ".lean")
    path.write_text(source, encoding="utf-8")
    v.run(["lean", "-o", name + ".olean", path.name], out, env)
    v.replay(name, out, env)


def check_transfer(out, env):
    prefix = "ThresholdHC.SharpConstants.Bridge."
    check = """import Tier6Adapter
open MeasureTheory ThresholdHC.SharpConstants ThresholdHC.Tier6
example (μ : Measure Gap) [IsProbabilityMeasure μ] (B : ℝ) :
    ENNReal.ofReal (prefixMinimax μ B) ≤ minimaxRisk μ B :=
  Bridge.prefixMinimax_le_minimaxRisk μ B
"""
    check += "".join(f"#print axioms {prefix}{name}\n" for name in THEOREMS)
    result = v.run(["lean", "--stdin"], out, env, check)
    for name in THEOREMS:
        match = re.search(re.escape(prefix+name) + r"' depends on axioms:\s*\[([^\]]*)\]", result)
        if not match or not {s.strip() for s in match[1].split(",")} <= {
                "propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected axiom report for {name}: {result}")
    print(result.rstrip())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grouped", action="store_true")
    args = parser.parse_args()
    files = bridge_sources()
    source = (v.HERE / (ADAPTER + ".lean")).read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory() as work:
        out = Path(work).resolve()
        env = v.prepare(out)
        v.rebuild(files, out, env, 1)
        if args.grouped:
            for name, body in historical_sources().items():
                compile_source(name, body, out, env)
            source = source.replace("import "+TARGET+"\n", "import Historical\n")
        else:
            clean = os.environ.copy()
            clean.pop("LEAN_PATH", None)
            v.run(["lake", "build", TARGET], env=clean)
            # Keep all modules under a single ThresholdHC search root.
            local = v.LEAN / ".lake/build/lib/lean"
            for name in v.project.import_closure((TARGET,)):
                stem = Path(name.replace(".", "/"))
                (out / stem.parent).mkdir(parents=True, exist_ok=True)
                for artifact in (local / stem.parent).glob(stem.name + ".*"):
                    if artifact.name.split(".")[1] in {"olean", "ir"}:
                        shutil.copyfile(artifact, out / stem.parent / artifact.name)
        compile_source(ADAPTER, source, out, env)
        check_transfer(out, env)


if __name__ == "__main__":
    main()

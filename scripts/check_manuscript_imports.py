#!/usr/bin/env python3
"""Check the manuscript's source and isolated compiled import graphs.

Run after building Results in the configured workspace. The separate kernel
replay and theorem dependency audits establish different properties.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from scripts.build_lean_modules import target_closure
from scripts.replay_lean_modules import parse_inventory

STATEMENT = "MainTheoremStatement"
RESULTS = "SingularValueBounds.Manuscript.Results"


def name_key(name: str) -> str:
    """Encode ordinary string-component project names as in ModuleReplay."""
    return "".join(f"s{len(part.encode('utf-8'))}:{part}" for part in name.split("."))


def sources(root: Path) -> dict[str, Path]:
    paths = {STATEMENT: root / "MainTheoremStatement.lean"}
    directory = root / "lean/SingularValueBounds/Manuscript"
    for path in sorted(directory.rglob("*.lean")):
        parts = path.relative_to(root / "lean").with_suffix("").parts
        if any("." in part for part in parts):
            raise ValueError(f"Ambiguous source path: {path}")
        paths[".".join(parts)] = path
    if RESULTS not in paths:
        raise ValueError(f"Missing manuscript entry point: {RESULTS}")
    for path in paths.values():
        if not path.is_file() or path.resolve() != path:
            raise ValueError(f"Expected regular source without symlinks: {path}")
    return paths


def check(paths: dict[str, Path], library: Path, trusted: set[str], report: dict) -> None:
    project = {name_key(name): name for name in paths}
    if not trusted or project.keys() & trusted:
        raise ValueError("Missing trusted inventory or project module in trusted inventory")

    def local_edges(record: dict, label: str) -> set[str]:
        edges = set()
        for key, display in record["imports"]:
            if key in project:
                edges.add(project[key])
            elif key not in trusted:
                raise ValueError(f"Forbidden {label} import: {display}")
        return edges

    headers = {Path(item["path"]): item for item in report["source"]}
    if len(headers) != len(report["source"]) or headers.keys() != set(paths.values()):
        raise ValueError("Missing, duplicate or unexpected source headers")
    graph = {name: local_edges(headers[path], f"source ({name})") for name, path in paths.items()}
    reachable = target_closure(graph, [RESULTS])
    if missing := graph.keys() - reachable.keys():
        raise ValueError(f"Unreachable manuscript sources: {sorted(missing)}")

    compiled = {}
    for item in report["compiled"]:
        key = item["key"]
        if key in trusted:
            continue
        if key not in project:
            raise ValueError(f"Forbidden compiled module: {item['name']}")
        name = project[key]
        if name in compiled:
            raise ValueError(f"Duplicate compiled module: {name}")
        expected = library.joinpath(*name.split(".")).with_suffix(".olean")
        if not expected.is_file() or Path(item["path"]).resolve() != expected:
            raise ValueError(f"Unexpected compiled artifact path: {name}")
        compiled[name] = item
    if missing := graph.keys() - compiled.keys():
        raise ValueError(f"Missing compiled modules: {sorted(missing)}")
    for name, item in compiled.items():
        if local_edges(item, f"compiled ({name})") != graph[name]:
            raise ValueError(f"Source and compiled project imports differ: {name}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--worker", type=Path, default=ROOT / "lean/Verification/ModuleReplay.lean")
    parser.add_argument("--checker", type=Path, default=ROOT / "lean/Verification/ManuscriptImports.lean")
    args = parser.parse_args()
    work = args.work_dir.resolve()
    if work.is_relative_to(ROOT):
        raise SystemExit("Expected an external Lean workspace.")
    paths = sources(ROOT)
    elan = os.environ.get("SVB_ELAN_BIN", str(Path.home() / ".elan/bin/elan"))
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    installed = subprocess.check_output([elan, "toolchain", "list"], text=True)
    if toolchain not in {line.split()[0] for line in installed.splitlines() if line.split()}:
        raise SystemExit("Pinned Lean toolchain unavailable. No download attempted.")
    command = [elan, "run", toolchain]
    env = os.environ.copy()
    if not env.get("LEAN_PATH"):
        env["LEAN_PATH"] = subprocess.check_output(
            command + ["lake", "env", "printenv", "LEAN_PATH"], cwd=work, text=True).strip()

    def run(worker: Path, *arguments: str):
        return json.loads(subprocess.check_output(
            command + ["lean", "--run", str(worker.resolve()), "--", *arguments],
            cwd=work, env=env, text=True))

    inventory = run(args.worker, "inventory")
    parse_inventory(inventory)
    trusted = set(inventory["modules"])
    del inventory
    report = run(args.checker, *map(str, paths.values()))
    check(paths, work / ".lake/build/lib/lean", trusted, report)
    print(f"MANUSCRIPT_IMPORTS_COMPLETE {len(paths)} project modules including the statement, "
          f"{len(report['compiled']) - len(paths)} pinned modules in the isolated closure")


if __name__ == "__main__":
    main()

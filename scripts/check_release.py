#!/usr/bin/env python3
"""Check a release offline. No Lean installation or Git checkout is needed."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LIBS = ("Intersective", "Squares", "Extended", "ExternalPNT")
PAPER = ROOT / "paper/Intersective_Polynomials.tex"
ORIGINAL = "archive/2026-10-14/Polynomial_VdC_Power_Quasipolynomial_Dichotomy.pdf"


def require(condition, reason):
    if not condition:
        sys.exit(reason)


def check_hashes():
    paths = set()
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        expected, rel = line.split("  ", 1)
        file = (ROOT / rel).resolve()
        require(ROOT in file.parents and file.is_file(), f"Missing or invalid path {rel}")
        require(rel not in paths, f"Duplicate entry {rel}")
        require(sha256(file.read_bytes()).hexdigest() == expected, f"Changed file {rel}")
        paths.add(rel)
    require(ORIGINAL in paths and PAPER.relative_to(ROOT).as_posix() in paths,
            "The manuscript and archive must both be in the manifest.")
    print(f"{len(paths)} files match the checksum manifest.")
    return paths


def check_main_results():
    """Compare the introduction, the table and the individual Lean entry points."""
    intro = PAPER.read_text().split(r"\section{Notation and conventions}")[0]
    kinds = re.findall(r"\\begin\{(thm|cor)\}", intro)
    require(kinds, "Missing introduction")
    count = Counter()
    labels, modules = [], []
    for kind in kinds:
        count[kind] += 1
        if kind == "thm":
            labels.append(f"Theorem {count[kind]}")
            modules.append(f"Theorem{count[kind]}")
        else:
            labels.append(f"Corollary 1.{count[kind]}")
            modules.append(f"Corollary1{count[kind]}")
    readme = (ROOT / "README.md").read_text()
    rows = [s for s in readme.splitlines() if "](Intersective/Results/" in s]
    require(len(rows) == len(labels), "Check the main results table")
    for row, label, module in zip(rows, labels, modules):
        require(row.startswith(f"| **{label}** |") and
                f"](Intersective/Results/{module}.lean)" in row,
                f"Wrong row or Lean entry point for {label}")
    sources = {p.stem for p in (ROOT / "Intersective/Results").rglob("*.lean")}
    require(sources == set(modules), "Results folder differs from the manuscript")
    imports = re.findall(r"^import Intersective\.Results\.(\w+)$",
                         (ROOT / "Intersective/Introduction.lean").read_text(), re.M)
    require(imports == modules, "Check the imports of Intersective.Introduction")
    print(f"All {len(modules)} main results match the manuscript order and Lean files.")


def check_proofs(files):
    sources = [ROOT / "Intersective.lean"]
    for lib in LIBS:
        sources.extend((ROOT / lib).rglob("*.lean"))
    names = {}
    for path in sources:
        rel = path.relative_to(ROOT)
        require(rel.as_posix() in files, f"Unlisted source {rel}")
        names[".".join(rel.with_suffix("").parts)] = path
    pending, reached = ["Intersective"], set()
    while pending:
        mod = pending.pop()
        if mod in reached:
            continue
        require(mod in names, f"Missing module {mod}")
        reached.add(mod)
        for dep in re.findall(r"^(?:public +)?(?:meta +)?import +(?:all +)?([\w.]+)",
                              names[mod].read_text(), re.M):
            if dep.split(".")[0] in LIBS:
                pending.append(dep)
    require(reached == names.keys(), f"Unimported files {names.keys() - reached}")
    replay = (ROOT / "verification/Replay.txt").read_text().splitlines()
    modules = [s[len("replaying "):] for s in replay if s.startswith("replaying ")]
    require(Counter(modules) == Counter(reached), "Replay coverage differs from source tree.")
    require(len(replay) == len(modules), "Unexpected diagnostics in the replay report.")
    audit = (ROOT / "verification/Audit.txt").read_text()
    require(audit.startswith(f"Imported {len(reached)} project modules.\nPassed."),
            "Audit total differs from source tree.")
    require("error:" not in audit and "sorryAx" not in audit, "Audit failure")
    results = [f"theorem_{i}" for i in range(1, 7)]
    results += ["corollary_1_1", "corollary_1_2", "corollary_1_2_iv"]
    for theorem in results:
        full = "Intersective.Paper." + theorem
        require(full + " uses [" in audit, f"No proof path for {full}")
        require(f"'{full}' depends on axioms: [propext, Classical.choice, Quot.sound]" in audit,
                f"Check the axioms for {full}")
    print(f"All {len(reached)} library modules occur in the root import graph and replay log.")


def check_links(files):
    target = "https://github.com/lottan18/intersective-vdc/blob/main/" + ORIGINAL
    require(r"\href{" + target + "}" in PAPER.read_text(), "Check the October PDF link.")
    for name in files:
        if not name.endswith(".md"):
            continue
        md = ROOT / name
        for url in re.findall(r"\]\(([^)\n]+)\)", md.read_text()):
            path = url.partition("#")[0]
            if path and "://" not in path:
                require((md.parent / path).exists(), f"Broken link in {name} to {url}")
    print("Local Markdown destinations and the October PDF path agree.")


if __name__ == "__main__":
    release = check_hashes()
    check_main_results()
    check_proofs(release)
    check_links(release)

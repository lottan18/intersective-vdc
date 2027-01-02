#!/usr/bin/env python3
"""Check a release offline. If pypdf is installed, also inspect the PDF links and labels."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LIBS = ("Intersective", "Squares", "Extended", "ExternalPNT")
PAPER = "paper/Intersective_Polynomials.pdf"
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
    require(ORIGINAL in paths and PAPER in paths,
            "The manuscript and archive must both be in the manifest.")
    require(not any(f.lower().endswith(".tex") for f in paths), "Release the manuscript as PDF only.")
    print(f"{len(paths)} files match the checksum manifest.")
    return paths


def check_pdf(readme, results):
    """Use the PDF's hyperlink destinations to order statements on the same page."""
    try:
        from pypdf import PdfReader
    except ImportError:
        print("Install pypdf to check PDF destinations and the archive link.")
        return
    pdf = PdfReader(ROOT / PAPER)
    require(f"| **Current draft** | {len(pdf.pages)} | [PDF]({PAPER})" in readme,
            "Check the current PDF link and page count.")
    positions = []
    for key, dest in pdf.named_destinations.items():
        match = re.fullmatch(r"(thm|cor)\.(\d+(?:\.\d+)?)", key)
        if match:
            kind = "Theorem" if match[1] == "thm" else "Corollary"
            page = pdf.get_destination_page_number(dest) + 1
            positions.append((page, -dest.top, f"{kind} {match[2]}"))
    require([(label, page) for page, _, label in sorted(positions)] == results,
            "README results differ from the PDF labels, order or pages.")
    target = "https://github.com/lottan18/intersective-vdc/blob/main/" + ORIGINAL
    require(any(ref.get_object().get("/A", {}).get("/URI") == target
                for page in pdf.pages for ref in page.get("/Annots", [])),
            "Check the October draft link in the PDF.")
    print("The PDF labels, pages and archive link agree with the release.")


def check_main_results():
    """Check each README entry against its Lean file, declaration and import."""
    readme = (ROOT / "README.md").read_text()
    rows = [s for s in readme.splitlines() if "](Intersective/Results/" in s]
    require(rows, "Missing results table")
    modules, results, declarations = [], [], []
    for row in rows:
        match = re.match(r"^\| \*\*((Theorem|Corollary) ([\d.]+))\*\* \| [^|]+ \| \[(\d+)\]", row)
        require(match, f"Check the result row {row}")
        label, kind, number, page = match.groups()
        module = kind + number.replace(".", "")
        name = kind.lower() + "_" + number.replace(".", "_")
        path = f"Intersective/Results/{module}.lean"
        require(f"[{page}]({PAPER}#page={page})" in row and f"[`{module}.lean`]({path})" in row,
                f"Wrong page link or Lean entry point for {label}")
        source = (ROOT / path).read_text()
        require(f"# {label} " in source and re.search(rf"^theorem (?:Paper\.)?{name}\b", source, re.M),
                f"Check the heading and declaration in {path}")
        modules.append(module)
        declarations.append(name)
        results.append((label, int(page)))
    declarations.append("corollary_1_3_iv")
    sources = {p.stem for p in (ROOT / "Intersective/Results").rglob("*.lean")}
    require(sources == set(modules) and len(sources) == len(rows), "Check the results folder")
    imports = re.findall(r"^import Intersective\.Results\.(\w+)$",
                         (ROOT / "Intersective/Introduction.lean").read_text(), re.M)
    require(imports == modules, "Check the imports of Intersective.Introduction")
    print(f"All {len(modules)} main results match the README and Lean files.")
    check_pdf(readme, results)
    return declarations


def check_proofs(files, results):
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
    for theorem in results:
        full = "Intersective.Paper." + theorem
        require(full + " uses [" in audit, f"No proof path for {full}")
        require(f"'{full}' depends on axioms: [propext, Classical.choice, Quot.sound]" in audit,
                f"Check the axioms for {full}")
    print(f"All {len(reached)} library modules occur in the root import graph and replay log.")


def check_links(files):
    for name in files:
        if not name.endswith(".md"):
            continue
        md = ROOT / name
        for url in re.findall(r"\]\(([^)\n]+)\)", md.read_text()):
            path = url.partition("#")[0]
            if path and "://" not in path:
                require((md.parent / path).exists(), f"Broken link in {name} to {url}")
    print("All local Markdown links resolve.")


if __name__ == "__main__":
    release = check_hashes()
    results = check_main_results()
    check_proofs(release, results)
    check_links(release)

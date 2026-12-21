"""Generate or verify the complete source theorem index and Lean axiom audit."""

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
modules = {
    "Summary": "Common ratio criterion, exact ratios, lag spectrum, reference schedules and early completion",
    "Automatic": "Load tracking, fork decisions, stationary queues, timing, retries and periodic counts",
    "Migration": "Directed moves, sparse growth, aligned visits and capacity limits",
    "Pairwise": "Fixed increments, hierarchy, propagation and sharp two-tick cap",
    "Dynamic": "Wake placement, observable deficit and interval inequalities",
    "Fluid": "Weighted GPS and weighted mean inequalities",
    "Linux": "Fixed-tick rounds, exact spectrum, variable turns and measurement arithmetic",
    "Counterexample": "Strict choices, single refund, short-client lag and lateness",
    "Bound": "Virtual deadline cutoff potential and service inequalities",
    "Pair": "Inherited lag on a new request",
    "Envelope": "Historical maximum and current-request estimates",
    "Population": "Two- and three-client upper estimates",
    "Vector": "Fixed shares, cutoff accounting and one distinguished error",
    "Turns": "First-round lag under overlong turns",
    "Solution": "Palomar comparison statements",
}


def require(ok, msg):
    if not ok:
        sys.exit(msg)


def declarations():
    seen = set()
    for name in modules:
        stack = []
        file = "Palomar/Solution.lean" if name == "Solution" else f"EEVDF/{name}.lean"
        for line_no, line in enumerate((root / file).read_text().splitlines(), 1):
            # This project uses named namespaces and one declaration per line.
            words = line.split()
            if not words:
                continue
            if words[0] == "namespace":
                stack.append(words[1])
            elif words[0] == "end":
                require(
                    stack and stack.pop() == words[1], f"Namespace mismatch in {file}"
                )
            elif words[0] in {"theorem", "lemma"}:
                full = ".".join(stack + [words[1]])
                require(full not in seen, "Duplicate theorem " + full)
                seen.add(full)
                yield name, file, line_no, full
            elif re.match(
                r"^\s*(?:(?:private|protected|noncomputable)\s+)+(theorem|lemma)\b",
                line,
            ):
                sys.exit(f"Extend the declaration parser for {file} line {line_no}")
        require(not stack, f"Unclosed namespace in {file}")


def check_sources(rows):
    sources = sorted((root / "EEVDF").rglob("*.lean"))
    names = {p.stem for p in sources}
    require(
        names == set(modules) - {"Solution"} | {"Defs"}, "Update the module catalogue"
    )
    imports = {
        str(p.relative_to(root).with_suffix("")).replace("/", ".") for p in sources
    }
    entry = (root / "EEVDF.lean").read_text()
    require(
        set(re.findall(r"^public import (\S+)", entry, re.MULTILINE)) == imports,
        "Check EEVDF.lean imports",
    )
    audit = (root / "scripts/Audit.lean").read_text()
    require(
        set(re.findall(r"^import all (\S+)", audit, re.MULTILINE))
        == imports | {"EEVDF", "Palomar.Solution"},
        "Check the audit imports",
    )
    for p in [*sources, root / "EEVDF.lean", root / "Palomar/Solution.lean"]:
        require(
            not re.search(
                r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b",
                p.read_text(),
            ),
            f"Unexpected proof shortcut in {p}",
        )

    challenge = (root / "Palomar/Challenge.lean").read_text()
    solution = (root / "Palomar/Solution.lean").read_text()
    defs = (root / "EEVDF/Defs.lean").read_text()
    prefix = "@[expose] public section"
    require(
        challenge.split(prefix)[1].split("open EEVDF EEVDF.Summary")[0].strip()
        == defs.split(prefix)[1].strip(),
        "Model definitions differ",
    )
    require(
        re.findall(r"^(?:public )?import (\S+)", challenge, re.MULTILINE) == ["Std"],
        "Check Challenge imports",
    )
    config = json.loads((root / "Palomar/comparator.json").read_text())
    pattern = r"^theorem \w+\b.*? :=(?= by sorry$|$)"
    claims = re.findall(pattern, challenge, re.MULTILINE | re.DOTALL)
    require(
        claims == re.findall(pattern, solution, re.MULTILINE | re.DOTALL),
        "Statement mismatch",
    )
    targets = [row[3] for row in rows if row[0] == "Solution"]
    require(
        len(claims) == len(targets) == challenge.count("by sorry"),
        "Check Challenge targets",
    )
    require(
        config["theorem_names"] == targets, "Comparator targets differ from Solution"
    )
    metadata = (root / "Palomar/formalization.yaml").read_text()
    require(
        re.findall(r"^      lean: (\S+)$", metadata, re.MULTILINE) == targets,
        "Check metadata alignment",
    )
    require(
        metadata.count("      module: Palomar.Solution\n") == len(targets),
        "Check metadata modules",
    )


def theorem_index(rows):
    index = [
        "# Lean theorem index",
        "",
        (
            "[Result map](results.md) · [Models](../EEVDF/Defs.lean) · [Library](../EEVDF.lean) · "
            "[Challenge](../Palomar/Challenge.lean) · [Axiom dependencies](audit.txt)"
        ),
        "",
        (
            "The links point to declarations. Expand a module to read the statements in its source notation. "
            "The [verification guide](verification.md) describes the checks."
        ),
        "",
        "| Module | Subject |",
        "| --- | --- |",
    ]
    for name, purpose in modules.items():
        index.append(f"| [{name}](#{name.lower()}) | {purpose} |")
    for name in modules:
        items = [row for row in rows if row[0] == name]
        path = items[0][1]
        index.extend(
            [
                "",
                f"## {name}",
                "",
                " · ".join(
                    f"[`{full.removeprefix('EEVDF.')}`](../{file}#L{line})"
                    for _, file, line, full in items
                ),
                "",
                f"<details><summary>Statements in {path}</summary>",
                "",
                "```lean",
            ]
        )
        lines = (root / path).read_text().splitlines()
        for _, _, line, full in items:
            src = "\n".join(lines[line - 1 :])
            match = re.match(
                r"(?:theorem|lemma) (\w+)\b.*?(?= :=(?: by\b|$))",
                src,
                re.MULTILINE | re.DOTALL,
            )
            require(match and "\ntheorem " not in match[0], f"Cannot read {full}")
            index.extend([match[0].replace(" " + match[1], " " + full, 1), ""])
        index[-1:] = ["```", "", "</details>"]
    return "\n".join(index) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", action="store_true", help="refresh the theorem index and axiom log"
    )
    args = parser.parse_args()
    rows = list(declarations())
    check_sources(rows)
    output = subprocess.check_output(
        ["lake", "env", "lean", "scripts/Audit.lean"], cwd=root, text=True
    )
    axioms = dict(line.split("\t") for line in output.splitlines())
    log = "".join(f"{name}\t{axioms[name]}\n" for _, _, _, name in rows)
    for path, text in [
        ("docs/theorems.md", theorem_index(rows)),
        ("docs/audit.txt", log),
    ]:
        dest = root / path
        if args.write:
            dest.write_text(text)
        else:
            require(dest.read_text() == text, f"Out of date: {path}")
    print(
        "Verified statements, model definitions, theorem index and axiom dependencies."
    )


if __name__ == "__main__":
    main()

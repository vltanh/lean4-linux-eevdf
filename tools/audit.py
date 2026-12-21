"""Generate or verify the complete source theorem index and Lean axiom audit."""
from pathlib import Path
import argparse
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
modules = {
    "Summary": "Common ratio criterion, five specializations, lag spectrum, two references and early completion",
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
}

def require(ok, msg):
    if not ok:
        sys.exit(msg)

def declarations():
    files = {p.stem for p in (root / "EEVDF").glob("*.lean")}
    require(files == set(modules), "Update the module catalogue in tools/audit.py")
    seen = set()
    for name in modules:
        stack = []
        file = f"EEVDF/{name}.lean"
        for line_no, line in enumerate((root / file).read_text().splitlines(), 1):
            # This project uses named namespaces and one declaration per line.
            words = line.split()
            if not words:
                continue
            if words[0] == "namespace":
                stack.append(words[1])
            elif words[0] == "end":
                require(stack and stack.pop() == words[1], f"Namespace mismatch in {file}")
            elif words[0] in {"theorem", "lemma"}:
                full = ".".join(stack + [words[1]])
                require(full not in seen, "Duplicate theorem " + full)
                seen.add(full)
                yield name, file, line_no, full
            elif re.match(r"^\s*(?:(?:private|protected|noncomputable)\s+)+(theorem|lemma)\b", line):
                sys.exit(f"Extend the declaration parser for {file} line {line_no}")
        require(not stack, f"Unclosed namespace in {file}")

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true", help="refresh tracked audit files")
    args = ap.parse_args()
    rows = list(declarations())
    audit = "import EEVDF\n" + "".join(f"#print axioms {r[3]}\n" for r in rows)
    index = [
        "# Lean theorem index", "",
        f"All {len(rows)} named theorems in {len(modules)} project modules are imported by "
        "[EEVDF.lean](EEVDF.lean) and inspected in [Audit.lean](Audit.lean). "
        "Use [the research overview](paper/overview.pdf) for the assumptions and "
        "[the full volume](paper/eevdf_fairness.pdf) for the mathematical proofs.",
        "",
        "## How to read the proofs", "",
        "Start with [Summary.lean](EEVDF/Summary.lean). Its service pairs list the target first "
        "and the peer second. For a multiplier p/q with q positive, `Admits` means that "
        "q times peer service minus p times target service has a finite upper bound. "
        "The proof uses integer units local to each model.", "",
        "| Result | Input to the formal argument | Established separately |",
        "|---|---|---|",
        "| Automatic transfers | Counts per visit and the alternating tick pattern | Kernel reduction, timing and integer load return in C and Python |",
        "| Stationary splits | Load bands, burst and subsequent checks, bounded local service error | Derivation of the error recurrence and the local tag spread in the paper |",
        "| Fixed queue and hierarchy | Integer grants, specified group conversion and tie convention | General tree induction and exact fixed-tie residue argument in the paper |",
        "| Directed moves | Complete cycles with bounded phases | Source paths and transfer order in the C replay |",
        "| Changing workloads | Pair projection, scaled roster and peak inequalities | Busy-interval argument, matching lower schedules and continuous time in the paper |",
        "| Single-queue lag | Equal-start prefixes in the 32-peer recurrence | Source extraction, general weights and timing model |",
        "| Original algorithm | Actual-use request recurrence and scaled cutoff inequalities | General extremal constructions and continuous-time reduction |",
        "",
        "The [axiom log](audit.txt) lists each theorem separately. The checker allows only "
        "`propext`, `Classical.choice` and `Quot.sound`. It does not verify a compiler, "
        "the complete Linux kernel or the statistical representativeness of the experiments.",
        "",
        "## Jump to a proof", "",
    ]
    for name, purpose in modules.items():
        items = [r for r in rows if r[0] == name]
        index += [f"### [{name}.lean](EEVDF/{name}.lean) ({len(items)})", "", purpose + ".", ""]
        index += [" · ".join(f"[`{t.removeprefix('EEVDF.')}`]({path}#L{num})"
                            for _, path, num, t in items), ""]
    index += ["## Reproduction", "",
              "Run `sh check-all.sh --lean-only` to rebuild and compare the index and axiom log. "
              "After an intentional source change run `python3 tools/audit.py --write` and inspect the diff. "
              "Use `sh check-all.sh` to include all replays and archived measurements.", ""]
    def sync(path, content):
        dest = root / path
        if args.write:
            dest.write_text(content)
        else:
            require(dest.read_text() == content, f"Out of date: {path}")
    sync("Audit.lean", audit)
    sync("FORMALIZATION.md", "\n".join(index))
    subprocess.run(["lake", "build"], cwd=root, check=True)
    log = subprocess.check_output(["lake", "env", "lean", "Audit.lean"], cwd=root, text=True)
    lines = log.splitlines()
    require(len(lines) == len(rows), "Unexpected number of audit records")
    for (_, _, _, name), line in zip(rows, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(re.escape(f"'{name}' depends on axioms: ") + r"\[(.*)\]", line)
        require(match and set(match[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"},
                "Unexpected dependency or declaration: " + line)
    sync("audit.txt", log)
    print(f"Verified {len(rows)} named theorems in {len(modules)} modules.")

if __name__ == "__main__":
    main()

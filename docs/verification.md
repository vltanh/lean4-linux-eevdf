# Verification

## Lean

Run from the repository root with Elan, Python 3.10 or later and a Linux environment that supports bubblewrap. The [toolchain](../lean-toolchain) pins Lean and Std to `v4.37.1`. The [Lake project](../lakefile.toml) has no external Lean package dependencies.

```sh
sh scripts/check.sh --lean-only
lake env lake comparator --config=Palomar/comparator.json
```

The first command runs `lake build` and `python3 scripts/check_sync.py`. The [Challenge](../Palomar/Challenge.lean) imports Std and uses `by sorry` for the comparison targets. Warnings in that file are expected. The [Solution](../Palomar/Solution.lean) imports the proof library. Lake Comparator checks that the independently elaborated statements agree and replays the proofs with Lean and NanoDa.

| Check | Scope |
| --- | --- |
| [Audit.lean](../scripts/Audit.lean) | Traverses the axiom dependencies of the library and Solution, including private declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| [check_sync.py](../scripts/check_sync.py) | Checks the library imports, model definitions, Challenge and Solution signatures, comparison targets and metadata alignment. Scans the library and Solution for placeholders and proof shortcuts. Runs the audit and checks the generated files. |
| [Theorem index](theorems.md) and [axiom log](audit.txt) | The index lists source locations and statements. The log gives axiom dependencies by declaration. The [result map](results.md) explains which steps rely on paper arguments or on experiments. |

After editing the Lean sources, run `lake build` and `python3 scripts/check_sync.py --write` to regenerate the index and log. Run the checks above on the resulting tree.

## Replays and archives

Use a 64-bit Linux host, a GNU C11 compiler, a POSIX shell, `diff` and Python with assertions enabled. The full check includes the Lean build and audit. It runs Linux functions in userspace, compares independent service calculations, checks the request simulators and recomputes statistics from the archives. It leaves the host scheduling policy alone and starts no live trials.

```sh
sh scripts/check.sh
```

The [downloader](../scripts/linux_sources.py) reads Linux stable v6.18.64 inputs from the [replay](../linux/replay/sources.sha256) and [load balancing](../linux/automatic/sources.sha256) manifests. Each driver verifies its inputs with SHA-256. For an offline run with the pinned toolchain installed, supply a local tree containing those paths.

```sh
sh scripts/check.sh --source /path/to/linux-6.18.64
```

The drivers write to fresh directories under `.lake/replays/`. A differing output fails the check and leaves the files available for inspection. The [study guides](layout.md#reproduction-by-study) describe individual checks, assumptions of the source adapters and optional live experiments.

## Manuscripts

Use pdfLaTeX with AMS, geometry, booktabs, TikZ and hyperref, plus [PyMuPDF](https://pypi.org/project/PyMuPDF/1.26.6/) 1.26.6. Run the following in an environment with those dependencies installed.

```sh
sh scripts/paper.sh
```

The [build](../scripts/paper.sh) copies the sources and plot inputs into a fresh directory under `.lake/paper/` and runs pdfLaTeX until the cross-references have settled. It checks the final logs for warnings and overfull boxes. The [assembler](paper/assemble.py) joins the papers, resolves internal destinations, adds the reading guide and checks the links, page geometry and outline. The script prints the path to the collected PDF. The Linux replays check the archived plot inputs.

## Palomar

| Field | Value |
| --- | --- |
| Repository | [vltanh/lean4-linux-eevdf](https://github.com/vltanh/lean4-linux-eevdf) |
| Project root | `.` |
| Comparator configuration | [Palomar/comparator.json](../Palomar/comparator.json) |
| Formalization metadata | [Palomar/formalization.yaml](../Palomar/formalization.yaml) |
| Statement module | `Palomar.Challenge` |
| Proof module | `Palomar.Solution` |
| Compared namespace | `EEVDFClaim` |

[Lean Action CI](../.github/workflows/lean.yml) builds the proofs and papers, checks the audit and runs Comparator. A manual run includes the scheduler replays. The separate [mechanical preflight](../.github/workflows/palomar-preflight.yml) is manual and uses the [pinned Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/d066dabad07f4926a9cc6e51c0a69424d3305af0) in full mode on a publicly accessible commit. It does not register a submission.

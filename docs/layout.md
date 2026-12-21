# Repository layout

Import [EEVDF](../EEVDF.lean) for the library. Start with the [overview](paper/overview.pdf) for the mathematical argument or [Summary.lean](../EEVDF/Summary.lean) for the main comparisons.

| Path | Contents |
| --- | --- |
| [EEVDF/Defs.lean](../EEVDF/Defs.lean) | Observation families, transitions, request heads and service comparisons |
| [EEVDF/](../EEVDF/) | Proofs, organized by the model they use |
| [Palomar/](../Palomar/) | Independent statements, proof imports, Comparator configuration and formalization metadata |
| [docs/paper/](paper/) | Overview, collected volume, individual studies, LaTeX and plot inputs |
| [docs/figures/](figures/) | Visit pattern for the automatic rotation |
| [docs/results.md](results.md) | Manuscript results, hypotheses, proof coverage and observations |
| [docs/theorems.md](theorems.md) | Exact Lean statements grouped by module, with links to the proof sources |
| [docs/prior-work.md](prior-work.md) | Scheduling literature, Linux discussions, formalizations and the historical deadline argument |
| [scripts/](../scripts/) | Proof audit, statement checks, theorem index generation, replay setup and manuscript build |

## Reproduction by study

| Study | Proof modules | Supporting evidence |
| --- | --- | --- |
| [A. Automatic balancing](paper/automatic_eevdf.pdf) | [Automatic](theorems.md#automatic), [Summary](theorems.md#summary) | [Balance clocks, load estimates, local decisions and unpinned counters](../linux/automatic/README.md) |
| [B. Migration and hierarchy](paper/pairwise_eevdf.pdf) | [Migration](theorems.md#migration), [Pairwise](theorems.md#pairwise) | [Transfer paths, fixed charges, group counts and affinity experiments](../linux/pairwise/README.md) |
| [C. Changing workloads](paper/dynamic_eevdf.pdf) | [Dynamic](theorems.md#dynamic), [Fluid](theorems.md#fluid) | [Wake schedules, rational certificates and GPS backlog](../linux/dynamic/README.md) |
| [D. Recurring lag](paper/linux_eevdf.pdf) | [Linux](theorems.md#linux) | [Shared source adapter, tick traces and interval measurements](../linux/README.md) |
| [E. Early completion](paper/eevdf_ams.pdf) | [Counterexample](theorems.md#counterexample), [Pair](theorems.md#pair), [Bound](theorems.md#bound), [Envelope](theorems.md#envelope), [Population](theorems.md#population), [Vector](theorems.md#vector), [Turns](theorems.md#turns) | [Simulators, exact arithmetic and worker measurements](../experiments/README.md) |

[Verification](verification.md) · [Credits](CREDITS.md)

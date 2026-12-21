# Sharp service bounds for EEVDF with early completion

[Read the AMS manuscript](paper/eevdf_ams.pdf) · [LaTeX](paper/eevdf_ams.tex) · [Lean index](EEVDF.lean) · [28-turn trace](experiments/witness6.csv)

Can one task fall arbitrarily far behind because another task finishes early? Yes, under the actual-use recurrence in equation (12) of [Stoica et al., RTSS 1996](https://doi.org/10.1109/REAL.1996.563725). Three equal, continuously active tasks suffice, even with arbitrarily small relative error. The affected task always asks for and consumes a single quantum. Its eighth request in the smallest illustrated trace is due at 24 and finishes at 28. All decisions are strict.

The claim concerns the paper's individual lag and lateness statements. The one-quantum guarantee when **every** announcement is short survives. Linux uses a different renewal rule. The manuscript treats overrun and the archived Linux observations separately.

## Sharp answer

Let the quantum be q, the tracked task have share f and all its requests be at most q. Let E bound unused service per peer request. For each fixed population size, optimizing over the remaining shares and request streams gives the following lag suprema.

| Clients | Supremum |
|---|---|
| 2 | q max(f, 1−f) |
| 3 | max(q, f(q+E)) |
| 4 or more | q+fE |

For a single erroneous peer of share g with all weights fixed, the leading coefficient of E is f(1−f−g)/(1−f) when there are at least three clients. For three equal weights it is 1/6. Section 5 gives exact lag and lateness suprema for arbitrary prescribed target requests with past errors. Section 8 gives the separate constant-turn formula.

[The 2000 correction by Goddard and Tang](https://www.researchgate.net/publication/228727930_EEVDF_proportional_share_resource_allocation_revisited) already challenges the timing theorem for a changing system. We found no earlier single-refund fixed-population refutation. Priority remains unconfirmed. See Section 10 for related work and the unavailable technical memorandum.

## Verify

Use Lean 4.19.0 with Lake and Python 3.10 or later. Lean imports only Std. No kernel changes, network access or Linux experiments are needed after installing the tools.

```sh
lake build
lake env lean Audit.lean
sh check.sh
```

The last command builds the proofs, checks the axiom inventory, and runs the Python tests in a temporary directory. It compares the outputs to all saved traces and aggregate results. Full replay may take a few minutes. See [experiments](experiments/README.md) for the data and optional replication. To typeset the paper, change into paper and run the following command three times with a standard TeX Live installation.

```sh
pdflatex -halt-on-error -interaction=nonstopmode eevdf_ams.tex
```

## Formal scope

| File in EEVDF/ | Verified content |
|---|---|
| [Counterexample.lean](EEVDF/Counterexample.lean) | Symbolic three-client recurrence, eligibility, unique decisions, unbounded lag and lateness with arbitrarily small relative error |
| [Pair.lean](EEVDF/Pair.lean) | Two examples of inherited lag on newly issued unit requests |
| [Bound.lean](EEVDF/Bound.lean) | List-valued cutoff potential under entry, permutation, service and selected departure. Affine and short-client inequalities |
| [Envelope.lean](EEVDF/Envelope.lean) | Historical tag maximum, current-request lag and completion inequalities |
| [Population.lean](EEVDF/Population.lean) | Two- and three-client upper bounds on peer histories after eliminating the tracked client's turns |
| [Vector.lean](EEVDF/Vector.lean) | Fixed-population accounting identity, comparison between cutoffs and elimination of the tag gap |
| [Turns.lean](EEVDF/Turns.lean) | Linear first-round lag in the separate equal-turn model |

Audit.lean prints the dependencies for 23 declarations. The [recorded audit](audit.txt) uses only standard Lean axioms. The general inequalities use integer scaling and local conditions. The mathematical reductions from continuous time and full scheduling histories to those conditions, limiting lower constructions, and general constant-turn maximum are proved in the paper. The repository contains no formal semantics for Linux C code.

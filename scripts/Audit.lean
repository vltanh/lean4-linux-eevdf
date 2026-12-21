module

public meta import Lean.Elab.Command
import all EEVDF
import all EEVDF.Automatic
import all EEVDF.Bound
import all EEVDF.Counterexample
import all EEVDF.Defs
import all EEVDF.Dynamic
import all EEVDF.Envelope
import all EEVDF.Fluid
import all EEVDF.Linux
import all EEVDF.Migration
import all EEVDF.Pair
import all EEVDF.Pairwise
import all EEVDF.Population
import all EEVDF.Summary
import all EEVDF.Turns
import all EEVDF.Vector
import all Palomar.Solution

/-! Inspect the dependencies of library and Solution declarations, including private proofs.
The theorem index uses the lines printed for named results. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`EEVDF).isPrefixOf name || name == `Palomar.Solution do continue
    for decl in data.constNames do
      let axioms ← liftCoreM <| collectAxioms decl
      unless axioms.all allowed.contains do
        throwError "{decl} depends on {axioms}"
      if let some (.thmInfo _) := env.find? decl then
        unless decl.isInternal do
          let names := (axioms.map toString).qsort (· < ·)
          IO.println s!"{decl}\t[{", ".intercalate names.toList}]"

import UnitaryDilation.StrongStar
import UnitaryDilation.FiniteTarget
import UnitaryDilation.Counterexample.Witness
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Verify the main statements and audit their transitive axioms. -/

open Lean Elab Command
open UnitaryDilation

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
    ``chronologicalGram_posSemidef,
    ``hasUnitaryDilation_of_continuousAdjointSlices,
    ``hasUnitaryDilation_iff_continuousAdjointSlices,
    ``hasUnitaryDilation_iff_jointAdjointContinuity,
    ``hasUnitaryDilation_of_finiteDimensional,
    ``unitary_of_finiteDimensional_dilation,
    ``exists_finiteDimensional_unitaryDilation_iff,
    ``witness_spec,
    ``exists_contractive_evolutionFamily_without_unitaryDilation
  ] do
    let axioms ← Lean.collectAxioms decl
    let unexpected := axioms.filter (fun name => !allowed.contains name)
    unless unexpected.isEmpty do
      throwError "{decl} depends on unexpected axioms: {unexpected}"
    logInfo m!"{decl}: {axioms.toList}"

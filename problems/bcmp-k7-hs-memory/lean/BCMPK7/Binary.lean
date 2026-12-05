import BCMPK7.Borel
import BCMPK7.Upper
import BCMPK7.Lower
import BCMPK7.Sanity
import BCMPK7.K5.Simulation

/-!
# `m(H_s) = s + 1`, and the binary part of the statement from the binary simulation

`hsMemory`: `H_s` has `s + 1` states (`card_hState`), its sets are Borel (`isBorel`), Eve wins with
`s + 1` memory states (`upper`) and with no memory set of at most `s` elements (`lower`).

`binaryLowerBoundN_of_sim`: the binary game given by any simulation of the shape of
`BCMPK5.BinarySimulation` (Section 5.3, p. 28) has the states `HState s`, its sets are
`dec ⁻¹' W` for a continuous `dec` (so `W1` stays full, `W2` stays empty, Borel sets stay Borel),
and the memory needed by each player is unchanged.
-/

set_option autoImplicit false

namespace BCMPK7

open BCMP

theorem hsMemory : HsMemory := fun s hs =>
  ⟨card_hState s, isBorel s hs, upper s hs, lower s hs⟩

/-- The preimage of a Borel set of branches under a continuous map is Borel. -/
theorem isBorelBranchSet_preimage {D D' : Type} (f : Branch D → Branch D')
    (hf : @Continuous _ _ (branchTopology D) (branchTopology D') f) {B : Set (Branch D')}
    (hB : IsBorelBranchSet B) : IsBorelBranchSet (f ⁻¹' B) := by
  let _ := branchTopology D
  let _ := branchTopology D'
  let _ := branchBorel D
  let _ := branchBorel D'
  have : BorelSpace (Branch D) := ⟨rfl⟩
  have : BorelSpace (Branch D') := ⟨rfl⟩
  exact hf.measurable hB

/-- The binary simulation gives the binary part of the statement. -/
theorem binaryLowerBoundN_of_sim (hsim : BCMPK5.BinarySimulation) : BinaryLowerBoundN := by
  intro s hs
  obtain ⟨hcard, hB, hup, hlow⟩ := hsMemory s hs
  obtain ⟨G', dec, hdec, hW, hmem⟩ := hsim (Fin (2 * s)) (HState s) 3 (Hs s hs)
  refine ⟨HState s, inferInstance, G', hcard, fun i => ?_, ?_, ?_,
    (hmem .eve _).mp hup, fun M _ hM hw => hlow M hM ((hmem .eve M).mpr hw)⟩
  · rw [hW i]
    exact isBorelBranchSet_preimage dec hdec (hB i)
  · rw [hW 0]
    rfl
  · rw [hW 1]
    rfl

end BCMPK7

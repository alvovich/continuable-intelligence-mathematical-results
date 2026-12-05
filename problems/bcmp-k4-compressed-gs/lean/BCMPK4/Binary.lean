import BCMPK4.Flat
import BCMPK4.K5.Statement

/-!
# Theorem 15 of the note: the binary part of the statement from the binary simulation

`BinaryLowerBound` follows from `flatMemory` and any simulation of the shape of
`BCMPK5.BinarySimulation` (Section 5.3, p. 28): the binary game has the states `FlatState s`, its
sets are `dec ⁻¹' W` for a continuous `dec` (so `W1` stays full, `W2` stays empty, Borel sets stay
Borel), and the memory needed by each player is unchanged.
-/

set_option autoImplicit false

namespace BCMPK4

open BCMP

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

/-- **Theorem 15 of the note.** The binary simulation gives the binary part of the statement. -/
theorem binaryLowerBound_of_sim (hsim : BCMPK5.BinarySimulation) : BinaryLowerBound := by
  intro s hs
  obtain ⟨hcard, hB, hup, hlow⟩ := flatMemory s hs
  obtain ⟨G', dec, hdec, hW, hmem⟩ := hsim (Fin (2 * s)) (FlatState s) 3 (Gflat s hs)
  refine ⟨FlatState s, inferInstance, G', hcard, fun i => ?_, ?_, ?_,
    (hmem .eve _).mp hup, fun M _ hM hw => hlow M hM ((hmem .eve M).mpr hw)⟩
  · rw [hW i]
    exact isBorelBranchSet_preimage dec hdec (hB i)
  · rw [hW 0]
    rfl
  · rw [hW 1]
    rfl

end BCMPK4

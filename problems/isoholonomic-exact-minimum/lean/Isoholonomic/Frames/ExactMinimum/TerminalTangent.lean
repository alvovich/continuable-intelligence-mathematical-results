import Isoholonomic.Frames.ExactMinimum.TerminalCoordinates
import Isoholonomic.Frames.ExactMinimum.ControlModel

/-! The finite-dimensional Hilbert space for the terminal constraint
and its pairing with the ambient body variation. -/

namespace Isoholonomic.TerminalTangent

open Matrix Isoholonomic.ControlModel Isoholonomic.TerminalCoordinates
open scoped Matrix.Norms.Frobenius

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

omit [Fintype κ] [Fintype ν] in
private theorem couplingMatrix_add (x y : AmbientCoordinates κ ν) :
    couplingMatrix (x + y) = couplingMatrix x + couplingMatrix y := by
  ext i j
  apply Complex.ext <;> simp [couplingMatrix]

omit [Fintype κ] [Fintype ν] in
private theorem couplingMatrix_smul (r : ℝ) (x : AmbientCoordinates κ ν) :
    couplingMatrix (r • x) = r • couplingMatrix x := by
  ext i j
  apply Complex.ext <;> simp [couplingMatrix]

/-- The endpoint tangent covectors have zero normal-normal block. -/
def space : Submodule ℝ (AmbientCoordinates κ ν) where
  carrier := {x | (couplingMatrix x)ᴴ = -couplingMatrix x ∧ (couplingMatrix x).toBlocks₂₂ = 0}
  zero_mem' := by
    have h : couplingMatrix (0 : AmbientCoordinates κ ν) = 0 := by
      ext i j
      apply Complex.ext <;> simp [couplingMatrix]
    change (couplingMatrix (0 : AmbientCoordinates κ ν))ᴴ = -couplingMatrix 0 ∧
      (couplingMatrix (0 : AmbientCoordinates κ ν)).toBlocks₂₂ = 0
    rw [h]
    exact ⟨by simp, rfl⟩
  add_mem' := by
    intro x y hx hy
    change (couplingMatrix x)ᴴ = -couplingMatrix x ∧ (couplingMatrix x).toBlocks₂₂ = 0 at hx
    change (couplingMatrix y)ᴴ = -couplingMatrix y ∧ (couplingMatrix y).toBlocks₂₂ = 0 at hy
    change (couplingMatrix (x + y))ᴴ = -couplingMatrix (x + y) ∧
      (couplingMatrix (x + y)).toBlocks₂₂ = 0
    rw [couplingMatrix_add, Matrix.conjTranspose_add, hx.1, hy.1, neg_add]
    have h : (couplingMatrix x + couplingMatrix y).toBlocks₂₂ =
        (couplingMatrix x).toBlocks₂₂ + (couplingMatrix y).toBlocks₂₂ := rfl
    rw [h, hx.2, hy.2, add_zero]
    exact ⟨rfl, rfl⟩
  smul_mem' := by
    intro r x hx
    change (couplingMatrix x)ᴴ = -couplingMatrix x ∧ (couplingMatrix x).toBlocks₂₂ = 0 at hx
    change (couplingMatrix (r • x))ᴴ = -couplingMatrix (r • x) ∧
      (couplingMatrix (r • x)).toBlocks₂₂ = 0
    rw [couplingMatrix_smul, Matrix.conjTranspose_smul, star_trivial, hx.1, smul_neg]
    have h : (r • couplingMatrix x).toBlocks₂₂ = r • (couplingMatrix x).toBlocks₂₂ := rfl
    rw [h, hx.2, smul_zero]
    exact ⟨rfl, rfl⟩

/-- The body endpoint coordinate map with values in its actual tangent space. -/
noncomputable def coordinate : Ambient κ ν →L[ℝ] space (κ := κ) (ν := ν) :=
  (coordinatesCLM.comp terminalRawCLM).codRestrict space fun M => by
    change (couplingMatrix (couplingCoordinates (terminalRaw M)))ᴴ =
      -couplingMatrix (couplingCoordinates (terminalRaw M)) ∧
      (couplingMatrix (couplingCoordinates (terminalRaw M))).toBlocks₂₂ = 0
    rw [couplingMatrix_coordinates]
    exact ⟨terminalRaw_skew M, terminalRaw_normal M⟩

theorem coordinate_eq_zero_iff (M : Ambient κ ν) :
    coordinate M = 0 ↔ terminalRaw M = 0 := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    change couplingCoordinates (terminalRaw M) = 0 at h'
    apply (show Function.Injective (couplingCoordinates (κ := κ ⊕ ν) (ν := κ ⊕ ν)) from
      Function.LeftInverse.injective couplingMatrix_coordinates)
    rw [h']
    change (0 : AmbientCoordinates κ ν) = coordinatesCLM 0
    rw [map_zero]
  · intro h
    apply Subtype.ext
    change couplingCoordinates (terminalRaw M) = 0
    rw [h]
    exact map_zero coordinatesCLM

end Isoholonomic.TerminalTangent

#print axioms Isoholonomic.TerminalTangent.coordinate_eq_zero_iff

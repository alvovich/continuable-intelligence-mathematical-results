import WignerDilation.OperatorProofs.PencilWordMoment
import WignerDilation.OperatorProofs.PencilPairSplit
import WignerDilation.OperatorProofs.PencilMixedPairBound

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix Equiv MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem trace_twoWord_as_twoFace
    {d N m n : ℕ} (g : Fin d × (Fin N × Fin N) → ℝ)
    (c : Fin (m + 1) → Fin d) (e : Fin (n + 1) → Fin d) :
    let color := Sum.elim c e
    let gamma := sumCongr (finRotate (m + 1)) (finRotate (n + 1))
    Matrix.trace (List.ofFn fun j ↦ gueMatrix (fun p ↦ g (c j, p))).prod *
        Matrix.trace (List.ofFn fun j ↦ gueMatrix (fun p ↦ g (e j, p))).prod =
      ∑ v : (Fin (m + 1) ⊕ Fin (n + 1)) → Fin N, ∏ j,
        gueMatrix (fun p ↦ g (color j, p)) (v j) (v (gamma j)) := by
  dsimp only
  rw [trace_matrix_word_paths, trace_matrix_word_paths, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let ψ := sumArrowEquivProdArrow (Fin (m + 1)) (Fin (n + 1)) (Fin N)
  conv_rhs => rw [← ψ.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.prod_sum_type]
  rfl

set_option maxHeartbeats 850000 in
-- Reconcile the imported Wick theorem's finite sum instances on a sum type.
open Classical in
/-- Exact finite mixed moment for the two nonempty trace words, with the literal
two-face advance and its rotation-orbit powers. -/
theorem integral_colored_twoTrace_product
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d N m n p : ℕ} (hL : (m + 1) + (n + 1) = 2 * p)
    (g : Fin d × (Fin N × Fin N) → Ω → ℝ)
    (hI : iIndepFun g μ) (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) μ)
    (c : Fin (m + 1) → Fin d) (e : Fin (n + 1) → Fin d) :
    let D := Fin (m + 1) ⊕ Fin (n + 1)
    let color := Sum.elim c e
    let gamma := sumCongr (finRotate (m + 1)) (finRotate (n + 1))
    (∫ ω, Matrix.trace (List.ofFn fun j ↦ gueMatrix (fun q ↦ g (c j, q) ω)).prod *
        Matrix.trace (List.ofFn fun j ↦ gueMatrix (fun q ↦ g (e j, q) ω)).prod ∂μ) =
      ∑ a : {a : Perm D // IsWickPair a},
        if ∀ j, color (a.1 j) = color j then
          (N : ℂ) ^ Nat.card (RotationVertex (gamma * a.1)) * ((N : ℂ)⁻¹) ^ p else 0 := by
  classical
  dsimp only
  let D := Fin (m + 1) ⊕ Fin (n + 1)
  let color := Sum.elim c e
  let gamma := sumCongr (finRotate (m + 1)) (finRotate (n + 1))
  have hD : Fintype.card D = 2 * p := by
    simpa only [D, Fintype.card_sum, Fintype.card_fin] using hL
  have h := gue_cyclic_moment (D := D) (C := Unit) hD gamma g hI hg (fun _ ↦ color)
  simp only [Fintype.sum_unique] at h
  have hFactor (ω : Ω) := trace_twoWord_as_twoFace (fun q ↦ g q ω) c e
  simp_rw [hFactor]
  convert h using 2

end WignerDilation.OperatorProofs

import WignerDilation.OperatorProofs.PencilNormalizedWord

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

theorem isEmpty_wickPair_of_odd_card {D : Type*} [Fintype D] (hodd : Odd (Fintype.card D)) :
    IsEmpty {a : Perm D // IsWickPair a} := by
  classical
  refine ⟨fun q ↦ ?_⟩
  obtain ⟨j, hj⟩ := hodd
  have hD := Nat.card_congr (wickDartEquiv q.2)
  simp only [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := D)] at hD
  omega

/-- The mean normalized trace of every odd colored Gaussian word vanishes in
each exact finite dimension. -/
theorem integral_normalizedGUEWord_odd_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {d N m : ℕ}
    (hm : Odd (m + 1)) (g : Fin d × (Fin N × Fin N) → Ω → ℝ)
    (hI : iIndepFun g μ) (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) μ)
    (c : Fin (m + 1) → Fin d) :
    ∫ ω, normalizedGUEWord (fun j ↦ g j ω) c ∂μ = 0 := by
  classical
  have hNo : IsEmpty {a : Perm (Fin (m + 1)) // IsWickPair a} :=
    isEmpty_wickPair_of_odd_card (by simpa only [Fintype.card_fin] using hm)
  unfold normalizedGUEWord
  simp_rw [trace_matrix_word_paths]
  rw [integral_const_mul, integral_finsetSum _]
  · have h0 (v : Fin (m + 1) → Fin N) :
        (∫ ω, ∏ i, gueMatrix (fun j ↦ g (c i, j) ω) (v i) (v (finRotate (m + 1) i)) ∂μ) = 0 := by
      rw [integral_gue_entry_product_eq_pairings g hI hg]
      exact Finset.sum_eq_zero fun a _ ↦ (hNo.false a).elim
    simp_rw [h0]
    simp
  · exact fun v _ ↦ integrable_gue_entry_product g hg c v (fun i ↦ v (finRotate (m + 1) i))

end WignerDilation.OperatorProofs

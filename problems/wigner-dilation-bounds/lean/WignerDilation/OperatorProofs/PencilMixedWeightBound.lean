import WignerDilation.OperatorProofs.PencilOrbitSplit
import WignerDilation.OperatorProofs.PencilMixedPairBound

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix Equiv
open scoped BigOperators

private theorem finRotate_sameCycle_any (m : ℕ) (x y : Fin (m + 1)) :
    Perm.SameCycle (finRotate (m + 1)) x y := by
  by_cases h : m = 0
  · subst m
    have he : x = y := Fin.ext (by have hx := x.isLt; have hy := y.isLt; omega)
    rw [he]
  · have h₂ : 2 ≤ m + 1 := by omega
    have hf (z : Fin (m + 1)) : finRotate (m + 1) z ≠ z := by
      rw [← Perm.mem_support, support_finRotate_of_le h₂]
      exact Finset.mem_univ _
    exact (isCycle_finRotate_of_le h₂).sameCycle (hf x) (hf y)

private theorem twoFaces_cross {m n : ℕ} {a : Perm (Fin (m + 1) ⊕ Fin (n + 1))}
    (h : ¬ preservesTraceSummands a) :
    ∃ x : Fin (m + 1) ⊕ Fin (n + 1),
      ¬ Perm.SameCycle (sumCongr (finRotate (m + 1)) (finRotate (n + 1))) x (a x) := by
  by_contra! hAll
  apply h
  constructor
  · intro i
    rcases hA : a (.inl i) with j | j
    · exact ⟨j, rfl⟩
    · exact (sumCongr_not_sameCycle _ _ i j (hA ▸ hAll (.inl i))).elim
  · intro i
    rcases hA : a (.inr i) with j | j
    · exact (sumCongr_not_sameCycle _ _ j i (hA ▸ hAll (.inr i)).symm).elim
    · exact ⟨j, rfl⟩

/-- The normalized coefficient of every cross pairing in the exact product of
two trace words is bounded by the inverse square of the original dimension. -/
theorem norm_normalized_twoTrace_crossWeight_le
    {m n p N : ℕ} (hLen : (m + 1) + (n + 1) = 2 * p) (hN : 0 < N)
    {a : Perm (Fin (m + 1) ⊕ Fin (n + 1))} (ha : IsWickPair a)
    (hS : ¬ preservesTraceSummands a) :
    let γ := sumCongr (finRotate (m + 1)) (finRotate (n + 1))
    ‖((N : ℂ)⁻¹) ^ 2 *
      ((N : ℂ) ^ Nat.card (RotationVertex (γ * a)) * ((N : ℂ)⁻¹) ^ p)‖ ≤
      ((N : ℝ)⁻¹) ^ 2 := by
  obtain ⟨x, hx⟩ := twoFaces_cross hS
  let γ : Perm (Fin (m + 1) ⊕ Fin (n + 1)) := sumCongr (finRotate (m + 1)) (finRotate (n + 1))
  have hFaces (z : Fin (m + 1) ⊕ Fin (n + 1)) :
      γ.SameCycle x z ∨ γ.SameCycle (a x) z := by
    rcases x with i | i
    · rcases hAx : a (.inl i) with j | j
      · exact (hx (hAx.symm ▸ (sumCongr_sameCycle_inl _ _ i j).mpr
          (finRotate_sameCycle_any m i j))).elim
      · cases z with
        | inl z =>
          exact Or.inl ((sumCongr_sameCycle_inl _ _ i z).mpr (finRotate_sameCycle_any m i z))
        | inr z =>
          apply Or.inr
          exact (sumCongr_sameCycle_inr _ _ j z).mpr (finRotate_sameCycle_any n j z)
    · rcases hAx : a (.inr i) with j | j
      · cases z with
        | inl z =>
          apply Or.inr
          exact (sumCongr_sameCycle_inl _ _ j z).mpr (finRotate_sameCycle_any m j z)
        | inr z =>
          exact Or.inl ((sumCongr_sameCycle_inr _ _ i z).mpr (finRotate_sameCycle_any n i z))
      · exact (hx (hAx.symm ▸ (sumCongr_sameCycle_inr _ _ i j).mpr
          (finRotate_sameCycle_any n i j))).elim
  have hCard : Fintype.card (Fin (m + 1) ⊕ Fin (n + 1)) = 2 * p := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using hLen
  have hV := card_rotation_orbits_le_of_cross_trace_pair ha hCard x hx hFaces
  let v := Nat.card (RotationVertex (γ * a))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNr' : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN.ne')
  dsimp only
  change ‖((N : ℂ)⁻¹) ^ 2 * ((N : ℂ) ^ v * ((N : ℂ)⁻¹) ^ p)‖ ≤ _
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_inv, Complex.norm_natCast]
  apply mul_le_of_le_one_right (by positivity)
  calc
    _ ≤ (N : ℝ) ^ p * ((N : ℝ)⁻¹) ^ p :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hNr' hV) (by positivity)
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hNr.ne', one_pow]

end WignerDilation.OperatorProofs

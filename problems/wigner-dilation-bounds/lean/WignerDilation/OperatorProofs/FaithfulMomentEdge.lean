import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace WignerDilation.OperatorProofs

open scoped NNReal

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

private theorem exists_pow_gt_under_faithful_positive
    {S : StarSubalgebra ℂ A} [IsClosed (S : Set A)]
    (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ a ∈ S, 0 ≤ a → a ≠ 0 → 0 < τ a)
    {X : A} (hS : X ∈ S) (hX : 0 ≤ X) {r : ℝ} (hr : 0 ≤ r) (hR : r < ‖X‖) :
    ∃ p : ℕ, r ^ p < τ (X ^ p) := by
  obtain ⟨q, hrq, hq⟩ := exists_between hR
  have hq0 := hr.trans_lt hrq
  have hX0 := hq0.trans hq
  have hSelf : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg hX
  let f (x : ℝ) := max (x - q) 0 / ‖X‖
  have hf : Continuous f := by unfold f; fun_prop
  let C := cfc f X
  have hC : 0 ≤ C := cfc_nonneg fun x _ ↦ div_nonneg (le_max_right _ _) hX0.le
  have hC0 : C ≠ 0 := by
    intro he
    have he' : cfc f X = cfc (0 : ℝ → ℝ) X := he.trans (cfc_zero ℝ X).symm
    have hEq := eqOn_of_cfc_eq_cfc he' hf.continuousOn continuous_zero.continuousOn hSelf
      (CStarAlgebra.norm_mem_spectrum_of_nonneg hX)
    have hp : 0 < f ‖X‖ := by
      dsimp [f]
      exact div_pos (lt_max_of_lt_left (sub_pos.mpr hq)) hX0
    exact hp.ne' hEq
  have hCMem : C ∈ S := cfc_mem (𝕜' := ℂ) f hS
  have hpos := hτ C hCMem hC hC0
  have hMono {a b : A} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) : τ a ≤ τ b := by
    by_cases h : a = b
    · simp [h]
    · have hn : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have hp := hτ (b - a) (S.sub_mem hb ha) (sub_nonneg.mpr hab) hn
      exact (sub_pos.mp (by simpa only [map_sub] using hp)).le
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one hpos ((div_lt_one hq0).mpr hrq)
  have hDom : q ^ p • C ≤ X ^ p := by
    have hm (x : ℝ) (hx : x ∈ spectrum ℝ X) : q ^ p * f x ≤ x ^ p := by
      have hx0 := spectrum_nonneg_of_nonneg hX hx
      have hxB : x ≤ ‖X‖ := (Real.le_norm_self x).trans (spectrum.norm_le_norm_of_mem hx)
      by_cases hxq : x ≤ q
      · simp [f, max_eq_right (sub_nonpos.mpr hxq), pow_nonneg hx0]
      · have hfx : f x ≤ 1 := by
          dsimp [f]
          apply (div_le_one hX0).mpr
          exact max_le (by linarith) hX0.le
        calc
          _ ≤ q ^ p * 1 := mul_le_mul_of_nonneg_left hfx (pow_nonneg hq0.le _)
          _ ≤ _ := by simpa only [mul_one] using
            pow_le_pow_left₀ hq0.le (le_of_not_ge hxq) p
    have hb : cfc (fun x ↦ q ^ p * f x) X ≤ cfc (fun x : ℝ ↦ x ^ p) X :=
      cfc_mono hm ((continuous_const.mul hf).continuousOn) (by fun_prop)
    rw [cfc_const_mul (q ^ p) f X hf.continuousOn, cfc_pow_id X p hSelf] at hb
    exact hb
  have hCS : q ^ p • C ∈ S := by
    change (((q ^ p : ℝ) : ℂ) • C) ∈ S
    exact S.smul_mem hCMem _
  have hTau := hMono hCS (S.pow_mem hS p) hDom
  rw [map_smul, smul_eq_mul] at hTau
  refine ⟨p, lt_of_lt_of_le ?_ hTau⟩
  rw [div_pow, div_lt_iff₀ (pow_pos hq0 _), mul_comm] at hp
  exact hp

/-- Every strict subedge of the actual self-adjoint operator norm is detected
by a fixed even moment measured by a faithful positive functional. -/
theorem exists_even_moment_gt_under_faithful_positive
    {S : StarSubalgebra ℂ A} [IsClosed (S : Set A)]
    (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ a ∈ S, 0 ≤ a → a ≠ 0 → 0 < τ a)
    {X : A} (hS : X ∈ S) (hX : IsSelfAdjoint X) {r : ℝ} (hr : 0 ≤ r) (hR : r < ‖X‖) :
    ∃ p : ℕ, r ^ (2 * p) < τ (X ^ (2 * p)) := by
  have hPos : 0 ≤ X ^ 2 := by
    simpa only [hX.star_eq, ← pow_two] using (star_mul_self_nonneg X)
  have hNorm : ‖X ^ 2‖ = ‖X‖ ^ 2 := by simpa only [pow_two] using hX.norm_mul_self
  have hlt : r ^ 2 < ‖X ^ 2‖ := by
    rw [hNorm]
    exact pow_lt_pow_left₀ hR hr (by decide)
  obtain ⟨p, hp⟩ := exists_pow_gt_under_faithful_positive τ hτ (S.pow_mem hS 2) hPos
    (sq_nonneg r) hlt
  exact ⟨p, by simpa only [pow_mul] using hp⟩

end WignerDilation.OperatorProofs

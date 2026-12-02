import CoupledAffineRecovery.Simplex
import Mathlib.Data.Real.Pointwise

open scoped Pointwise

namespace CoupledAffineRecovery

def SimplexBound {n : ℕ} (D : Report n → Paired n) (r : ℝ) : Prop :=
  ∀ f, SimplexModel f → l1 (predict f - D (observe f)) ≤ r

noncomputable def pushScaled {n : ℕ} (D : Report n → Paired n) (y : Report n) : Paired n :=
  (fun _ ↦ base n) + scale n • D ((scale n)⁻¹ • (y - fun _ _ ↦ base n))

noncomputable def pullScaled {n : ℕ} (D : Report n → Paired n) (y : Report n) : Paired n :=
  (scale n)⁻¹ • (D ((fun _ _ ↦ base n) + scale n • y) - fun _ ↦ base n)

theorem scaled_observe {n : ℕ} (f : Family n) :
    observe (normalize f) = (fun _ _ ↦ base n) + scale n • observe f := rfl

theorem scaled_predict {n : ℕ} (f : Family n) :
    predict (normalize f) = (fun _ ↦ base n) + scale n • predict f := rfl

theorem l1_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    l1 (c • x) = |c| * l1 x := by
  simp only [l1, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

theorem scaled_push_loss {n : ℕ} (D : Report n → Paired n) (f : Family n) :
    l1 (predict (normalize f) - pushScaled D (observe (normalize f))) =
      scale n * l1 (predict f - D (observe f)) := by
  rw [scaled_observe, scaled_predict]
  have he : (scale n)⁻¹ •
      ((fun (_ : Sign (n + 1)) (_ : Component n) ↦ base n) + scale n • observe f -
        fun _ _ ↦ base n) = observe f := by
    rw [add_sub_cancel_left, inv_smul_smul₀ (scale_pos n).ne']
  rw [pushScaled, he, add_sub_add_left_eq_sub, ← smul_sub, l1_smul,
    abs_of_pos (scale_pos n)]

theorem scaled_pull_loss {n : ℕ} (D : Report n → Paired n) (f : Family n) :
    l1 (predict (normalize f) - D (observe (normalize f))) =
      scale n * l1 (predict f - pullScaled D (observe f)) := by
  rw [scaled_observe, scaled_predict]
  have h (x : Paired n) : scale n * l1 x = l1 (scale n • x) := by
    rw [l1_smul, abs_of_pos (scale_pos n)]
  rw [h]
  congr 1
  rw [pullScaled, smul_sub, smul_inv_smul₀ (scale_pos n).ne']
  abel

theorem scaled_push_bound {n : ℕ} {D : Report n → Paired n} {r : ℝ}
    (h : SampleBound D r) : SimplexBound (pushScaled D) (scale n * r) := by
  intro g hg
  obtain ⟨f, hf, rfl⟩ := (simplexModel_iff g).mp hg
  rw [scaled_push_loss]
  exact mul_le_mul_of_nonneg_left (h f hf) (scale_pos n).le

theorem scaled_pull_bound {n : ℕ} {D : Report n → Paired n} {r : ℝ}
    (h : SimplexBound D (scale n * r)) : SampleBound (pullScaled D) r := by
  intro f hf
  apply (mul_le_mul_iff_of_pos_left (scale_pos n)).mp
  rw [← scaled_pull_loss]
  exact h (normalize f) ((simplexModel_iff _).mpr ⟨f, hf, rfl⟩)

theorem scaled_push_affine {n : ℕ} (A : Report n →ₗ[ℝ] Paired n) (b : Paired n) :
    pushScaled (fun y ↦ A y + b) =
      fun y ↦ A y + ((fun _ ↦ base n) - A (fun _ _ ↦ base n) + scale n • b) := by
  funext y
  rw [pushScaled, map_smul, map_sub, smul_add, smul_inv_smul₀ (scale_pos n).ne']
  abel

theorem scaled_pull_affine {n : ℕ} (A : Report n →ₗ[ℝ] Paired n) (b : Paired n) :
    pullScaled (fun y ↦ A y + b) =
      fun y ↦ A y + (scale n)⁻¹ • (A (fun _ _ ↦ base n) + b - fun _ ↦ base n) := by
  funext y
  rw [pullScaled, map_add, map_smul, smul_sub, smul_add, smul_add,
    inv_smul_smul₀ (scale_pos n).ne', smul_sub, smul_add]
  abel

theorem simplex_same_unrestricted_bounds {n : ℕ} (r : ℝ) :
    (∃ D : Report n → Paired n, SimplexBound D (scale n * r)) ↔
      ∃ D : Report n → Paired n, SampleBound D r :=
  ⟨fun ⟨D, h⟩ ↦ ⟨pullScaled D, scaled_pull_bound h⟩,
    fun ⟨D, h⟩ ↦ ⟨pushScaled D, scaled_push_bound h⟩⟩

theorem simplex_same_affine_bounds {n : ℕ} (r : ℝ) :
    (∃ (A : Report n →ₗ[ℝ] Paired n) (b : Paired n),
      SimplexBound (fun y ↦ A y + b) (scale n * r)) ↔
      ∃ (A : Report n →ₗ[ℝ] Paired n) (b : Paired n), SampleBound (fun y ↦ A y + b) r := by
  constructor
  · rintro ⟨A, b, h⟩
    exact ⟨A, _, by simpa only [scaled_pull_affine] using scaled_pull_bound h⟩
  · rintro ⟨A, b, h⟩
    exact ⟨A, _, by simpa only [scaled_push_affine] using scaled_push_bound h⟩

def simplexAffineBounds (n : ℕ) : Set ℝ :=
  {r | ∃ (A : Report n →ₗ[ℝ] Paired n) (b : Paired n), SimplexBound (fun y ↦ A y + b) r}

def simplexUnrestrictedBounds (n : ℕ) : Set ℝ :=
  {r | ∃ D : Report n → Paired n, SimplexBound D r}

theorem simplex_affine_exact (n : ℕ) :
    IsLeast (simplexAffineBounds n) (scale n * constantValue (n + 1)) := by
  constructor
  · exact (simplex_same_affine_bounds _).mpr (affine_exact n).1
  · intro r hr
    have hm : scale n * (r / scale n) = r := by
      rw [mul_comm, div_mul_cancel₀ _ (scale_pos n).ne']
    have ht : scale n * (r / scale n) ∈ simplexAffineBounds n := by simpa only [hm] using hr
    exact (mul_le_mul_of_nonneg_left ((affine_exact n).2
      ((simplex_same_affine_bounds _).mp ht)) (scale_pos n).le).trans_eq hm

theorem simplex_unrestricted_lower (n : ℕ) {r : ℝ}
    (hr : r ∈ simplexUnrestrictedBounds n) : scale n ≤ r := by
  have hm : scale n * (r / scale n) = r := by
    rw [mul_comm, div_mul_cancel₀ _ (scale_pos n).ne']
  have ht : scale n * (r / scale n) ∈ simplexUnrestrictedBounds n := by simpa only [hm] using hr
  have h := mul_le_mul_of_nonneg_left
    (unrestricted_lower n ((simplex_same_unrestricted_bounds _).mp ht)) (scale_pos n).le
  simpa only [mul_one, hm] using h

theorem simplex_unrestricted_upper (n : ℕ) : scale n * 2 ∈ simplexUnrestrictedBounds n :=
  (simplex_same_unrestricted_bounds 2).mpr (unrestricted_upper n)

theorem simplex_unrestricted_risk_exact_scale (n : ℕ) :
    sInf (simplexUnrestrictedBounds n) = scale n * sInf (unrestrictedBounds n) := by
  have hset : simplexUnrestrictedBounds n = scale n • unrestrictedBounds n := by
    ext r
    constructor
    · intro hr
      have hm : scale n * (r / scale n) = r := by
        rw [mul_comm, div_mul_cancel₀ _ (scale_pos n).ne']
      have ht : scale n * (r / scale n) ∈ simplexUnrestrictedBounds n := by simpa only [hm] using hr
      exact ⟨r / scale n, (simplex_same_unrestricted_bounds _).mp ht, hm⟩
    · rintro ⟨x, hx, rfl⟩
      exact (simplex_same_unrestricted_bounds _).mpr hx
  rw [hset, Real.sInf_smul_of_nonneg (scale_pos n).le]
  rfl

theorem simplex_risk_ratio_eq (n : ℕ) :
    sInf (simplexAffineBounds n) / sInf (simplexUnrestrictedBounds n) =
      sInf (affineBounds n) / sInf (unrestrictedBounds n) := by
  rw [(simplex_affine_exact n).csInf_eq, (affine_exact n).csInf_eq,
    simplex_unrestricted_risk_exact_scale, mul_div_mul_left _ _ (scale_pos n).ne']

theorem simplex_risk_ratio_lower (n : ℕ) :
    Real.sqrt ((Fintype.card (Component n) : ℝ) / 24) ≤
      sInf (simplexAffineBounds n) / sInf (simplexUnrestrictedBounds n) := by
  rw [simplex_risk_ratio_eq]
  exact risk_ratio_lower n

end CoupledAffineRecovery

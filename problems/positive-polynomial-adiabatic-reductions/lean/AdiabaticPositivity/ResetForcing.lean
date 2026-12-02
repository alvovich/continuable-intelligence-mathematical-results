import AdiabaticPositivity.ResetPlant
import AdiabaticPositivity.Coefficients

/-! # Gauge-independent forcing in the literal scalar reset model -/

namespace AdiabaticPositivity

open Matrix

variable {n : Type*} [Fintype n]

/-- The Taylor coefficient of the unit-rate reset generator defined by \(\tau\). -/
def resetPlantJet (τ : ℕ → Matrix n n ℂ) (k : ℕ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  resetMap (τ k) - if k = 0 then LinearMap.id else 0

private theorem scalar_input (A : Type*) [AddCommMonoid A] [Module ℂ A]
    (J : ℂ →ₗ[ℂ] A) (x : ℂ) : J x = x • J 1 := by
  simpa only [smul_eq_mul, mul_one] using J.map_smul x (1 : ℂ)

theorem resetPlantJet_eval (τ : ℕ → Matrix n n ℂ) (k : ℕ) (X : Matrix n n ℂ) :
    resetPlantJet τ k X = X.trace • τ k - if k = 0 then X else 0 := by
  by_cases hk : k = 0 <;> simp [resetPlantJet, resetMap, hk]

theorem resetPlantJet_trace (τ : ℕ → Matrix n n ℂ) (k : ℕ) (X : Matrix n n ℂ)
    (hτ : (τ k).trace = if k = 0 then 1 else 0) :
    (resetPlantJet τ k X).trace = 0 := by
  rw [resetPlantJet_eval]
  by_cases hk : k = 0
  · subst k
    simp at hτ
    simp [hτ]
  · simp [hk, hτ]

theorem reset_convolution_on_scalar (p : ℕ) (τ : ℕ → Matrix n n ℂ)
    (J : ℕ → ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hJ : ∀ k ≤ p, (J k 1).trace = if k = 0 then 1 else 0)
    (k : ℕ) (hk : k ≤ p) :
    convolution LinearMap.comp (resetPlantJet τ) J k 1 = τ k - J k 1 := by
  simp only [convolution, LinearMap.sum_apply, LinearMap.comp_apply, resetPlantJet_eval,
    Finset.sum_sub_distrib]
  have hfirst : (∑ i ∈ Finset.range (k+1), (J (k-i) 1).trace • τ i) = τ k := by
    rw [Finset.sum_eq_single k]
    · simp [hJ 0 (Nat.zero_le p)]
    · intro i hi hi'
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hki : k-i ≠ 0 := by omega
      rw [hJ (k-i) ((Nat.sub_le k i).trans hk), if_neg hki, zero_smul]
    · simp
  have hsecond : (∑ i ∈ Finset.range (k+1), if i=0 then J (k-i) 1 else 0) = J k 1 := by
    simp
  rw [hfirst, hsecond]

/-- Traces of the actual intertwining coefficients force the scalar reduced jet to zero
and then force the injection jet to the true reset state for every auxiliary map. -/
theorem forced_scalar_reset_jet (p : ℕ) (τ : ℕ → Matrix n n ℂ)
    (J : ℕ → ℂ →ₗ[ℂ] Matrix n n ℂ) (G : ℕ → ℂ →ₗ[ℂ] ℂ)
    (hτ : ∀ k ≤ p, (τ k).trace = if k = 0 then 1 else 0)
    (hJ : ∀ k ≤ p, (J k 1).trace = if k = 0 then 1 else 0)
    (hInt : SameJet p (convolution LinearMap.comp (resetPlantJet τ) J)
      (convolution LinearMap.comp J G)) :
    (∀ k ≤ p, G k = 0) ∧ SameJet p (fun k => J k 1) τ := by
  have base (k : ℕ) (hk : k ≤ p) :
      (∑ i ∈ Finset.range (k+1), resetPlantJet τ i (J (k-i) 1)) =
        ∑ i ∈ Finset.range (k+1), J i (G (k-i) 1) := by
    have h := congrArg (fun F : ℂ →ₗ[ℂ] Matrix n n ℂ => F 1) (hInt k hk)
    simpa only [convolution, LinearMap.sum_apply, LinearMap.comp_apply] using h
  have hG (k : ℕ) (hk : k ≤ p) : G k = 0 := by
    have h := congrArg (Matrix.traceLinearMap n ℂ ℂ) (base k hk)
    simp only [map_sum, Matrix.traceLinearMap_apply] at h
    have hzero : ∑ i ∈ Finset.range (k+1), (resetPlantJet τ i (J (k-i) 1)).trace = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hip : i ≤ p := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk
      exact resetPlantJet_trace τ i _ (hτ i hip)
    rw [hzero, Finset.sum_eq_single 0] at h
    · rw [scalar_input _ (J 0), Matrix.trace_smul, smul_eq_mul, hJ 0 (Nat.zero_le p)] at h
      have hg : G k 1 = 0 := by simpa using h.symm
      apply LinearMap.ext
      intro x
      rw [scalar_input _ (G k), hg, smul_zero]
      rfl
    · intro i hi hine
      rw [scalar_input _ (J i), Matrix.trace_smul, smul_eq_mul]
      rw [hJ i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk), if_neg hine, mul_zero]
    · simp
  refine ⟨hG, ?_⟩
  intro k hk
  have h := base k hk
  have hz : ∑ i ∈ Finset.range (k+1), J i (G (k-i) 1) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hG (k-i) ((Nat.sub_le k i).trans hk)]
    simp
  rw [hz] at h
  have hh : convolution LinearMap.comp (resetPlantJet τ) J k 1 = 0 := by
    simpa only [convolution, LinearMap.sum_apply, LinearMap.comp_apply] using h
  rw [reset_convolution_on_scalar p τ J hJ k hk] at hh
  exact (sub_eq_zero.mp hh).symm

end AdiabaticPositivity

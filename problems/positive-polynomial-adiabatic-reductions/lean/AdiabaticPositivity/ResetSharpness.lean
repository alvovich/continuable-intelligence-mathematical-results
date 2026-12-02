import AdiabaticPositivity.ResetForcing
import AdiabaticPositivity.Repair

/-! # Failure of every degree-p channel representative for the actual reset jet -/

namespace AdiabaticPositivity

open Matrix
open scoped ComplexOrder

/-- Coefficients of the trace-normalized two-level reset state. -/
def resetCoeffs (p q k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if k = 0 then !![1, 0; 0, 0] else 0) +
  (if k = p then !![0, 1; 1, 0] else 0) +
  (if k = q then !![-2, 0; 0, 2] else 0)

theorem resetCoeffs_trace (p q k : ℕ) :
    (resetCoeffs p q k).trace = if k = 0 then 1 else 0 := by
  have h0 : (if k = 0 then (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) else 0).trace =
      if k = 0 then 1 else 0 := by
    split <;> simp [Matrix.trace_fin_two_of]
  have hp : (if k = p then (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) else 0).trace = 0 := by
    split <;> simp [Matrix.trace_fin_two_of]
  have hq : (if k = q then (!![-2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ) else 0).trace = 0 := by
    split <;> norm_num [Matrix.trace_fin_two_of]
  rw [resetCoeffs, Matrix.trace_add, Matrix.trace_add, h0, hp, hq, add_zero, add_zero]

theorem resetCoeffs_sameJet {p : ℕ} (hp : 1 ≤ p) :
    SameJet p (resetCoeffs p (p + 1)) (resetCoeffs p (2 * p)) := by
  intro k hk
  have h1 : k ≠ p+1 := by omega
  have h2 : k ≠ 2*p := by omega
  simp [resetCoeffs, h1, h2]

theorem resetCoeffs_eval {p q d : ℕ} (hp : p ≤ d) (hq : q ≤ d) (t : ℝ) :
    jet (resetCoeffs p q) d t = resetState p q t := by
  rw [jet]
  simp only [resetCoeffs, smul_add, Finset.sum_add_distrib]
  simp_rw [smul_ite, smul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff, Nat.zero_le, hp, hq,
    if_true, pow_zero, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [resetState, Matrix.add_apply, Complex.real_smul] <;> ring

theorem resetCoeffs_trunc_eval {p : ℕ} (hp : 1 ≤ p) (t : ℝ) :
    jet (resetCoeffs p (2 * p)) p t =
      (!![1, (↑(t ^ p : ℝ) : ℂ); ↑(t ^ p : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [jet]
  simp only [resetCoeffs, smul_add, Finset.sum_add_distrib]
  simp_rw [smul_ite, smul_zero]
  have hq : ¬2 * p ≤ p := by omega
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff, Nat.zero_le, le_rfl, hq,
    if_true, if_false, pow_zero, one_smul, add_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Complex.real_smul]

private theorem scalar_channel_psd (U : ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (h : MatrixCP (U.comp (Matrix.traceLinearMap (Fin 1) ℂ ℂ))) :
    (U 1).PosSemidef := by
  have hM := h.choi_pos.submatrix (fun i : Fin 2 => ((0 : Fin 1), i))
  convert hM using 1
  ext i j
  simp [choi]

/-- No degree-p polynomial channel can satisfy the order-p intertwining for this reset plant. -/
theorem scalar_reset_no_degree_p_cptp {p : ℕ} (hp : 1 ≤ p)
    (J : ℕ → ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (G : ℕ → ℂ →ₗ[ℂ] ℂ)
    (hJ : ∀ k ≤ p, (J k 1).trace = if k = 0 then 1 else 0)
    (hInt : SameJet p (convolution LinearMap.comp (resetPlantJet (resetCoeffs p (2 * p))) J)
      (convolution LinearMap.comp J G)) {t : ℝ} (ht : 0 < t) :
    ¬ MatrixCP ((jet J p t).comp (Matrix.traceLinearMap (Fin 1) ℂ ℂ)) := by
  intro hCP
  have hf := (forced_scalar_reset_jet p (resetCoeffs p (2 * p)) J G
    (fun k _ => resetCoeffs_trace p _ k) hJ hInt).2
  have he : jet J p t 1 = jet (resetCoeffs p (2 * p)) p t := by
    simp only [jet, LinearMap.sum_apply, LinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro k hk
    exact congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => (t ^ k) • X)
      (hf k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hpsd := scalar_channel_psd _ hCP
  rw [he, resetCoeffs_trunc_eval hp] at hpsd
  exact truncation_not_psd p ht hpsd

/-- Scalar slow-algebra injection into a two-level state. -/
def scalarInjection (σ : Matrix (Fin 2) (Fin 2) ℂ) : ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight σ

@[simp]
theorem scalarInjection_apply (σ : Matrix (Fin 2) (Fin 2) ℂ) (x : ℂ) :
    scalarInjection σ x = x • σ := rfl

private theorem eq_of_scalar_one {X : Type*} [AddCommMonoid X] [Module ℂ X]
    (U V : ℂ →ₗ[ℂ] X) (h : U 1 = V 1) : U = V := by
  apply LinearMap.ext
  intro a
  simpa only [smul_eq_mul, mul_one] using
    (U.map_smul a (1 : ℂ)).trans ((congrArg (a • ·) h).trans (V.map_smul a (1 : ℂ)).symm)

private theorem scalar_channel_cp_iff (U : ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    MatrixCP (U.comp (Matrix.traceLinearMap (Fin 1) ℂ ℂ)) ↔ (U 1).PosSemidef := by
  constructor
  · exact scalar_channel_psd U
  · intro h
    have hEq : U = scalarInjection (U 1) :=
      eq_of_scalar_one _ _ (by simp)
    have hcoef : (scalarInjection (U 1)).comp (Matrix.traceLinearMap (Fin 1) ℂ ℂ) =
        resetMap (U 1) := rfl
    rw [hEq, hcoef]
    exact resetMap_cp _ h

/-- The order-p+1 positive state has the prescribed physical injection coefficients. -/
theorem scalar_reset_degree_attained {p : ℕ} (hp : 1 ≤ p) :
    let τ := resetCoeffs p (2 * p)
    let J := fun k => scalarInjection (resetCoeffs p (p + 1) k)
    let G : ℕ → ℂ →ₗ[ℂ] ℂ := fun _ => 0
    let R : ℕ → Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
      fun k => if k = 0 then Matrix.traceLinearMap (Fin 2) ℂ ℂ else 0
    ReducesToOrder p (resetPlantJet τ) J G R (fun k => resetMap (τ k)) ∧
      (∀ k, p + 1 < k → J k = 0) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
        MatrixCP ((jet J (p + 1) t).comp (Matrix.traceLinearMap (Fin 1) ℂ ℂ)) ∧
          ((jet J (p + 1) t) 1).trace = 1 := by
  let τ := resetCoeffs p (2 * p)
  let J := fun k : ℕ => scalarInjection (resetCoeffs p (p + 1) k)
  let R : ℕ → Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    fun k => if k = 0 then Matrix.traceLinearMap (Fin 2) ℂ ℂ else 0
  have hJ (k : ℕ) : (J k 1).trace = if k = 0 then 1 else 0 := by
    simp [J, resetCoeffs_trace]
  have hTJ (k : ℕ) (hk : k ≤ p) : J k 1 = τ k := by
    simpa only [J, scalarInjection_apply, one_smul, τ] using resetCoeffs_sameJet hp k hk
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k hk
    apply eq_of_scalar_one
    rw [reset_convolution_on_scalar p τ J (fun k _ => hJ k) k hk, hTJ k hk, sub_self]
    simp [convolution]
  · intro k hk
    apply eq_of_scalar_one
    simp only [convolution, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [Finset.sum_eq_single 0]
    · by_cases hz : k = 0 <;> simp [hz, resetCoeffs_trace]
    · intro i hi hin
      simp [hin]
    · simp
  · intro k hk
    apply LinearMap.ext
    intro X
    simp only [convolution, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [Finset.sum_eq_single k]
    · simp only [Nat.sub_self]
      change X.trace • resetCoeffs p (p + 1) k = X.trace • τ k
      exact congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ => X.trace • T)
        (resetCoeffs_sameJet hp k hk)
    · intro i hi hin
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hki : k-i ≠ 0 := by omega
      simp [hki]
    · simp
  · intro k hk
    apply eq_of_scalar_one
    simp [resetCoeffs, show k ≠ p + 1 by omega, show k ≠ p by omega, show k ≠ 0 by omega]
  · intro t ht hhalf
    have he : jet J (p + 1) t 1 = resetState p (p + 1) t := by
      rw [← resetCoeffs_eval (Nat.le_succ p) le_rfl]
      simp only [jet, LinearMap.sum_apply, LinearMap.smul_apply, J, scalarInjection_apply, one_smul]
    constructor
    · rw [scalar_channel_cp_iff, he]
      exact degree_succ_reset_psd hp ht hhalf
    · rw [he, reset_trace]

end AdiabaticPositivity

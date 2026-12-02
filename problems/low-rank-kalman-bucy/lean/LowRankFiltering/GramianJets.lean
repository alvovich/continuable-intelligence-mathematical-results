import LowRankFiltering.WitnessDerivative
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The checked derivative tests imply exact injectivity of the analytic features -/

namespace LowRankFiltering

open Matrix Set Filter
open scoped Topology

noncomputable def observationFeature (b : ℝ) (z : Column) (s : ℝ) : ℝ :=
  (observation * witnessTransition s b * z) 0 0

noncomputable def controlFeature (b : ℝ) (z : Column) (s : ℝ) : ℝ :=
  (zᵀ * witnessTransition b s * input) 0 0

private theorem constantEntry {m n : Type*} (A : Matrix m n ℝ) (t : ℝ) :
    EntryDerivative (fun _ => A) 0 t := fun i j => hasDerivAt_const t (A i j)

private theorem sandwich_analytic {m n a b : Type*} [Fintype m] [Fintype n]
    (l : Matrix a m ℝ) (r : Matrix n b ℝ) (T : ℝ → Matrix m n ℝ) (x : ℝ)
    (hT : ∀ i j, AnalyticAt ℝ (fun s => T s i j) x) (i : a) (j : b) :
    AnalyticAt ℝ (fun s => (l * T s * r) i j) x := by
  simp only [Matrix.mul_apply]
  refine Finset.analyticAt_fun_sum _ fun k _ => ?_
  apply AnalyticAt.mul _ analyticAt_const
  exact Finset.analyticAt_fun_sum _ fun l' _ => analyticAt_const.mul (hT l' k)

theorem observationFeature_analytic (b : ℝ) (z : Column) :
    AnalyticOnNhd ℝ (observationFeature b z) univ :=
  fun t _ => sandwich_analytic observation z _ t
    (witnessTransition_entry_analytic_left b t) 0 0

theorem controlFeature_analytic (b : ℝ) (z : Column) :
    AnalyticOnNhd ℝ (controlFeature b z) univ :=
  fun t _ => sandwich_analytic zᵀ input _ t
    (witnessTransition_entry_analytic_right b t) 0 0

private theorem constant_feature_deriv_zero {f : ℝ → ℝ} {d t : ℝ}
    (h : f = 0) (hf : HasDerivAt f d t) : d = 0 := by
  rw [h] at hf
  exact hf.unique (hasDerivAt_const t (0 : ℝ))

private theorem observation_feature_derivative (b s : ℝ) (z : Column) :
    HasDerivAt (observationFeature b z)
      ((observation * (plant s * witnessTransition s b) * z) 0 0) s := by
  have h := (((constantEntry observation s).mul (witnessTransition_derivative_left s b)).mul
    (constantEntry z s)) 0 0
  simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero] at h
  exact h

private theorem control_feature_derivative (b s : ℝ) (z : Column) :
    HasDerivAt (controlFeature b z)
      (-(zᵀ * (witnessTransition b s * plant s) * input) 0 0) s := by
  have h := (((constantEntry zᵀ s).mul (witnessTransition_derivative_right b s)).mul
    (constantEntry input s)) 0 0
  simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.neg_apply] at h
  exact h

/-- Injectivity of the actual observation feature on the whole line. -/
theorem observationFeature_eq_zero {b : ℝ} {z : Column} (hz : observationFeature b z = 0) :
    z = 0 := by
  have h0 := congrFun hz 0
  change (observation * witnessTransition 0 b * z) 0 0 = 0 at h0
  have h1 (s : ℝ) : (observation * (plant s * witnessTransition s b) * z) 0 0 = 0 :=
    constant_feature_deriv_zero hz (observation_feature_derivative b s z)
  have hp := plant_derivative_zero.mul (witnessTransition_derivative_left 0 b)
  have hp' : EntryDerivative (fun s => plant s * witnessTransition s b)
      ((frozenDrift * frozenDrift + driftJet) * witnessTransition 0 b) 0 := by
    simpa only [plant_zero, Matrix.add_mul, Matrix.mul_assoc,
      add_comm (driftJet * witnessTransition 0 b)] using hp
  have h2deriv := (((constantEntry observation 0).mul hp').mul (constantEntry z 0)) 0 0
  simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero] at h2deriv
  have h2 := constant_feature_deriv_zero (funext h1) h2deriv
  have hjet : observabilityJet * (witnessTransition 0 b * z) = 0 := by
    ext i j
    fin_cases j
    fin_cases i
    · change (observation * (witnessTransition 0 b * z)) 0 0 = 0
      simpa only [Matrix.mul_assoc] using h0
    · change ((observation * frozenDrift) * (witnessTransition 0 b * z)) 0 0 = 0
      simpa only [Matrix.mul_assoc,plant_zero] using h1 0
    · change ((observation * (frozenDrift * frozenDrift + driftJet)) *
        (witnessTransition 0 b * z)) 0 0 = 0
      simpa only [Matrix.mul_assoc] using h2
  have hInv : IsUnit observabilityJet.det := by
    rw [observability_jet_det]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hm := congrArg (fun x : Column => observabilityJet⁻¹ * x) hjet
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hInv, Matrix.one_mul, Matrix.mul_zero] at hm
  have hw := congrArg (fun x : Column => witnessTransition b 0 * x) hm
  rw [← Matrix.mul_assoc, witnessTransition_comp, witnessTransition_self,
    Matrix.one_mul, Matrix.mul_zero] at hw
  exact hw

/-- Injectivity of the actual control feature on the whole line. -/
theorem controlFeature_eq_zero {b : ℝ} {z : Column} (hz : controlFeature b z = 0) :
    z = 0 := by
  have h0 := congrFun hz 0
  change (zᵀ * witnessTransition b 0 * input) 0 0 = 0 at h0
  have h1 (s : ℝ) : (zᵀ * (witnessTransition b s * plant s) * input) 0 0 = 0 :=
    neg_eq_zero.mp (constant_feature_deriv_zero hz (control_feature_derivative b s z))
  have hp := (witnessTransition_derivative_right b 0).mul plant_derivative_zero
  have hp' : EntryDerivative (fun s => witnessTransition b s * plant s)
      (-(witnessTransition b 0 * (frozenDrift * frozenDrift - driftJet))) 0 := by
    rw [plant_zero] at hp
    have he : -(witnessTransition b 0 * frozenDrift) * frozenDrift +
        witnessTransition b 0 * driftJet =
          -(witnessTransition b 0 * (frozenDrift * frozenDrift - driftJet)) := by noncomm_ring
    rw [he] at hp
    exact hp
  have h2deriv := (((constantEntry zᵀ 0).mul hp').mul (constantEntry input 0)) 0 0
  simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.neg_apply] at h2deriv
  have h2 := neg_eq_zero.mp (constant_feature_deriv_zero (funext h1) h2deriv)
  have hjet : (zᵀ * witnessTransition b 0) * controllabilityJet = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    · change ((zᵀ * witnessTransition b 0) * input) 0 0 = 0
      exact h0
    · change ((zᵀ * witnessTransition b 0) * (frozenDrift * input)) 0 0 = 0
      simpa only [Matrix.mul_assoc,plant_zero] using h1 0
    · change ((zᵀ * witnessTransition b 0) *
        ((frozenDrift * frozenDrift - driftJet) * input)) 0 0 = 0
      simpa only [Matrix.mul_assoc] using h2
  have hInv : IsUnit controllabilityJet.det := by
    rw [controllability_jet_det]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hm := congrArg (fun x : Matrix (Fin 1) (Fin 3) ℝ => x * controllabilityJet⁻¹) hjet
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hInv, Matrix.mul_one, Matrix.zero_mul] at hm
  have hw := congrArg (fun x : Matrix (Fin 1) (Fin 3) ℝ => x * witnessTransition 0 b) hm
  rw [Matrix.mul_assoc, witnessTransition_comp, witnessTransition_self,
    Matrix.mul_one, Matrix.zero_mul] at hw
  exact Matrix.transpose_eq_zero.mp hw

theorem analytic_feature_identically_zero {f : ℝ → ℝ} (h : AnalyticOnNhd ℝ f univ)
    {a b : ℝ} (hab : a < b) (hf : ∀ t ∈ Icc a b, f t = 0) : f = 0 := by
  let x := (a+b)/2
  have hx : x ∈ Ioo a b := ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
  have hh : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact hf t ⟨ht.1.le,ht.2.le⟩
  exact h.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hh

end LowRankFiltering

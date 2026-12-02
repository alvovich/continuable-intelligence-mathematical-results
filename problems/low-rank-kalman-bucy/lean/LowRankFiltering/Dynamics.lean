import LowRankFiltering.Witness
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace LowRankFiltering

open Matrix Set

/-- A matrix derivative specified entry by entry. -/
def EntryDerivative {m n : Type*} (X : ℝ → Matrix m n ℝ)
    (D : Matrix m n ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => X s i j) (D i j) t

theorem EntryDerivative.transpose {m n : Type*}
    {X : ℝ → Matrix m n ℝ} {D : Matrix m n ℝ} {t : ℝ}
    (h : EntryDerivative X D t) : EntryDerivative (fun s => (X s)ᵀ) Dᵀ t :=
  fun i j => h j i

theorem EntryDerivative.mul {m n p : Type*} [Fintype n]
    {X : ℝ → Matrix m n ℝ} {Y : ℝ → Matrix n p ℝ}
    {D : Matrix m n ℝ} {E : Matrix n p ℝ} {t : ℝ}
    (hX : EntryDerivative X D t) (hY : EntryDerivative Y E t) :
    EntryDerivative (fun s => X s * Y s) (D * Y t + X t * E) t := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hX i k).mul (hY k j)

theorem rotation_derivative (t : ℝ) :
    EntryDerivative rotation (rotation t * rotationGenerator) t := by
  have hc := (Real.hasDerivAt_cos (4 * t)).comp t ((hasDerivAt_id t).const_mul 4)
  have hs := (Real.hasDerivAt_sin (4 * t)).comp t ((hasDerivAt_id t).const_mul 4)
  intro i j
  fin_cases i <;> fin_cases j
  all_goals
    first
    | simpa [rotation, rotationGenerator, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two]
        using (hasDerivAt_const t (0 : ℝ))
    | simpa [rotation, rotationGenerator, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two]
        using (hasDerivAt_const t (1 : ℝ))
    | simpa [rotation, rotationGenerator, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two,
        Function.comp_def] using hc
    | simpa [rotation, rotationGenerator, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two,
        Function.comp_def] using hs
    | simpa [rotation, rotationGenerator, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two,
        Function.comp_def] using hs.fun_neg

theorem rotation_generator_skew :
    rotationGeneratorᵀ = -rotationGenerator := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotationGenerator, cons_val_two]

theorem plant_zero : plant 0 = frozenDrift := by
  simp [plant, rotation_zero]

theorem plant_derivative_zero : EntryDerivative plant driftJet 0 := by
  have hr := rotation_derivative 0
  have hb : EntryDerivative (fun _ => frozenDrift) 0 0 := fun i j => hasDerivAt_const 0 _
  have h := (hr.mul hb).mul hr.transpose
  unfold plant
  simpa [rotation_zero, rotation_generator_skew, driftJet, sub_eq_add_neg] using h

theorem mode_transport (t p : ℝ) :
    rotation t * rotationGenerator * unstableMode +
      (errorDrift (plant t) observation (reducedGain p))ᵀ *
        (rotation t * unstableMode) = rotation t * unstableMode := by
  have hK : (reducedGain p)ᵀ * (rotation t * unstableMode) = 0 := by
    simpa using congrArg Matrix.transpose (unstable_mode_misses_gain t p)
  have hA : (plant t)ᵀ * (rotation t * unstableMode) =
      rotation t * (frozenDriftᵀ * unstableMode) := by
    simp only [plant, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((rotation t)ᵀ) (rotation t), rotation_transpose_mul, Matrix.one_mul]
  simp only [errorDrift, transpose_sub, transpose_mul, Matrix.sub_mul,
    Matrix.mul_assoc observationᵀ, hK, Matrix.mul_zero, sub_zero, hA]
  rw [Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul, add_comm, unstable_mode_exact]

/-- Variance of the actual estimation error along the co-rotating unstable mode. -/
noncomputable def modeVariance (V : ℝ → Mat3) (t : ℝ) : ℝ :=
  ((rotation t * unstableMode)ᵀ * V t * (rotation t * unstableMode)) 0 0

theorem mode_variance_derivative (V : ℝ → Mat3) (t p : ℝ)
    (hV : EntryDerivative V (actualCovarianceRhs (plant t) (input * inputᵀ)
      observation (reducedGain p) (V t)) t) :
    HasDerivAt (modeVariance V)
      (2 * modeVariance V t + (2 * Real.cos (4 * t) + Real.sin (4 * t)) ^ 2) t := by
  let u := rotation t * unstableMode
  let ud := rotation t * rotationGenerator * unstableMode
  let F := errorDrift (plant t) observation (reducedGain p)
  let K := reducedGain p
  have hu : EntryDerivative (fun s => rotation s * unstableMode) ud t := by
    have hw : EntryDerivative (fun _ => unstableMode) 0 t := fun i j => hasDerivAt_const t _
    simpa [ud] using (rotation_derivative t).mul hw
  have ht := mode_transport t p
  change ud + Fᵀ * u = u at ht
  have htl : udᵀ + uᵀ * F = uᵀ := by
    simpa using congrArg Matrix.transpose ht
  have hK : uᵀ * K = 0 := unstable_mode_misses_gain t p
  have h := ((hu.transpose.mul hV).mul hu) 0 0
  change HasDerivAt (modeVariance V)
    (((udᵀ * V t + uᵀ * actualCovarianceRhs (plant t) (input * inputᵀ)
      observation K (V t)) * u + (uᵀ * V t) * ud) 0 0) t at h
  have heq :
      (udᵀ * V t + uᵀ * actualCovarianceRhs (plant t) (input * inputᵀ)
        observation K (V t)) * u + (uᵀ * V t) * ud =
      uᵀ * V t * u + uᵀ * V t * u + (uᵀ * input) * (uᵀ * input)ᵀ := by
    unfold actualCovarianceRhs
    change (udᵀ * V t + uᵀ * (F * V t + V t * Fᵀ + input * inputᵀ + K * Kᵀ)) * u +
      (uᵀ * V t) * ud = _
    simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, transpose_transpose]
    have hl : udᵀ * V t * u + uᵀ * (F * V t) * u = uᵀ * V t * u := by
      rw [← Matrix.mul_assoc uᵀ F, ← Matrix.add_mul, ← Matrix.add_mul, htl]
    have hr : uᵀ * (V t * Fᵀ) * u + uᵀ * V t * ud = uᵀ * V t * u := by
      rw [← Matrix.mul_assoc uᵀ (V t), Matrix.mul_assoc (uᵀ * V t), ← Matrix.mul_add,
        add_comm (Fᵀ * u), ht]
    rw [← Matrix.mul_assoc uᵀ K, hK, Matrix.zero_mul, Matrix.zero_mul, add_zero]
    rw [← Matrix.mul_assoc uᵀ input, Matrix.mul_assoc (uᵀ * input)]
    calc
      _ = (udᵀ * V t * u + uᵀ * (F * V t) * u) +
          (uᵀ * (V t * Fᵀ) * u + uᵀ * V t * ud) +
          (uᵀ * input * (inputᵀ * u)) := by abel
      _ = _ := by rw [hl, hr]
  rw [heq] at h
  have hn : (uᵀ * input) 0 0 = 2 * Real.cos (4 * t) + Real.sin (4 * t) :=
    rotating_noise t
  have hh : ((uᵀ * input) * (uᵀ * input)ᵀ) 0 0 =
      (2 * Real.cos (4 * t) + Real.sin (4 * t)) ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, hn, pow_two]
  convert h using 1
  rw [Matrix.add_apply, Matrix.add_apply, hh]
  change 2 * modeVariance V t + _ = modeVariance V t + modeVariance V t + _
  ring

theorem mode_variance_at_zero (V : ℝ → Mat3) (h₀ : V 0 = 1) :
    modeVariance V 0 = 5 := by
  simpa [modeVariance, rotation_zero, h₀] using unstable_mode_initial_variance

theorem mode_variance_lower (V : ℝ → Mat3) (gain : ℝ → ℝ)
    (hV : ∀ t ≥ 0, EntryDerivative V
      (actualCovarianceRhs (plant t) (input * inputᵀ) observation (reducedGain (gain t))
        (V t)) t)
    (h₀ : V 0 = 1) (t : ℝ) (ht : 0 ≤ t) :
    5 * Real.exp (2 * t) ≤ modeVariance V t := by
  let f : ℝ → ℝ := fun s => Real.exp (-2 * s) * modeVariance V s
  have hd (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt f
        (Real.exp (-2 * s) * (2 * Real.cos (4 * s) + Real.sin (4 * s)) ^ 2) s := by
    have hex := (((hasDerivAt_id s).const_mul (-2 : ℝ)).exp)
    have h := hex.mul (mode_variance_derivative V s (gain s) (hV s hs))
    simp only [id_eq] at h
    have heq :
        Real.exp (-2 * s) * (-2 * 1) * modeVariance V s +
          Real.exp (-2 * s) *
            (2 * modeVariance V s + (2 * Real.cos (4 * s) + Real.sin (4 * s)) ^ 2) =
          Real.exp (-2 * s) * (2 * Real.cos (4 * s) + Real.sin (4 * s)) ^ 2 := by ring
    rw [heq] at h
    exact h
  have hc : ContinuousOn f (Ici 0) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hc
    · intro s hs
      rw [interior_Ici] at hs
      exact (hd s hs.le).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hd s hs.le).deriv]
      positivity
  have h := hm (le_refl (0 : ℝ)) ht ht
  have h' : 5 ≤ Real.exp (-2 * t) * modeVariance V t := by
    simpa [f, mode_variance_at_zero V h₀] using h
  calc
    5 * Real.exp (2 * t) ≤
        (Real.exp (-2 * t) * modeVariance V t) * Real.exp (2 * t) :=
      mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
    _ = modeVariance V t := by
      rw [mul_right_comm, ← Real.exp_add]
      ring_nf
      simp

end LowRankFiltering

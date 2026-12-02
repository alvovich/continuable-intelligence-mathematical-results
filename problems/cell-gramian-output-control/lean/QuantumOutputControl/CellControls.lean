import QuantumOutputControl.SchrodingerFlow
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Real.Sqrt

namespace QuantumOutputControl

open MeasureTheory Set Filter Matrix intervalIntegral
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

/-- A finite measurable partition of the propagation interval into positive-length cells. -/
structure ControlGrid (ι : Type*) (T : ℝ) where
  left : ι → ℝ
  right : ι → ℝ
  positive : ∀ i, left i < right i
  inside : ∀ i, 0 ≤ left i ∧ right i ≤ T
  partition : Pairwise (fun i j ↦ Disjoint (Ioc (left i) (right i)) (Ioc (left j) (right j)))
  covers : (⋃ i, Ioc (left i) (right i)) = Ioc 0 T

variable {ι j n : Type*} [Fintype ι] [Fintype j] [Fintype n] [DecidableEq n]

def ControlGrid.cell {ι : Type*} {T : ℝ} (G : ControlGrid ι T) (i : ι) : Set ℝ :=
  Ioc (G.left i) (G.right i)

def ControlGrid.length {ι : Type*} {T : ℝ} (G : ControlGrid ι T) (i : ι) : ℝ :=
  G.right i - G.left i

theorem ControlGrid.length_pos {ι : Type*} {T : ℝ} (G : ControlGrid ι T) (i : ι) :
    0 < G.length i := sub_pos.mpr (G.positive i)

theorem ControlGrid.total_length {T : ℝ} (G : ControlGrid ι T) (hT : 0 ≤ T) :
    ∑ i, G.length i = T := by
  have h := measureReal_iUnion_fintype (μ := volume) G.partition
    (fun _ ↦ measurableSet_Ioc) (fun _ ↦ by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  rw [G.covers, Real.volume_real_Ioc_of_le hT, sub_zero] at h
  simp_rw [Real.volume_real_Ioc_of_le (G.positive _).le] at h
  exact h.symm

theorem integral_cell_indicator {ι : Type*} {T : ℝ} (G : ControlGrid ι T)
    (hT : 0 ≤ T) (i : ι) (f : ℝ → ℝ) :
    ∫ t in 0..T, (G.cell i).indicator f t = ∫ t in G.left i..G.right i, f t := by
  have hs : G.cell i ⊆ Ioc 0 T :=
    Ioc_subset_Ioc (G.inside i).1 (G.inside i).2
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le (G.positive i).le,
    MeasureTheory.integral_indicator (show MeasurableSet (G.cell i) from measurableSet_Ioc),
    Measure.restrict_restrict (show MeasurableSet (G.cell i) from measurableSet_Ioc),
    inter_eq_left.mpr hs]
  rfl

/-- The actual pulse at physical amplitude x_{Ij}/sqrt(h_I). -/
def cellHamiltonian {T : ℝ} (G : ControlGrid ι T) (B : j → Matrix n n ℂ)
    (x : EuclideanSpace ℝ (ι × j)) (t : ℝ) : Matrix n n ℂ :=
  ∑ p : ι × j, (G.cell p.1).indicator (fun _ ↦ (x p / Real.sqrt (G.length p.1)) • B p.2) t

omit [Fintype n] [DecidableEq n] in
theorem cellHamiltonian_sub {T : ℝ} (G : ControlGrid ι T) (B : j → Matrix n n ℂ)
    (x y : EuclideanSpace ℝ (ι × j)) (t : ℝ) :
    cellHamiltonian G B (x - y) t = cellHamiltonian G B x t - cellHamiltonian G B y t := by
  rw [cellHamiltonian, cellHamiltonian, cellHamiltonian, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : t ∈ G.cell p.1
  · simp only [indicator_of_mem hp, PiLp.sub_apply, sub_div, sub_smul]
  · simp only [indicator_of_notMem hp, sub_zero]

omit [Fintype n] [DecidableEq n] in
theorem cellHamiltonian_hermitian {T : ℝ} (G : ControlGrid ι T) (B : j → Matrix n n ℂ)
    (hB : ∀ k, (B k)ᴴ = B k) (x : EuclideanSpace ℝ (ι × j)) (t : ℝ) :
    (cellHamiltonian G B x t)ᴴ = cellHamiltonian G B x t := by
  rw [cellHamiltonian, Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : t ∈ G.cell p.1
  · simp only [indicator_of_mem hp, Matrix.conjTranspose_smul, star_trivial, hB]
  · simp only [indicator_of_notMem hp, Matrix.conjTranspose_zero]

omit [Fintype ι] [Fintype j] in
theorem cellIntervalIntegrable {T : ℝ} (G : ControlGrid ι T) (hT : 0 ≤ T)
    {E : Type*} [NormedAddCommGroup E] (f : ι × j → E) (p : ι × j) :
    IntervalIntegrable ((G.cell p.1).indicator (fun _ : ℝ ↦ f p)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT, IntegrableOn]
  let : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) := by infer_instance
  exact (integrable_const _).indicator measurableSet_Ioc

theorem cellHamiltonian_integrable {T : ℝ} (G : ControlGrid ι T) (hT : 0 ≤ T)
    (B : j → Matrix n n ℂ) (x : EuclideanSpace ℝ (ι × j)) :
    IntervalIntegrable (cellHamiltonian G B x) volume 0 T := by
  have h := IntervalIntegrable.sum Finset.univ fun (p : ι × j) _ ↦
    cellIntervalIntegrable G hT (fun p ↦ (x p / Real.sqrt (G.length p.1)) • B p.2) p
  have he : cellHamiltonian G B x = ∑ p : ι × j,
      (G.cell p.1).indicator (fun _ : ℝ ↦ (x p / Real.sqrt (G.length p.1)) • B p.2) := by
    funext t
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact h

/-- The exact quadratic norm constant for pulse amplitudes in orthonormal coordinates. -/
theorem cellHamiltonian_mass_sq_bound {T : ℝ} (G : ControlGrid ι T) (hT : 0 ≤ T)
    (B : j → Matrix n n ℂ) (x : EuclideanSpace ℝ (ι × j)) :
    (∫ t in 0..T, ‖cellHamiltonian G B x t‖) ^ 2 ≤
      T * (∑ k, ‖B k‖ ^ 2) * ‖x‖ ^ 2 := by
  let a (p : ι × j) := |x p|
  let b (p : ι × j) := Real.sqrt (G.length p.1) * ‖B p.2‖
  let w (p : ι × j) := (|x p| / Real.sqrt (G.length p.1)) * ‖B p.2‖
  have hsum : (∫ t in 0..T, ‖cellHamiltonian G B x t‖) ≤ ∑ p, a p * b p := by
    have hI : ∀ p : ι × j,
        IntervalIntegrable ((G.cell p.1).indicator (fun _ : ℝ ↦ w p)) volume 0 T :=
      cellIntervalIntegrable G hT w
    have heq : (∫ t in 0..T, ∑ p : ι × j,
        (G.cell p.1).indicator (fun _ : ℝ ↦ w p) t) = ∑ p, a p * b p := by
      rw [intervalIntegral.integral_finsetSum (fun p _ ↦ hI p)]
      apply Finset.sum_congr rfl
      intro p _
      rw [integral_cell_indicator G hT, intervalIntegral.integral_const]
      change G.length p.1 * w p = a p * b p
      dsimp [w, a, b]
      have hp := G.length_pos p.1
      have hs := Real.sqrt_pos.mpr hp
      field_simp
      rw [Real.sq_sqrt hp.le]
      ring
    rw [← heq]
    have hsumI : IntervalIntegrable (fun t ↦ ∑ p : ι × j,
        (G.cell p.1).indicator (fun _ : ℝ ↦ w p) t) volume 0 T := by
      have he : (fun t ↦ ∑ p : ι × j, (G.cell p.1).indicator (fun _ : ℝ ↦ w p) t) =
          ∑ p : ι × j, (G.cell p.1).indicator (fun _ : ℝ ↦ w p) := by
        funext t
        rw [Finset.sum_apply]
      rw [he]
      exact IntervalIntegrable.sum Finset.univ fun p _ ↦ hI p
    refine intervalIntegral.integral_mono_on hT (cellHamiltonian_integrable G hT B x).norm
      hsumI fun t _ ↦ ?_
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by
      by_cases hp : t ∈ G.cell p.1
      · rw [indicator_of_mem hp, indicator_of_mem hp, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      · simp only [indicator_of_notMem hp, norm_zero, le_refl])
  have hq : 0 ≤ ∫ t in 0..T, ‖cellHamiltonian G B x t‖ :=
    intervalIntegral.integral_nonneg_of_forall hT fun _ ↦ norm_nonneg _
  have hF : (∑ p, a p ^ 2) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [a, sq_abs]
  have hG : (∑ p, b p ^ 2) = T * ∑ k, ‖B k‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [b, mul_pow, Real.sq_sqrt (G.length_pos _).le, ← Finset.mul_sum]
    rw [← Finset.sum_mul, G.total_length hT]
  calc
    _ ≤ (∑ p, a p * b p) ^ 2 := pow_le_pow_left₀ hq hsum 2
    _ ≤ (∑ p, a p ^ 2) * (∑ p, b p ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [hF, hG, mul_comm]

end

end QuantumOutputControl

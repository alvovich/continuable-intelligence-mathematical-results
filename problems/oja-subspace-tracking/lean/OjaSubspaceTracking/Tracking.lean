import OjaSubspaceTracking.Energy
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set Real Filter
open scoped Topology Matrix.Norms.Frobenius

namespace OjaSubspaceTracking

private theorem energy_trapping {q q' : ℝ → ℝ} {a t R d k b : ℝ}
    (hR : 0 < R) (hin : b + 2 * k * R + k * R ^ 2 < d * R)
    (h0 : q a ≤ R ^ 2) (hq : ∀ u ∈ Icc a t, HasDerivAt q (q' u) u)
    (hbound : ∀ u ∈ Icc a t, q' u ≤
      2 * √(q u) * (-(d * √(q u)) + b + 2 * k * √(q u) + k * q u)) :
    ∀ u ∈ Icc a t, q u ≤ R ^ 2 := by
  intro u hu
  refine image_le_of_deriv_right_lt_deriv_boundary
    (fun v hv ↦ (hq v hv).continuousAt.continuousWithinAt)
    (fun v hv ↦ (hq v ⟨hv.1, hv.2.le⟩).hasDerivWithinAt)
    (B := fun _ ↦ R ^ 2) h0 (fun v ↦ hasDerivAt_const v _) ?_ hu
  intro v hv hboundary
  have h := hbound v ⟨hv.1, hv.2.le⟩
  change q v = R ^ 2 at hboundary
  rw [hboundary, Real.sqrt_sq hR.le] at h
  exact h.trans_lt (mul_neg_of_pos_of_neg (by positivity) (by linarith))

private theorem regularized_comparison {z q' : ℝ → ℝ} {a t μ b : ℝ}
    (hμ : 0 < μ) (hb : 0 ≤ b) (hz : ∀ u ∈ Icc a t, 0 ≤ z u)
    (hq : ∀ u ∈ Icc a t, HasDerivAt (fun v ↦ z v ^ 2) (q' u) u)
    (hbound : ∀ u ∈ Icc a t, q' u ≤ 2 * z u * (-μ * z u + b)) :
    ∀ u ∈ Icc a t, z u ≤
      Real.exp (-μ * (u - a)) * z a + b / μ * (1 - Real.exp (-μ * (u - a))) := by
  intro u hu
  have ha : a ∈ Icc a t := ⟨le_rfl, hu.1.trans hu.2⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  let f : ℝ → ℝ := fun v ↦ √(z v ^ 2 + δ ^ 2)
  let f' : ℝ → ℝ := fun v ↦ q' v / (2 * f v)
  have hs (v : ℝ) : f v ^ 2 = z v ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  have hp (v : ℝ) : 0 < f v := Real.sqrt_pos.2 (by positivity)
  have hzf (v : ℝ) : z v ≤ f v := by
    nlinarith only [hs v, sq_nonneg δ, hp v]
  have hdf (v : ℝ) : δ ≤ f v := by
    nlinarith only [hs v, sq_nonneg (z v), hp v, hδ]
  have hfa : f a ≤ z a + δ := by
    nlinarith only [hs a, mul_nonneg (hz a ha) hδ.le, hp a, hz a ha, hδ]
  have hd (v : ℝ) (hv : v ∈ Icc a t) : HasDerivAt f (f' v) v :=
    ((hq v hv).add_const (δ ^ 2)).sqrt (by positivity)
  have he (v : ℝ) (hv : v ∈ Ico a t) : f' v ≤ -μ * f v + (b + μ * δ) := by
    have hvt : v ∈ Icc a t := ⟨hv.1, hv.2.le⟩
    have hfpos : 0 < 2 * f v := by positivity
    apply (div_le_iff₀ hfpos).2
    have h₁ := mul_le_mul_of_nonneg_left (hzf v) hb
    have h₂ := mul_le_mul_of_nonneg_left (hdf v) (mul_nonneg hμ.le hδ.le)
    have h₃ := congrArg (fun x : ℝ ↦ μ * x) (hs v)
    nlinarith only [hbound v hvt, h₁, h₂, h₃]
  have h := le_gronwallBound_of_liminf_deriv_right_le
    (fun v hv ↦ (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv _ hr ↦ (hd v ⟨hv.1, hv.2.le⟩).hasDerivWithinAt.liminf_right_slope_le hr)
    hfa he u hu
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hμ.ne')] at h
  have hg : (b + μ * δ) / -μ = -(b / μ) - δ := by
    field_simp
    ring
  rw [hg] at h
  linarith only [hzf u, h]

/-- Every graph solution starting in the closed chart ball stays there and tracks with an
explicit exponential transient and stationary error. The gap d is for the scaled
diagonal entries, and the off-diagonal forcing bound b is kept separate. -/
theorem graph_tracking {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]
    {top : ℝ → r → ℂ} {bot : ℝ → s → ℂ}
    {K11 : ℝ → Matrix r r ℂ} {K12 : ℝ → Matrix r s ℂ}
    {K21 : ℝ → Matrix s r ℂ} {K22 : ℝ → Matrix s s ℂ}
    {Z : ℝ → Matrix s r ℂ} {a t R d k b : ℝ}
    (hR : 0 < R) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (hμ : 0 < d - k * (2 + R)) (hin : b < (d - k * (2 + R)) * R)
    (h0 : ‖Z a‖ ≤ R)
    (hgap : ∀ u ∈ Icc a t, ∀ i j, (bot u i).re - (top u j).re ≤ -d)
    (h11 : ∀ u ∈ Icc a t, ‖K11 u‖ ≤ k) (h12 : ∀ u ∈ Icc a t, ‖K12 u‖ ≤ k)
    (h21 : ∀ u ∈ Icc a t, ‖K21 u‖ ≤ b) (h22 : ∀ u ∈ Icc a t, ‖K22 u‖ ≤ k)
    (hZ : ∀ u ∈ Icc a t, EntryDerivative Z
      (graphField (Matrix.diagonal (top u) - K11 u) (-K12 u) (-K21 u)
        (Matrix.diagonal (bot u) - K22 u) (Z u)) u) :
    ∀ u ∈ Icc a t, ‖Z u‖ ≤ R ∧
      ‖Z u‖ ≤ Real.exp (-(d - k * (2 + R)) * (u - a)) * ‖Z a‖ +
        b / (d - k * (2 + R)) * (1 - Real.exp (-(d - k * (2 + R)) * (u - a))) := by
  let q' := fun u ↦ 2 * pairing (Z u)
    (graphField (Matrix.diagonal (top u) - K11 u) (-K12 u) (-K21 u)
      (Matrix.diagonal (bot u) - K22 u) (Z u))
  have hd (u : ℝ) (hu : u ∈ Icc a t) : HasDerivAt (fun v ↦ ‖Z v‖ ^ 2) (q' u) u :=
    norm_sq_derivative (hZ u hu)
  have hbound (u : ℝ) (hu : u ∈ Icc a t) :
      q' u ≤ 2 * ‖Z u‖ * (-(d * ‖Z u‖) + b + 2 * k * ‖Z u‖ + k * ‖Z u‖ ^ 2) :=
    graph_energy_bound (top u) (bot u) (Z u) (hgap u hu)
      (h11 u hu) (h12 u hu) (h21 u hu) (h22 u hu)
  have hball (u : ℝ) (hu : u ∈ Icc a t) : ‖Z u‖ ≤ R := by
    have h := energy_trapping (q := fun v ↦ ‖Z v‖ ^ 2) (d := d) (k := k) (b := b) hR
      (by nlinarith only [hin])
      (pow_le_pow_left₀ (norm_nonneg _) h0 2) hd
      (fun v hv ↦ by simpa only [Real.sqrt_sq (norm_nonneg _)] using hbound v hv) u hu
    exact le_of_pow_le_pow_left₀ two_ne_zero hR.le h
  have hsharper (u : ℝ) (hu : u ∈ Icc a t) :
      q' u ≤ 2 * ‖Z u‖ * (-(d - k * (2 + R)) * ‖Z u‖ + b) := by
    apply (hbound u hu).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := mul_le_mul_of_nonneg_left (hball u hu) (mul_nonneg hk (norm_nonneg (Z u)))
    nlinarith only [h]
  exact fun u hu ↦ ⟨hball u hu,
    regularized_comparison hμ hb (fun v _ ↦ norm_nonneg (Z v)) hd hsharper u hu⟩

end OjaSubspaceTracking

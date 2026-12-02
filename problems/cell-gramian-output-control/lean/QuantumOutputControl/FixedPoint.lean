import QuantumOutputControl.Topology.Cube

/-! # The finite Euclidean ball fixed point from the cube zero theorem -/

namespace QuantumOutputControl

open QuantumOutputControl.Topology
open Metric

/-- Extend the fixed-point residual by radial clamping and a scalar cutoff. At the boundary
of the enclosing cube it is odd, so the canonical cube zero theorem applies. -/
theorem finite_euclidean_ball_fixed_point {m : Type*} [Fintype m] (r : ℝ) (hr : 0 ≤ r)
    (f : EuclideanSpace ℝ m → EuclideanSpace ℝ m) (hf : Continuous f)
    (hmap : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ r) : ∃ z, ‖z‖ ≤ r ∧ f z = z := by
  rcases eq_or_lt_of_le hr with hzero | hp
  · subst r
    refine ⟨0, by simp, ?_⟩
    exact norm_eq_zero.mp (le_antisymm (hmap 0 (by simp)) (norm_nonneg _))
  classical
  let n := Fintype.card m
  let e : m ≃ Fin n := Fintype.equivFin m
  let q (u : Fin n → ℝ) : EuclideanSpace ℝ m := WithLp.toLp 2 fun i => u (e i)
  let read (z : EuclideanSpace ℝ m) : Fin n → ℝ := fun j => z (e.symm j)
  let x (u : Fin n → ℝ) : EuclideanSpace ℝ m := (2 * r) • q u
  let clamp (z : EuclideanSpace ℝ m) : EuclideanSpace ℝ m := (r / max r ‖z‖) • z
  let w (z : EuclideanSpace ℝ m) : ℝ := max 0 (min 1 (2 - ‖z‖ / r))
  let g (u : Fin n → ℝ) : Fin n → ℝ := read (x u - w (x u) • f (clamp (x u)))
  have hmax (z : EuclideanSpace ℝ m) : 0 < max r ‖z‖ := hp.trans_le (le_max_left _ _)
  have hclamp (z : EuclideanSpace ℝ m) : ‖clamp z‖ ≤ r := by
    change ‖(r / max r ‖z‖) • z‖ ≤ r
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr (hmax z).le), div_mul_eq_mul_div]
    exact (div_le_iff₀ (hmax z)).2 (mul_le_mul_of_nonneg_left (le_max_right _ _) hr)
  have hq : Continuous q :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply (e i))
  have hc : Continuous clamp :=
    (continuous_const.div (continuous_const.max continuous_norm) fun z => (hmax z).ne')
      |>.smul continuous_id
  have hw : Continuous w :=
    continuous_const.max (continuous_const.min (continuous_const.sub (continuous_norm.div_const _)))
  have hx : Continuous x := by
    change Continuous (fun u : Fin n → ℝ => ((2 * r) : ℝ) • q u)
    exact (continuous_const : Continuous (fun _ : Fin n → ℝ => (2 * r : ℝ))).smul hq
  have hread : Continuous read :=
    (continuous_pi fun i => continuous_apply (e.symm i)).comp (PiLp.continuous_ofLp 2 _)
  have hg : Continuous g :=
    hread.comp (hx.sub ((hw.comp hx).smul (hf.comp (hc.comp hx))))
  have hweight (u : Fin n → ℝ) (hu : ‖u‖ = 1) : w (x u) = 0 := by
    have hnorm : ‖u‖ ≤ ‖q u‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
      simpa only [q, PiLp.toLp_apply, e.apply_symm_apply] using
        (PiLp.norm_apply_le (q u) (e.symm j))
    have hb : 2 * r ≤ ‖x u‖ := by
      change 2 * r ≤ ‖((2 * r) : ℝ) • q u‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      simpa only [hu, mul_one] using mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 2 * r)
    exact max_eq_left ((min_le_right _ _).trans
      (sub_nonpos.mpr ((le_div_iff₀ hp).2 hb)))
  have hodd (u : Fin n → ℝ) (hu : u ∈ sphere 0 1) : g (-u) = -g u := by
    rw [mem_sphere, dist_zero_right] at hu
    have hu' : ‖-u‖ = 1 := (norm_neg u).trans hu
    simp only [g, hweight u hu, hweight (-u) hu', zero_smul, sub_zero]
    ext j
    simp only [read, x, q, Pi.neg_apply, PiLp.smul_apply, smul_neg]
  obtain ⟨u, _, hu⟩ := BorsukUlam.cube_borsuk_ulam g hg.continuousOn hodd
  let z := x u
  have hzero : z - w z • f (clamp z) = 0 := by
    ext i
    change (z - w z • f (clamp z)) i = 0
    have h := congrFun hu (e i)
    simpa only [g, read, Equiv.symm_apply_apply, Pi.zero_apply] using h
  have heq : z = w z • f (clamp z) := sub_eq_zero.mp hzero
  have hz : ‖z‖ ≤ r := by
    calc
      ‖z‖ = ‖w z • f (clamp z)‖ := congrArg norm heq
      _ = w z * ‖f (clamp z)‖ := by rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
      _ ≤ 1 * r := mul_le_mul (max_le zero_le_one (min_le_left _ _))
        (hmap _ (hclamp z)) (norm_nonneg _) zero_le_one
      _ = r := one_mul _
  have hzclamp : clamp z = z := by
    change (r / max r ‖z‖) • z = z
    rw [max_eq_left hz, div_self hp.ne', one_smul]
  have hzw : w z = 1 := by
    have hh : ‖z‖ / r ≤ 1 := (div_le_one hp).2 hz
    change max 0 (min 1 (2 - ‖z‖ / r)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  exact ⟨z, hz, by simpa only [hzw, hzclamp, one_smul] using heq.symm⟩

end QuantumOutputControl

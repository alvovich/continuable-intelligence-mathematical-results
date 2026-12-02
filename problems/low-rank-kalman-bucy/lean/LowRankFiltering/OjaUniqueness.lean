import LowRankFiltering.GramianBounds
import Mathlib.Analysis.ODE.ExistUnique

/-! # Both original Oja initial frames have a unique constant solution -/

namespace LowRankFiltering

open Matrix Set
open scoped Matrix.Norms.L2Operator NNReal

noncomputable def rankOneOjaRhs (A : Mat3) (z : Column) : Column :=
  (1 - z * zᵀ) * A * z

private theorem columnTranspose_norm (z : Column) : ‖zᵀ‖ = ‖z‖ := by
  have h : zᴴ = zᵀ := by ext; rfl
  rw [← h,Matrix.l2_opNorm_conjTranspose]

private theorem oja_cubic_bound (A : Mat3) (a b c : Column) :
    ‖a * bᵀ * A * c‖ ≤ ‖a‖ * ‖b‖ * ‖A‖ * ‖c‖ := by
  calc
    _ ≤ ‖a * bᵀ * A‖ * ‖c‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖a * bᵀ‖ * ‖A‖) * ‖c‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ _ := by
      rw [← columnTranspose_norm b]
      gcongr
      exact Matrix.l2_opNorm_mul _ _

set_option maxHeartbeats 1750000 in
-- The cubic expansion displays a uniform spatial Lipschitz constant on every norm ball.
theorem rankOneOjaRhs_lipschitzBound (A : Mat3) {M R : ℝ}
    (hA : ‖A‖ ≤ M) (hR : 0 ≤ R)
    (x y : Column) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖rankOneOjaRhs A x - rankOneOjaRhs A y‖ ≤ M * (1 + 3 * R ^ 2) * ‖x - y‖ := by
  let z := x - y
  let p := z * xᵀ * A * x
  let q := y * zᵀ * A * x
  let r := y * yᵀ * A * z
  have he : rankOneOjaRhs A x - rankOneOjaRhs A y = A * z - ((p + q) + r) := by
    simp only [rankOneOjaRhs,z,p,q,r,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.transpose_sub,Matrix.mul_assoc]
    abel
  have hM : 0 ≤ M := (norm_nonneg A).trans hA
  have hp : ‖p‖ ≤ M * R ^ 2 * ‖z‖ := by
    calc
      _ ≤ ‖z‖ * ‖x‖ * ‖A‖ * ‖x‖ := oja_cubic_bound A z x x
      _ ≤ ‖z‖ * R * M * R := by gcongr
      _ = _ := by ring
  have hq : ‖q‖ ≤ M * R ^ 2 * ‖z‖ := by
    calc
      _ ≤ ‖y‖ * ‖z‖ * ‖A‖ * ‖x‖ := oja_cubic_bound A y z x
      _ ≤ R * ‖z‖ * M * R := by gcongr
      _ = _ := by ring
  have hr : ‖r‖ ≤ M * R ^ 2 * ‖z‖ := by
    calc
      _ ≤ ‖y‖ * ‖y‖ * ‖A‖ * ‖z‖ := oja_cubic_bound A y y z
      _ ≤ R * R * M * ‖z‖ := by gcongr
      _ = _ := by ring
  have ha : ‖A * z‖ ≤ M * ‖z‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  rw [he]
  calc
    _ ≤ ‖A * z‖ + ‖(p + q) + r‖ := norm_sub_le _ _
    _ ≤ ‖A * z‖ + ((‖p‖ + ‖q‖) + ‖r‖) :=
      add_le_add le_rfl ((norm_add_le (p+q) r).trans (add_le_add (norm_add_le p q) le_rfl))
    _ ≤ M * ‖z‖ + ((M * R ^ 2 * ‖z‖ + M * R ^ 2 * ‖z‖)+ M * R ^ 2 * ‖z‖) :=
      add_le_add ha (add_le_add (add_le_add hp hq) hr)
    _ = _ := by unfold z; ring

set_option maxHeartbeats 1450000 in
-- Compactness supplies the common norm ball and a uniform Lipschitz constant for ODE uniqueness.
theorem rankOneOja_constant_unique (A : ℝ → Mat3) (z : Column) {T ε : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (hZ : ∀ t ∈ Icc 0 T, rankOneOjaRhs (A t) z = 0)
    (x : ℝ → Column) (hX : ∀ t ∈ Icc 0 T,
      HasDerivAt x (ε⁻¹ • rankOneOjaRhs (A t) (x t)) t)
    (h0 : x 0 = z) : ∀ t ∈ Icc 0 T, x t = z := by
  have hc : ContinuousOn x (Icc 0 T) := fun t ht => (hX t ht).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨r,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let R := max r ‖z‖
  have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_right _ _)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl,hT⟩)
  let K := |ε⁻¹| * M * (1 + 3 * R ^ 2)
  have hK : 0 ≤ K := by unfold K; positivity
  let s (_ : ℝ) : Set Column := {x | ‖x‖ ≤ R}
  let v (t : ℝ) (x : Column) := ε⁻¹ • rankOneOjaRhs (A t) x
  have hL (t : ℝ) (ht : t ∈ Ico 0 T) : LipschitzOnWith K.toNNReal (v t) (s t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ hK]
    change ‖ε⁻¹ • rankOneOjaRhs (A t) a - ε⁻¹ • rankOneOjaRhs (A t) b‖ ≤ K * ‖a - b‖
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      (rankOneOjaRhs_lipschitzBound (A t) (hM t ⟨ht.1,ht.2.le⟩) hR a b ha hb)
      (abs_nonneg _)).trans_eq (by unfold K; ring)
  have hd (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun _ : ℝ => z) (v t z) (Ici t) t := by
    have hz : v t z = 0 := by simp [v,hZ t ⟨ht.1,ht.2.le⟩]
    rw [hz]
    exact (hasDerivAt_const t z).hasDerivWithinAt
  exact ODE_solution_unique_of_mem_Icc_right (s := s) hL hc
    (fun t ht => (hX t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)
    (fun t ht => (hr t ⟨ht.1,ht.2.le⟩).trans (le_max_left _ _))
    continuousOn_const hd (fun _ _ => show ‖z‖ ≤ R from le_max_right _ _) h0

theorem rightOja_remains_dominant {T ε : ℝ} (hT : 0 ≤ T) (x : ℝ → Column)
    (hX : ∀ t ∈ Icc 0 T, HasDerivAt x
      (ε⁻¹ • rankOneOjaRhs (plant t) (x t)) t)
    (h0 : x 0 = dominant) : ∀ t ∈ Icc 0 T, x t = dominant :=
  rankOneOja_constant_unique plant dominant hT
    ((show Continuous plant by unfold plant; fun_prop).continuousOn)
    (fun t _ => dominant_oja_rhs t) x hX h0

theorem leftOja_remains_dominant {T ε : ℝ} (hT : 0 ≤ T) (x : ℝ → Column)
    (hX : ∀ t ∈ Icc 0 T, HasDerivAt x
      (ε⁻¹ • rankOneOjaRhs (plant t)ᵀ (x t)) t)
    (h0 : x 0 = dominant) : ∀ t ∈ Icc 0 T, x t = dominant :=
  rankOneOja_constant_unique (fun t => (plant t)ᵀ) dominant hT
    ((show Continuous (fun t => (plant t)ᵀ) by unfold plant; fun_prop).continuousOn)
    (fun t _ => dominant_transpose_oja_rhs t) x hX h0

end LowRankFiltering

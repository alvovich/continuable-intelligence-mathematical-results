import PassiveProjectionProducts.Partitions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Topology

namespace PassiveProjectionProducts

noncomputable def angle (t : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt t) * Real.cos (Real.pi / t)

theorem angle_zero : angle 0 = 0 := by simp [angle]

theorem angle_one : angle 1 = -1 := by simp [angle, Real.cos_pi]

theorem abs_angle_le (t : ℝ) : |angle t| ≤ Real.sqrt (Real.sqrt t) := by
  rw [angle, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

theorem continuous_angle : Continuous angle := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst t
    rw [ContinuousAt, angle_zero, tendsto_zero_iff_norm_tendsto_zero]
    have h : Tendsto (fun r : ℝ => Real.sqrt (Real.sqrt r)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => Real.sqrt (Real.sqrt r)) :=
        Real.continuous_sqrt.comp Real.continuous_sqrt
      have ha := hc.continuousAt (x := (0 : ℝ))
      change Tendsto (fun r : ℝ => Real.sqrt (Real.sqrt r)) (𝓝 0)
        (𝓝 (Real.sqrt (Real.sqrt 0))) at ha
      simpa only [Real.sqrt_zero] using ha
    exact squeeze_zero (fun r => norm_nonneg (angle r))
      (fun r => by simpa only [Real.norm_eq_abs] using abs_angle_le r) h
  · unfold angle
    exact (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousAt.mul
      (Real.continuous_cos.continuousAt.comp (continuousAt_const.div continuousAt_id ht))

noncomputable def reciprocal (k : ℕ) : ℝ := 1 / (k : ℝ)

theorem reciprocal_pos {k : ℕ} (hk : 0 < k) : 0 < reciprocal k := by
  unfold reciprocal
  positivity

theorem reciprocal_strict {j k : ℕ} (hj : 0 < j) (hjk : j < k) :
    reciprocal k < reciprocal j := by
  unfold reciprocal
  exact one_div_lt_one_div_of_lt (by exact_mod_cast hj) (by exact_mod_cast hjk)

theorem angle_reciprocal {k : ℕ} (hk : 0 < k) :
    angle (reciprocal k) = Real.sqrt (Real.sqrt (reciprocal k)) * (-1 : ℝ) ^ k := by
  have hne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have he : Real.pi / reciprocal k = (k : ℝ) * Real.pi := by
    unfold reciprocal
    field_simp
  rw [angle, he, Real.cos_nat_mul_pi]

theorem squared_increment_ge {j k : ℕ} (hj : 0 < j) (hjk : j + 1 ≤ k) :
    Real.sqrt (reciprocal k) ≤ (angle (reciprocal j) - angle (reciprocal (j + 1))) ^ 2 := by
  let a := Real.sqrt (Real.sqrt (reciprocal j))
  let b := Real.sqrt (Real.sqrt (reciprocal (j + 1)))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hk : Real.sqrt (reciprocal k) ≤ Real.sqrt (reciprocal (j + 1)) := by
    apply Real.sqrt_le_sqrt
    unfold reciprocal
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hjk)
  rw [angle_reciprocal hj, angle_reciprocal (Nat.zero_lt_succ j), pow_succ]
  change _ ≤ (a * (-1 : ℝ) ^ j - b * ((-1 : ℝ) ^ j * -1)) ^ 2
  have he : (a * (-1 : ℝ) ^ j - b * ((-1 : ℝ) ^ j * -1)) ^ 2 = (a + b) ^ 2 := by
    calc
      _ = ((a + b) * (-1 : ℝ) ^ j) ^ 2 := by ring
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [he]
  calc
    Real.sqrt (reciprocal k) ≤ Real.sqrt (reciprocal (j + 1)) := hk
    _ = b ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
    _ ≤ (a + b) ^ 2 := by nlinarith

/-- The consecutive reciprocal nodes with indices from k to k+n in increasing time. -/
noncomputable def block (k : ℕ) (hk : 0 < k) (n : ℕ) :
    Partition (reciprocal (k + n)) (reciprocal k) :=
  match n with
  | 0 => .point _
  | n + 1 => .step (reciprocal_strict (by omega) (by omega)) (block k hk n)

theorem block_energy (k : ℕ) (hk : 0 < k) (n : ℕ) :
    (n : ℝ) * Real.sqrt (reciprocal (k + n)) ≤ (block k hk n).energy angle := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    have hq : Real.sqrt (reciprocal (k + n + 1)) ≤ Real.sqrt (reciprocal (k + n)) :=
      Real.sqrt_le_sqrt (reciprocal_strict (by omega) (by omega)).le
    have hd := squared_increment_ge (j := k + n) (k := k + n + 1) (by omega) le_rfl
    rw [block, Partition.energy_step, Nat.cast_succ]
    change ((n : ℝ) + 1) * Real.sqrt (reciprocal (k + n + 1)) ≤ _
    rw [add_mul, one_mul]
    rw [add_comm]
    exact add_le_add hd ((mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans ih)

theorem square_block_energy (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / 2 ≤ (block (n ^ 2) (pow_pos hn _) (n ^ 2)).energy angle := by
  refine le_trans ?_ (block_energy _ _ _)
  rw [Nat.cast_pow]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : 1 / (2 * (n : ℝ)) ≤ Real.sqrt (reciprocal (n ^ 2 + n ^ 2)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * (n : ℝ)))]
    apply Real.sqrt_le_sqrt
    unfold reciprocal
    push_cast
    field_simp
    nlinarith
  calc
    (n : ℝ) / 2 = (n : ℝ) ^ 2 * (1 / (2 * (n : ℝ))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem abs_angle_le_quarter {t : ℝ} (ht : t ≤ 1 / 256) : |angle t| ≤ 1 / 4 := by
  refine (abs_angle_le t).trans ?_
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  apply Real.sqrt_le_sqrt
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1 / 4) ^ 2)]
  apply Real.sqrt_le_sqrt
  convert ht using 1
  norm_num

theorem reciprocal_sq_le {n : ℕ} (hn : 16 ≤ n) : reciprocal (n ^ 2) ≤ 1 / 256 := by
  unfold reciprocal
  push_cast
  apply one_div_le_one_div_of_le (by norm_num)
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem exists_square_reciprocal_lt {x : ℝ} (hx : 0 < x) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ 16 ≤ n ∧ reciprocal (n ^ 2) < x := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / x)
  let n := max (max m 16) k
  have hm : m ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have h16 : 16 ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hkn : k ≤ n := le_max_right _ _
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have h16' : (16 : ℝ) ≤ n := by exact_mod_cast h16
  refine ⟨n, hm, h16, ?_⟩
  unfold reciprocal
  push_cast
  rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)]
  have h := (div_lt_iff₀ hx).mp (hk.trans_le hkn')
  exact h.trans_le (by nlinarith [mul_nonneg hx.le (show 0 ≤ (n : ℝ) ^ 2 - n by nlinarith)])

end PassiveProjectionProducts

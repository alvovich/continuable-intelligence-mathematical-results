import CoupledAffineRecovery.Cube

open scoped BigOperators

namespace CoupledAffineRecovery

theorem total_cons {n : ℕ} (b : Bool) (s : Sign n) :
    total (Fin.cons b s) = sign b + total s := by
  simp [total, Fin.sum_univ_succ]

theorem mean_cons {n : ℕ} (f : Sign (n + 1) → ℝ) :
    mean f = mean (fun s : Sign n ↦ (f (Fin.cons false s) + f (Fin.cons true s)) / 2) := by
  have he : (∑ t, f t) = ∑ s : Sign n, (f (Fin.cons false s) + f (Fin.cons true s)) := by
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)
    rw [← e.sum_comp f, Fintype.sum_prod_type]
    simp [e, Finset.sum_add_distrib, add_comm]
    rfl
  have hc : (Fintype.card (Sign (n + 1)) : ℝ) = 2 * Fintype.card (Sign n) := by
    rw [← Fintype.card_congr (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)), Fintype.card_prod]
    norm_num
  simp only [mean, he, hc, div_eq_mul_inv, ← Finset.sum_mul]
  ring

theorem second_moment (n : ℕ) : mean (fun s : Sign n ↦ total s ^ 2) = n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [mean_cons]
    have h (s : Sign n) :
        (total (Fin.cons false s) ^ 2 + total (Fin.cons true s) ^ 2) / 2 =
          total s ^ 2 + 1 := by
      rw [total_cons, total_cons]
      norm_num [sign]
      ring
    simp only [h, mean_add, mean_const, ih, Nat.cast_succ]

theorem fourth_moment (n : ℕ) :
    mean (fun s : Sign n ↦ total s ^ 4) = 3 * (n : ℝ)^2 - 2 * n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [mean_cons]
    have h (s : Sign n) :
        (total (Fin.cons false s) ^ 4 + total (Fin.cons true s) ^ 4) / 2 =
          total s ^ 4 + 6 * total s ^ 2 + 1 := by
      rw [total_cons, total_cons]
      norm_num [sign]
      ring
    simp only [h, mean_add, mean_mul, mean_const, second_moment, ih, Nat.cast_succ]
    ring

theorem mean_cauchy {n : ℕ} (a b : Sign n → ℝ) :
    (mean (fun s ↦ a s * b s))^2 ≤ mean (fun s ↦ a s ^ 2) * mean (fun s ↦ b s ^ 2) := by
  simp only [mean, mul_pow]
  rw [mul_mul_mul_comm, ← sq ((Fintype.card (Sign n) : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b) (sq_nonneg _)

theorem mean_abs_nonneg {n : ℕ} (f : Sign n → ℝ) : 0 ≤ mean (fun s ↦ |f s|) := by
  rw [← mean_const n 0]
  exact mean_le (fun s ↦ abs_nonneg (f s))

theorem constantValue_lower {n : ℕ} (hn : 0 < n) : Real.sqrt ((n : ℝ) / 3) ≤ constantValue n := by
  let u : Sign n → ℝ := fun s ↦ |total s|
  have hu (s : Sign n) : 0 ≤ u s := abs_nonneg _
  have he2 (s : Sign n) : u s ^ 2 = total s ^ 2 := sq_abs _
  have he4 (s : Sign n) : u s ^ 4 = total s ^ 4 := by
    calc
      u s ^ 4 = (u s ^ 2)^2 := by ring
      _ = total s ^ 4 := by rw [he2]; ring
  have h2 : mean (fun s ↦ u s ^ 2) = (n : ℝ) := by simpa only [he2] using second_moment n
  have h4 : mean (fun s ↦ u s ^ 4) = 3 * (n : ℝ)^2 - 2 * n := by
    simpa only [he4] using fourth_moment n
  have hA (s : Sign n) : Real.sqrt (u s) * (u s * Real.sqrt (u s)) = u s ^ 2 := by
    nlinarith only [Real.sq_sqrt (hu s)]
  have hB (s : Sign n) : (u s * Real.sqrt (u s))^2 = u s ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (hu s)]
    ring
  have hC (s : Sign n) : u s * u s ^ 2 = u s ^ 3 := by ring
  have hD (s : Sign n) : (u s ^ 2)^2 = u s ^ 4 := by ring
  have h₁ := mean_cauchy (fun s ↦ Real.sqrt (u s)) (fun s ↦ u s * Real.sqrt (u s))
  simp only [hA, Real.sq_sqrt (hu _), hB, h2] at h₁
  have h₂ := mean_cauchy u (fun s ↦ u s ^ 2)
  simp only [hC, hD, h2, h4] at h₂
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 ≤ constantValue n := mean_abs_nonneg total
  have hp : 0 ≤ mean (fun s ↦ u s ^ 3) := by
    rw [← mean_const n 0]
    exact mean_le (fun s ↦ pow_nonneg (hu s) _)
  change (n : ℝ)^2 ≤ constantValue n * mean (fun s ↦ u s ^ 3) at h₁
  have hs := pow_le_pow_left₀ (sq_nonneg (n : ℝ)) h₁ 2
  rw [mul_pow] at hs
  have hp' : (mean (fun s ↦ u s ^ 3))^2 ≤ 3 * (n : ℝ)^3 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hp' (sq_nonneg (constantValue n))
  have hmain : (n : ℝ) / 3 ≤ constantValue n ^ 2 := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < 3 * (n : ℝ)^3 by positivity)).mp
    calc
      (n : ℝ) / 3 * (3 * (n : ℝ)^3) = ((n : ℝ)^2)^2 := by ring
      _ ≤ constantValue n ^ 2 * (3 * (n : ℝ)^3) := hs.trans hmul
  exact (Real.sqrt_le_left hc).mpr hmain

end CoupledAffineRecovery

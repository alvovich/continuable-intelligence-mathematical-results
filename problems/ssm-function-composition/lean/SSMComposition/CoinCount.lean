import Mathlib

set_option autoImplicit false

/-!
# The probability of no hit
-/

namespace SSMComposition

namespace Coin

theorem card_miss_le {N x : ℕ} (hx : x < N) (w : ℕ) :
    (Finset.univ.filter fun s : Fin N => ¬ (x + N - s) % N < w).card ≤ N - w := by
  have hN : 0 < N := by omega
  calc _ ≤ ((Finset.range N).filter fun d => w ≤ d).card := by
        refine Finset.card_le_card_of_injOn (fun s : Fin N => (x + N - s) % N) ?_ ?_
        · intro s hs
          have h := (Finset.mem_filter.mp hs).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hN), not_lt.mp h⟩
        · intro s _ s' _ h
          have h' : (x + N - s) % N = (x + N - s') % N := h
          have e : ∀ s : Fin N, ((s : ℕ) + (x + N - s) % N) % N = x := fun s => by
            have := s.2
            rw [Nat.add_mod_mod, show (s : ℕ) + (x + N - s) = x + N by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hx]
          have h1 := e s
          have h2 := e s'
          rw [← h'] at h2
          have h3 := Nat.ModEq.add_right_cancel' ((x + N - s) % N) (h1.trans h2.symm)
          exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h3 s.2 s'.2)
    _ = (Finset.Ico w N).card := by
        congr 1
        ext d
        simp [and_comm]
    _ = N - w := Nat.card_Ico w N

theorem sub_le_mul_exp {N : ℕ} (hN : 1 ≤ N) (w : ℕ) :
    ((N - w : ℕ) : ℝ) ≤ N * Real.exp (-(w / N)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases h : w ≤ N
  · rw [Nat.cast_sub h]
    have := Real.add_one_le_exp (-((w : ℝ) / N))
    calc (N : ℝ) - w = N * (-(w / N) + 1) := by field_simp; ring
      _ ≤ _ := by gcongr
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    simp only [Nat.cast_zero]
    positivity

/-- The number of shifts without a hit is at most `N ^ L exp(- r L (L + 1) / (2 N))`. -/
theorem card_no_hit_le {N L : ℕ} (hN : 1 ≤ N) (r : ℕ) (x : ℕ → ℕ) (hx : ∀ i, x i < N) :
    ((Finset.univ.filter fun ω : Fin L → Fin N =>
      ∀ i : Fin L, ¬ (x i + N - ω i) % N < (i + 1) * r).card : ℝ) ≤
        (N : ℝ) ^ L * Real.exp (-(r * (L * (L + 1)) / (2 * N))) := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (Finset.univ.filter fun ω : Fin L → Fin N =>
      ∀ i : Fin L, ¬ (x i + N - ω i) % N < (i + 1) * r) =
      Fintype.piFinset fun i : Fin L =>
        Finset.univ.filter fun s : Fin N => ¬ (x i + N - s) % N < (i + 1) * r := by
    ext ω
    simp
  rw [h1, Fintype.card_piFinset, Nat.cast_prod]
  calc _ ≤ ∏ i : Fin L, ((N : ℝ) * Real.exp (-((((i : ℕ) + 1) * r : ℕ) / N))) := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
        refine le_trans ?_ (sub_le_mul_exp hN _)
        exact_mod_cast card_miss_le (hx i) _
    _ = (N : ℝ) ^ L * Real.exp (∑ i : Fin L, -((((i : ℕ) + 1) * r : ℕ) / N)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Real.exp_sum]
    _ = _ := by
        congr 2
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => -((((i + 1) * r : ℕ) : ℝ) / N)) L]
        clear h1
        induction L with
        | zero => simp
        | succ L ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          field_simp
          ring

/-- If `3 N ≤ r L (L + 1)`, the shifts with a hit are at least two thirds. -/
theorem two_thirds {N L r : ℕ} (hN : 1 ≤ N) (hr : 3 * N ≤ r * (L * (L + 1))) (x : ℕ → ℕ)
    (hx : ∀ i, x i < N) : 2 * N ^ L ≤ 3 * (Finset.univ.filter fun ω : Fin L → Fin N =>
      ∃ i : Fin L, (x i + N - ω i) % N < (i + 1) * r).card := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := card_no_hit_le (L := L) hN r x hx
  have h2 : Real.exp (-(r * (L * (L + 1)) / (2 * N))) ≤ 1 / 3 := by
    have h3 : (3 / 2 : ℝ) ≤ r * (L * (L + 1)) / (2 * N) := by
      rw [le_div_iff₀ (by positivity)]
      have : ((3 * N : ℕ) : ℝ) ≤ (r * (L * (L + 1)) : ℕ) := by exact_mod_cast hr
      push_cast at this
      linarith
    have h4 := Real.quadratic_le_exp_of_nonneg (x := 3 / 2) (by norm_num)
    have h5 : (3 : ℝ) ≤ Real.exp (r * (L * (L + 1)) / (2 * N)) :=
      (by norm_num at h4; linarith : (3 : ℝ) ≤ Real.exp (3 / 2)).trans (Real.exp_le_exp.mpr h3)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h5
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L → Fin N)))
    (fun ω => ∃ i : Fin L, (x i + N - ω i) % N < (i + 1) * r)
  simp only [not_exists, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h3
  have h4 : 3 * (Finset.univ.filter fun ω : Fin L → Fin N =>
      ∀ i : Fin L, ¬ (x i + N - ω i) % N < (i + 1) * r).card ≤ N ^ L := by
    have : (N : ℝ) ^ L * Real.exp (-(r * (L * (L + 1)) / (2 * N))) ≤ (N : ℝ) ^ L * (1 / 3) := by
      gcongr
    have h5 := h1.trans this
    have : (3 * (Finset.univ.filter fun ω : Fin L → Fin N =>
      ∀ i : Fin L, ¬ (x i + N - ω i) % N < (i + 1) * r).card : ℝ) ≤ (N : ℝ) ^ L := by linarith
    exact_mod_cast this
  omega

end Coin

end SSMComposition

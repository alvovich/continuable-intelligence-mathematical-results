import CompletionThreshold.Line
import CompletionThreshold.StatementComplexity

set_option autoImplicit false

/-!
# The refutation of Conjecture 1
-/

namespace CompletionThreshold

open Filter Topology

/-- The weights of the example. -/
noncomputable def exampleWeight (i j : Fin 2) : ℝ := if i = 0 ∧ j = 0 then 0 else 1 / 3

/-- A local minimum is a critical point. -/
theorem first_eq_zero {ι : Type*} [Fintype ι] {c : ι → ι → ℝ} {b u : ι → ℝ}
    (h : IsLocalMin (energy c b) u) (v : ι → ℝ) : first c b u v = 0 := by
  rw [← deriv_energy_line]
  have hc : Tendsto (fun t : ℝ => u + t • v) (𝓝 0) (𝓝 u) := by
    have : Continuous fun t : ℝ => u + t • v := by fun_prop
    simpa using this.tendsto 0
  have h1 : IsLocalMin (fun t : ℝ => energy c b (u + t • v)) 0 := by
    have h2 := hc.eventually h
    have h3 : energy c b (u + (0 : ℝ) • v) = energy c b u := by rw [zero_smul, add_zero]
    refine h2.mono fun t ht => ?_
    simp only [h3]
    exact ht
  exact h1.deriv_eq_zero

/-- The example has no spurious local minimum. -/
theorem example_no_spurious {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ¬ HasSpuriousMin exampleWeight ![p, q] := by
  rintro ⟨u, hu, hsp⟩
  have hu : IsLocalMin (energy exampleWeight ![p, q]) u := hu
  have h0 := first_eq_zero hu ![1, 0]
  have h1 := first_eq_zero hu ![0, 1]
  simp only [first, exampleWeight, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, and_self, if_true, one_ne_zero, false_and, and_false, if_false] at h0 h1
  have e0 : (u 0 * u 1 - p * q) * u 1 = 0 := by linear_combination 3 / 4 * h0
  have e1 : (u 0 * u 1 - p * q) * u 0 + (u 1 ^ 2 - q ^ 2) * u 1 = 0 := by
    linear_combination 3 / 4 * h1
  rcases mul_eq_zero.1 e0 with h | h
  · -- the ground truth
    have h2 : u 0 * u 1 = p * q := by linarith
    have hu1 : u 1 ≠ 0 := fun h' => by
      rw [h', mul_zero] at h2
      exact (mul_pos hp hq).ne h2
    rw [h, zero_mul, zero_add] at e1
    have h3 : u 1 ^ 2 = q ^ 2 := by
      have := (mul_eq_zero.1 e1).resolve_right hu1
      linarith
    have h4 : u 0 ^ 2 = p ^ 2 := by
      have h5 : u 0 ^ 2 * u 1 ^ 2 = p ^ 2 * q ^ 2 := by
        rw [← mul_pow, h2, mul_pow]
      rw [h3] at h5
      exact mul_right_cancel₀ (pow_ne_zero 2 hq.ne') h5
    obtain ⟨i, j, hij⟩ := hsp
    refine hij ?_
    fin_cases i <;> fin_cases j
    · simpa [pow_two] using h4
    · simpa using h2
    · simpa [mul_comm] using h2
    · simpa [pow_two] using h3
  · -- the origin
    rw [h] at e1
    have h2 : u 0 = 0 := by
      have h3 : p * q * u 0 = 0 := by linear_combination -e1
      exact (mul_eq_zero.1 h3).resolve_left (mul_pos hp hq).ne'
    have hu0 : u = 0 := by
      funext i
      fin_cases i
      · exact h2
      · exact h
    rw [hu0] at hu
    have hc : Tendsto (fun t : ℝ => (![0, t] : Fin 2 → ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun t : ℝ => (![0, t] : Fin 2 → ℝ) := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact continuous_const
        · exact continuous_id
      have h4 := h3.tendsto 0
      have h5 : (![0, 0] : Fin 2 → ℝ) = 0 := by
        funext i
        fin_cases i <;> rfl
      rw [h5] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have h3 := hc.eventually hu
    have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < q :=
      (gt_mem_nhds hq).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((h3.and h4).and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht3
    simp only [energy, exampleWeight, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, and_self, if_true, one_ne_zero, false_and, and_false, if_false, Pi.zero_apply]
      at ht1
    have h6 : (q * q) ^ 2 ≤ (t * t - q * q) ^ 2 := by linarith
    have h7 : t * t < q * q := mul_self_lt_mul_self ht0.le ht2
    have h8 : 0 < t * t * (2 * (q * q) - t * t) :=
      mul_pos (mul_pos ht0 ht0) (by linarith [mul_pos hq hq])
    have h9 : (t * t - q * q) ^ 2 = (q * q) ^ 2 - t * t * (2 * (q * q) - t * t) := by ring
    linarith

/-- The example is not degenerate. -/
theorem example_not_degenerate {p q : ℝ} (hq : 0 < q) :
    ¬ Degenerate exampleWeight ![p, q] := by
  rintro ⟨u, hu, i, j, hij⟩
  simp only [value, exampleWeight, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, and_self, if_true, one_ne_zero, false_and, and_false, if_false] at hu
  have h1 : (u 0 * u 1 - p * q) ^ 2 = 0 := by
    have e1 := sq_nonneg (u 0 * u 1 - p * q)
    have e2 := sq_nonneg (u 1 * u 1 - q * q)
    have e3 : (u 1 * u 0 - q * p) ^ 2 = (u 0 * u 1 - p * q) ^ 2 := by ring
    rw [e3] at hu
    linarith
  have h2 : (u 1 * u 1 - q * q) ^ 2 = 0 := by
    have e2 := sq_nonneg (u 1 * u 1 - q * q)
    have e3 : (u 1 * u 0 - q * p) ^ 2 = (u 0 * u 1 - p * q) ^ 2 := by ring
    rw [e3, h1] at hu
    linarith
  have h3 : u 0 * u 1 = p * q := by
    have := pow_eq_zero_iff two_ne_zero |>.1 h1
    linarith
  have h4 : u 1 * u 1 = q * q := by
    have := pow_eq_zero_iff two_ne_zero |>.1 h2
    linarith
  have h5 : u 0 * u 0 = p * p := by
    have h6 : (u 0 * u 0 - p * p) * (q * q) = 0 := by
      have h7 : (u 0 * u 1) * (u 0 * u 1) = (p * q) * (p * q) := by rw [h3]
      rw [← h4]
      linear_combination h7 - p * p * h4
    have := (mul_eq_zero.1 h6).resolve_right (mul_pos hq hq).ne'
    linarith
  refine hij ?_
  fin_cases i <;> fin_cases j
  · simpa using h5
  · simpa using h3
  · simpa [mul_comm] using h3
  · simpa using h4

/-- The weights of the second example. -/
noncomputable def diagWeight (i j : Fin 2) : ℝ := if i = j then 1 / 2 else 0

/-- The second example has no spurious local minimum. -/
theorem diag_no_spurious : ¬ HasSpuriousMin diagWeight ![1, 0] := by
  rintro ⟨u, hu, hsp⟩
  have hu : IsLocalMin (energy diagWeight ![1, 0]) u := hu
  have h0 := first_eq_zero hu ![1, 0]
  have h1 := first_eq_zero hu ![0, 1]
  simp only [first, diagWeight, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, if_true, one_ne_zero, zero_ne_one, if_false] at h0 h1
  have e0 : (u 0 * u 0 - 1) * u 0 = 0 := by linear_combination 1 / 2 * h0
  have e1 : u 1 * (u 1 * u 1) = 0 := by linear_combination 1 / 2 * h1
  have hu1 : u 1 = 0 := by
    rcases mul_eq_zero.1 e1 with h | h
    · exact h
    · exact mul_self_eq_zero.1 h
  rcases mul_eq_zero.1 e0 with h | h
  · obtain ⟨i, j, hij⟩ := hsp
    refine hij ?_
    fin_cases i <;> fin_cases j
    · simpa [sub_eq_zero] using h
    · simp [hu1]
    · simp [hu1]
    · simp [hu1]
  · have hu0 : u = 0 := by
      funext i
      fin_cases i
      · exact h
      · exact hu1
    rw [hu0] at hu
    have hc : Tendsto (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun t : ℝ => (![t, 0] : Fin 2 → ℝ) := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact continuous_id
        · exact continuous_const
      have h4 := h3.tendsto 0
      have h5 : (![0, 0] : Fin 2 → ℝ) = 0 := by
        funext i
        fin_cases i <;> rfl
      rw [h5] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have h3 := hc.eventually hu
    have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      (gt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((h3.and h4).and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht3
    simp only [energy, diagWeight, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, if_true, one_ne_zero, zero_ne_one, if_false, Pi.zero_apply] at ht1
    have h6 : (1 : ℝ) ≤ (t * t - 1) ^ 2 := by linarith
    have h7 : t * t < 1 := by nlinarith
    have h8 : 0 < t * t * (2 - t * t) := mul_pos (mul_pos ht0 ht0) (by linarith)
    have h9 : (t * t - 1) ^ 2 = 1 - t * t * (2 - t * t) := by ring
    linarith

/-- A small number. -/
theorem exists_small {Γ : ℝ} (hΓ : 0 < Γ) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 2 * δ ≤ 1 / Γ := by
  refine ⟨min (1 / 2) (1 / (2 * Γ)), by positivity, ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · have h1 := min_le_right (1 / 2 : ℝ) (1 / (2 * Γ))
    have h2 : 2 * (1 / (2 * Γ)) = 1 / Γ := by field_simp
    linarith

/-- The conjecture fails for `ε ≤ 1 / 2`. -/
theorem not_conjectureOne {ε : ℝ} (hε : ε ≤ 1 / 2) : ¬ ConjectureOne ε := by
  rintro ⟨Γ, hΓ, h⟩
  obtain ⟨δ, hδ0, hδ1, hδΓ⟩ := exists_small hΓ
  refine diag_no_spurious
    (h 2 diagWeight ![1, 0] ?_ ?_ ?_ ?_ ?_ ⟨![1 - δ, δ], ?_, ⟨![1 - δ, -δ], ?_, 0, 1, ?_⟩, ?_⟩)
  · intro i j
    simp only [diagWeight, eq_comm]
  · intro i j
    rw [diagWeight]
    split_ifs
    · exact Or.inr ⟨hε, by norm_num⟩
    · exact Or.inl rfl
  · intro i j
    rw [diagWeight]
    split_ifs <;> norm_num
  · simp only [diagWeight, Fin.sum_univ_two, Fin.isValue, if_true, one_ne_zero, zero_ne_one,
      if_false]
    norm_num
  · simp [Fin.sum_univ_two]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [abs_of_pos (by linarith), abs_of_pos hδ0]
    ring
  · simp [value, diagWeight, Fin.sum_univ_two]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    have : 0 < (1 - δ) * δ := mul_pos (by linarith) hδ0
    intro h'
    linarith
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [abs_of_pos (by linarith), zero_sub, abs_neg, abs_of_pos hδ0]
    linarith

/-- For `ε > 1 / 2` only one weight is positive. -/
theorem exists_single {ε : ℝ} (hε : 1 / 2 < ε) {n : ℕ} {C : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, C i j = C j i) (hC : ∀ i j, C i j = 0 ∨ ε ≤ C i j ∧ C i j ≤ 1)
    (hC0 : ∀ i j, 0 ≤ C i j) (hsum : ∑ i, ∑ j, C i j = 1) :
    ∃ k, C k k ≠ 0 ∧ ∀ b u : Fin n → ℝ, value C b u = C k k * (u k * u k - b k * b k) ^ 2 := by
  classical
  -- two different positions with positive weights are impossible
  have hone : ∀ p q : Fin n × Fin n, p ≠ q → C p.1 p.2 ≠ 0 → C q.1 q.2 = 0 := by
    intro p q hpq hp
    by_contra hq
    have h1 : ε ≤ C p.1 p.2 := ((hC _ _).resolve_left hp).1
    have h2 : ε ≤ C q.1 q.2 := ((hC _ _).resolve_left hq).1
    have h3 : C p.1 p.2 + C q.1 q.2 ≤ ∑ r : Fin n × Fin n, C r.1 r.2 := by
      rw [← Finset.sum_pair (f := fun r : Fin n × Fin n => C r.1 r.2) hpq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ => hC0 _ _
    rw [Fintype.sum_prod_type] at h3
    linarith
  obtain ⟨k, l, hkl⟩ : ∃ k l, C k l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [hcon] at hsum
  have hkl' : k = l := by
    by_contra hne
    refine hkl ?_
    rw [hsym]
    exact hone (k, l) (l, k) (fun h => hne (congrArg Prod.fst h)) hkl
  subst hkl'
  have hzero : ∀ i j, (i, j) ≠ (k, k) → C i j = 0 := fun i j h =>
    hone (k, k) (i, j) (Ne.symm h) hkl
  refine ⟨k, hkl, fun b u => ?_⟩
  rw [value, ← Fintype.sum_prod_type' (f := fun i j => C i j * (u i * u j - b i * b j) ^ 2),
    Finset.sum_eq_single (k, k)]
  · rintro ⟨i, j⟩ _ hij
    simp only [hzero i j hij, zero_mul]
  · simp

/-- For `ε > 1 / 2` and `n ≥ 2` every instance has a spurious local minimum. -/
theorem hasSpuriousMin_of_lt {ε : ℝ} (hε : 1 / 2 < ε) {n : ℕ} (hn : 2 ≤ n)
    {C : Fin n → Fin n → ℝ} (b : Fin n → ℝ) (hsym : ∀ i j, C i j = C j i)
    (hC : ∀ i j, C i j = 0 ∨ ε ≤ C i j ∧ C i j ≤ 1) (hC0 : ∀ i j, 0 ≤ C i j)
    (hsum : ∑ i, ∑ j, C i j = 1) : HasSpuriousMin C b := by
  classical
  obtain ⟨k, -, hval⟩ := exists_single hε hsym hC hC0 hsum
  obtain ⟨l, hl⟩ : ∃ l : Fin n, l ≠ k := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact exists_ne k
  refine ⟨Function.update b l (|b l| + 1), ?_, l, l, ?_⟩
  · refine Filter.Eventually.of_forall fun y => ?_
    rw [hval, hval, Function.update_of_ne (Ne.symm hl), sub_self]
    have : 0 ≤ C k k * (y k * y k - b k * b k) ^ 2 := mul_nonneg (hC0 _ _) (sq_nonneg _)
    simpa using this
  · rw [Function.update_self]
    intro h
    nlinarith [abs_nonneg (b l), abs_mul_abs_self (b l)]

/-- The conjecture holds for `ε > 1 / 2`. -/
theorem conjectureOne_of_lt {ε : ℝ} (hε : 1 / 2 < ε) : ConjectureOne ε := by
  refine ⟨1, one_pos, fun n C b hsym hC hC0 hsum _ hdeg => ?_⟩
  by_cases hn : 2 ≤ n
  · exact hasSpuriousMin_of_lt hε hn b hsym hC hC0 hsum
  · exfalso
    obtain ⟨k, hk, hval⟩ := exists_single hε hsym hC hC0 hsum
    have hone : ∀ i : Fin n, i = k := fun i => by
      have h1 := i.2
      have h2 := k.2
      exact Fin.ext (by omega)
    obtain ⟨b', -, ⟨u, hu, i, j, hij⟩, -⟩ := hdeg
    rw [hval] at hu
    have h1 := (mul_eq_zero.1 hu).resolve_left hk
    have h2 := pow_eq_zero_iff two_ne_zero |>.1 h1
    rw [hone i, hone j] at hij
    exact hij (by linarith)

/-- Conjecture 1. -/
theorem mainComplexity : StatementComplexity := by
  refine ⟨fun ε _ _ => ⟨fun h => ?_, conjectureOne_of_lt⟩, exampleWeight, ?_, ?_, ?_,
    fun Γ hΓ => ?_⟩
  · by_contra hcon
    exact not_conjectureOne (not_lt.1 hcon) h
  · intro i j
    simp only [exampleWeight, and_comm]
  · intro i j
    rw [exampleWeight]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨le_rfl, by norm_num⟩
  · simp only [exampleWeight, Fin.sum_univ_two, Fin.isValue, and_self, if_true, one_ne_zero,
      false_and, and_false, if_false]
    norm_num
  · obtain ⟨δ, hδ0, hδ1, hδΓ⟩ := exists_small hΓ
    refine ⟨![1 - δ, δ], ?_, example_not_degenerate hδ0,
      ⟨![1, 0], ?_, ⟨![2, 0], ?_, 0, 0, ?_⟩, ?_⟩, example_no_spurious (by linarith) hδ0⟩
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      rw [abs_of_pos (by linarith), abs_of_pos hδ0]
      ring
    · simp [Fin.sum_univ_two]
    · simp [value, exampleWeight, Fin.sum_univ_two]
    · norm_num
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        sub_zero]
      rw [abs_of_neg (by linarith), abs_of_pos hδ0]
      linarith

end CompletionThreshold

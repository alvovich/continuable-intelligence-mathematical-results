import QubitMub.Sanity

/-!
# Comparison with the measurement-dependent bound of the source

`criticalOverlap` is the number (C10) and `sourceBound` the right-hand side of (C12) of
arXiv:1906.00448v5. The theorems about them compare numbers; that (C12) is a lower bound for the
robustness is the statement of the source and is not used.
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

variable {d : ℕ}

/-- Statement for families of rank-one projections. -/
theorem le_robustness_of_projections (P Q : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hP : (∀ i, (P i).IsHermitian) ∧ (∀ i, P i * P i = P i) ∧ (∀ i, (P i).rank = 1) ∧
      ∑ i, P i = 1)
    (hQ : (∀ i, (Q i).IsHermitian) ∧ (∀ i, Q i * Q i = Q i) ∧ (∀ i, (Q i).rank = 1) ∧
      ∑ i, Q i = 1) : qMUBValue 3 ≤ robustness P Q := by
  obtain ⟨a, rfl⟩ := exists_basis_of_projections P hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  obtain ⟨b, rfl⟩ := exists_basis_of_projections Q hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2
  exact le_robustness_three a b

/-- The supremum in the robustness of a pair qMUB is attained. -/
theorem jointlyMeasurable_robustness {a b : Bases 3} (hab : IsQMUB a b) :
    JointlyMeasurable (depolarise (robustness (measurement a) (measurement b)) (measurement a))
      (depolarise (robustness (measurement a) (measurement b)) (measurement b)) := by
  rw [robustness_of_isQMUB hab]
  exact jointlyMeasurable_three a b

/-- The literal pair of Eq. (78): the standard basis and the columns of the matrix. -/
theorem isQMUB_basisFun (b : Bases 3) (hb : ∀ i j, (b j).ofLp i = qMUBMatrix i j) :
    IsQMUB (EuclideanSpace.basisFun (Fin 3) ℂ) b := fun i j => by
  rw [EuclideanSpace.basisFun_inner, hb]

/-- A pair with the overlaps `1 / √2` at `(i₀, j₀)`, `(i₀, j₁)`, `(i₁, j₀)` is in neither class of
`StatementEvery`. -/
theorem not_class_of_square {a b : Bases d} {i₀ i₁ j₀ j₁ : Fin d} (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁)
    (h00 : ‖⟪a i₀, b j₀⟫_ℂ‖ = 1 / √2) (h01 : ‖⟪a i₀, b j₁⟫_ℂ‖ = 1 / √2)
    (h10 : ‖⟪a i₁, b j₀⟫_ℂ‖ = 1 / √2) :
    (¬∃ k l, ∀ i j, ¬(i = k ∧ j = l) → ‖⟪a i, b j⟫_ℂ‖ ≤ 697 / 1000) ∧
    ¬∃ k k' l l', ∀ i j, ¬(i = k ∧ j = l) → ¬(i = k' ∧ j = l') →
      ‖⟪a i, b j⟫_ℂ‖ ≤ 681 / 1000 := by
  have hs := one_div_sqrt_two_bounds.1
  have key : ¬∃ k k' l l', ∀ i j, ¬(i = k ∧ j = l) → ¬(i = k' ∧ j = l') →
      ‖⟪a i, b j⟫_ℂ‖ ≤ 697 / 1000 := by
    rintro ⟨k, k', l, l', h⟩
    have cell : ∀ i j, ‖⟪a i, b j⟫_ℂ‖ = 1 / √2 → (i = k ∧ j = l) ∨ (i = k' ∧ j = l') := by
      intro i j e
      by_contra hne
      rw [not_or] at hne
      have := h i j hne.1 hne.2
      linarith
    rcases cell _ _ h00 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases cell _ _ h01 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases cell _ _ h10 with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
      first
        | exact hj e2.symm
        | exact hi f1.symm
        | exact hj (e2.trans f2.symm).symm
  refine ⟨fun ⟨k, l, h⟩ => key ⟨k, k, l, l, fun i j hij _ => h i j hij⟩,
    fun ⟨k, k', l, l', h⟩ => key ⟨k, k', l, l', fun i j hij hij' => ?_⟩⟩
  linarith [h i j hij hij']

/-- The critical overlap (C10) of the source. -/
noncomputable def criticalOverlap (d : ℕ) : ℝ := (d - 2 + √(d ^ 2 + 4 * d - 4)) / (2 * d)

/-- The right-hand side of (C12) of the source, at the overlaps `x = c_-` and `y = c_+`. -/
noncomputable def sourceBound (d : ℕ) (x y : ℝ) : ℝ :=
  ((x + y - 1) * d + 2) / (2 + 2 * (x + y - 1) * d + (1 - x) * (1 - y) * d ^ 2)

/-- The denominator of (C12) is positive. -/
theorem sourceBound_den_pos {d : ℝ} (hd : 1 ≤ d) {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < 2 + 2 * (x + y - 1) * d + (1 - x) * (1 - y) * d ^ 2 := by
  have e : 2 + 2 * (x + y - 1) * d + (1 - x) * (1 - y) * d ^ 2 =
      1 + x * y * (2 * d + 1) + x * (1 - y) + (1 - x) * y + (1 - x) * (1 - y) * (d - 1) ^ 2 := by
    ring
  have h1 : 0 ≤ 1 - x := by linarith
  have h2 : 0 ≤ 1 - y := by linarith
  rw [e]
  positivity

/-- (C12) with `c_+ = 1`. -/
theorem sourceBound_one {x : ℝ} (hx : 0 ≤ x) :
    sourceBound d x 1 = 1 / 2 * (1 + 1 / (1 + x * d)) := by
  have h : 0 < 1 + x * d := by positivity
  have h' : 2 + 2 * (x + 1 - 1) * d + (1 - x) * (1 - 1) * d ^ 2 ≠ 0 := by
    have : 2 + 2 * (x + 1 - 1) * d + (1 - x) * (1 - 1) * d ^ 2 = 2 * (1 + x * d) := by ring
    rw [this]
    positivity
  rw [sourceBound, div_eq_iff h']
  field_simp
  ring

/-- (C12) reaches (80) exactly under this condition. -/
theorem le_sourceBound_iff (hd : 0 < d) {x y k : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hy1 : y ≤ 1) (hk : k = 1 - 2 * √2 / (d * (d + 2 * √2))) :
    qMUBValue d ≤ sourceBound d x y ↔ (k - 1 / √2) * (1 - k) ≤ (k - x) * (y - k) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hD := sourceBound_den_pos hd1 hx hx1 hy hy1
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hv0 : 0 < qMUBValue d := by
    rw [qMUBValue]
    positivity
  have hv : qMUBValue d * (2 * (d + √2)) = d + 2 * √2 := by
    rw [qMUBValue]
    field_simp
    ring
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * √2 / (d * (d + 2 * √2)) := ⟨_, rfl⟩
  have hK' : K * (d * (d + 2 * √2)) = 2 * √2 := by
    rw [hK]
    field_simp
  rw [← hK] at hk
  subst hk
  rw [one_div_sqrt_two, sourceBound, le_div_iff₀ hD]
  generalize qMUBValue d = v at *
  generalize √2 = s at *
  generalize (d : ℝ) = D at *
  have key : 2 * (D + s) * (v * (2 + 2 * (x + y - 1) * D + (1 - x) * (1 - y) * D ^ 2) -
      ((x + y - 1) * D + 2)) =
      2 * (D + s) * (D ^ 2 * v * ((1 - K - s / 2) * (1 - (1 - K)) -
        (1 - K - x) * (y - (1 - K)))) := by
    linear_combination (2 + 2 * (x + y - 1) * D + (1 - x) * (1 - y) * D ^ 2 -
      D ^ 2 * ((1 - K - s / 2) * (1 - (1 - K)) - (1 - K - x) * (y - (1 - K)))) * hv -
      D * (x + y - 1 - s / 2) * hK' + D * hs
  have key' := mul_left_cancel₀ (show 2 * (D + s) ≠ 0 by positivity) key
  have hc : 0 < D ^ 2 * v := by positivity
  rw [← sub_nonpos, key']
  constructor
  · intro h
    by_contra hn
    rw [not_le] at hn
    have := mul_pos hc (sub_pos.2 hn)
    linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)

/-- (C12) with `c_+ = 1` reaches (80) exactly if `c_- ≤ 1 / √2`. -/
theorem le_sourceBound_one_iff (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    qMUBValue d ≤ sourceBound d x 1 ↔ x ≤ 1 / √2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_sourceBound_iff hd hx hx1 zero_le_one le_rfl rfl]
  have hK : 0 < 2 * √2 / (d * (d + 2 * √2)) := by positivity
  rw [mul_le_mul_iff_of_pos_right (by linarith)]
  constructor <;> intro h <;> linarith

/-- The critical overlap is larger than `1 / √2` for `d ≥ 3`. -/
theorem lt_criticalOverlap (hd : 3 ≤ d) : 1 / √2 < criticalOverlap d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) + 1 ≤ √(d ^ 2 + 4 * d - 4) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  refine one_div_sqrt_two_bounds.2.trans ?_
  rw [criticalOverlap, lt_div_iff₀ (by linarith)]
  linarith

theorem sqrt_two_bounds : 14142 / 10000 < √2 ∧ √2 < 14143 / 10000 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
    by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

theorem qMUBValue_lt (hd : 0 < d) {r : ℝ} (hr : r ≤ 1)
    (h : 14143 / 10000 * (2 - 2 * r) ≤ (2 * r - 1) * d) : qMUBValue d < r := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  have hs : 0 < d + √2 := by positivity
  rcases hr.eq_or_lt with rfl | hr
  · exact qMUBValue_lt_one hd
  have h3 : √2 * (2 - 2 * r) < 14143 / 10000 * (2 - 2 * r) :=
    mul_lt_mul_of_pos_right h2 (by linarith)
  have h4 : √2 / (d + √2) < 2 * r - 1 := by
    rw [div_lt_iff₀ hs]
    linarith
  rw [qMUBValue]
  linarith

theorem lt_qMUBValue (hd : 0 < d) {r : ℝ} (hr : r < 1)
    (h : (2 * r - 1) * d ≤ 14142 / 10000 * (2 - 2 * r)) : r < qMUBValue d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  have hs : 0 < d + √2 := by positivity
  have h3 : 14142 / 10000 * (2 - 2 * r) < √2 * (2 - 2 * r) :=
    mul_lt_mul_of_pos_right h1 (by linarith)
  have h4 : 2 * r - 1 < √2 / (d + √2) := by
    rw [lt_div_iff₀ hs]
    linarith
  rw [qMUBValue]
  linarith

theorem criticalOverlap_bounds : (853 / 1000 < criticalOverlap 3 ∧ criticalOverlap 3 < 854 / 1000) ∧
    (911 / 1000 < criticalOverlap 4 ∧ criticalOverlap 4 < 912 / 1000) ∧
    (940 / 1000 < criticalOverlap 5 ∧ criticalOverlap 5 < 941 / 1000) := by
  have h17 : 4118 / 1000 < √17 ∧ √17 < 4124 / 1000 :=
    ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have h28 : 5288 / 1000 < √28 ∧ √28 < 5296 / 1000 :=
    ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have h41 : 6400 / 1000 < √41 ∧ √41 < 6410 / 1000 :=
    ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have e3 : criticalOverlap 3 = (1 + √17) / 6 := by
    rw [criticalOverlap]; norm_num
  have e4 : criticalOverlap 4 = (2 + √28) / 8 := by
    rw [criticalOverlap]; norm_num
  have e5 : criticalOverlap 5 = (3 + √41) / 10 := by
    rw [criticalOverlap]; norm_num
  rw [e3, e4, e5]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h17.1, h17.2, h28.1, h28.2, h41.1, h41.2]

/-- Pairs at which (C12) is larger than (80): one in `ℂ³`, one in each class of `StatementEvery`.
The listed overlaps are the largest one below the critical overlap and the smallest one above. -/
theorem exists_sourceBound_gt :
    (∃ a b : Bases 3, ‖⟪a 0, b 0⟫_ℂ‖ = 24 / 25 ∧ ‖⟪a 1, b 1⟫_ℂ‖ = 24 / 25 ∧ ‖⟪a 2, b 2⟫_ℂ‖ = 1 ∧
      ‖⟪a 0, b 1⟫_ℂ‖ = 7 / 25 ∧ (∀ i j, i ≠ j → ‖⟪a i, b j⟫_ℂ‖ ≤ 7 / 25) ∧
      qMUBValue 3 < sourceBound 3 (7 / 25) (24 / 25)) ∧
    (∃ a b : Bases 4, ‖⟪a 0, b 0⟫_ℂ‖ = 1 ∧ ‖⟪a 1, b 2⟫_ℂ‖ = 2 / 3 ∧
      (∀ i j, ¬(i = 0 ∧ j = 0) → ‖⟪a i, b j⟫_ℂ‖ ≤ 2 / 3) ∧
      qMUBValue 4 < sourceBound 4 (2 / 3) 1) ∧
    ∃ a b : Bases 5, ‖⟪a 0, b 0⟫_ℂ‖ = 1 ∧ ‖⟪a 1, b 1⟫_ℂ‖ = 1 ∧ ‖⟪a 2, b 3⟫_ℂ‖ = 2 / 3 ∧
      (∀ i j, ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) → ‖⟪a i, b j⟫_ℂ‖ ≤ 2 / 3) ∧
      qMUBValue 5 < sourceBound 5 (2 / 3) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_bases_of_orthogonal
      !![24 / 25, 7 / 25, 0; -7 / 25, 24 / 25, 0; 0, 0, (1 : ℝ)] (by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
    refine ⟨a, b, ?_, ?_, ?_, ?_, fun i j hij => ?_, qMUBValue_lt (by norm_num) ?_ ?_⟩
    · rw [hab]; norm_num [abs_div]
    · rw [hab]; norm_num [abs_div]
    · rw [hab]; simp
    · rw [hab]; norm_num [abs_div]
    · rw [hab]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [abs_div]
    · norm_num [sourceBound]
    · norm_num [sourceBound]
  · obtain ⟨a, b, hab⟩ := exists_bases_of_reflection ![0, 1, 1, 1] (n := 3)
      (by simp [dotProduct, Fin.sum_univ_four]; norm_num) (by norm_num)
    refine ⟨a, b, ?_, ?_, fun i j => ?_, qMUBValue_lt (by norm_num) ?_ ?_⟩
    · rw [hab]; simp
    · rw [hab]; simp; norm_num
    · rw [hab]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num [abs_div]
    · norm_num [sourceBound]
    · norm_num [sourceBound]
  · obtain ⟨a, b, hab⟩ := exists_bases_of_reflection ![0, 0, 1, 1, 1] (n := 3)
      (by simp [dotProduct, Fin.sum_univ_five]; norm_num) (by norm_num)
    refine ⟨a, b, ?_, ?_, ?_, fun i j => ?_, qMUBValue_lt (by norm_num) ?_ ?_⟩
    · rw [hab]; simp
    · rw [hab]; simp
    · rw [hab]; simp; norm_num
    · rw [hab]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num [abs_div]
    · norm_num [sourceBound]
    · norm_num [sourceBound]

/-- Pairs at which (C12) is smaller than (80): in `ℂ³` with three and with two overlaps above
`1 / √2`, and one in each class of `StatementEvery`. -/
theorem exists_sourceBound_lt :
    (∃ a b : Bases 3, ‖⟪a 0, b 0⟫_ℂ‖ = 8 / 9 ∧ ‖⟪a 1, b 1⟫_ℂ‖ = 8 / 9 ∧ ‖⟪a 2, b 2⟫_ℂ‖ = 7 / 9 ∧
      (∀ i j, i ≠ j → ‖⟪a i, b j⟫_ℂ‖ ≤ 4 / 9) ∧ sourceBound 3 (7 / 9) (8 / 9) < qMUBValue 3) ∧
    (∃ a b : Bases 3, ‖⟪a 0, b 0⟫_ℂ‖ = 9 / 11 ∧ ‖⟪a 1, b 1⟫_ℂ‖ = 9 / 11 ∧
      (∀ i j, ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) → ‖⟪a i, b j⟫_ℂ‖ ≤ 7 / 11) ∧
      sourceBound 3 (9 / 11) 1 < qMUBValue 3) ∧
    (∃ a b : Bases 4, ‖⟪a 0, b 0⟫_ℂ‖ = 11 / 13 ∧
      (∀ i j, ¬(i = 0 ∧ j = 0) → ‖⟪a i, b j⟫_ℂ‖ ≤ 8 / 13) ∧
      sourceBound 4 (11 / 13) 1 < qMUBValue 4) ∧
    ∃ a b : Bases 5, ‖⟪a 0, b 0⟫_ℂ‖ = 27 / 35 ∧ ‖⟪a 1, b 1⟫_ℂ‖ = 27 / 35 ∧
      (∀ i j, ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) → ‖⟪a i, b j⟫_ℂ‖ ≤ 18 / 35) ∧
      sourceBound 5 (27 / 35) 1 < qMUBValue 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_bases_of_reflection ![1, 1, 4] (n := 18)
      (by simp [dotProduct, Fin.sum_univ_three]; norm_num) (by norm_num)
    refine ⟨a, b, ?_, ?_, ?_, fun i j hij => ?_, lt_qMUBValue (by norm_num) ?_ ?_⟩
    · rw [hab]; simp; norm_num [abs_div]
    · rw [hab]; simp; norm_num [abs_div]
    · rw [hab]; simp; norm_num [abs_div]
    · rw [hab]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [abs_div]
    · norm_num [sourceBound]
    · norm_num [sourceBound]
  · obtain ⟨a, b, hab⟩ := exists_bases_of_reflection ![1, 1, 3] (n := 11)
      (by simp [dotProduct, Fin.sum_univ_three]; norm_num) (by norm_num)
    refine ⟨a, b, ?_, ?_, fun i j => ?_, lt_qMUBValue (by norm_num) ?_ ?_⟩
    · rw [hab]; simp; norm_num [abs_div]
    · rw [hab]; simp; norm_num [abs_div]
    · rw [hab]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num [abs_div]
    · norm_num [sourceBound]
    · norm_num [sourceBound]
  · obtain ⟨a, b, hab⟩ := exists_bases_of_reflection ![1, 2, 2, 2] (n := 13)
      (by simp [dotProduct, Fin.sum_univ_four]; norm_num) (by norm_num)
    refine ⟨a, b, ?_, fun i j => ?_, lt_qMUBValue (by norm_num) ?_ ?_⟩
    · rw [hab]; simp; norm_num [abs_div]
    · rw [hab]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num [abs_div]
    · norm_num [sourceBound]
    · norm_num [sourceBound]
  · obtain ⟨a, b, hab⟩ := exists_bases_of_reflection ![2, 2, 3, 3, 3] (n := 35)
      (by simp [dotProduct, Fin.sum_univ_five]; norm_num) (by norm_num)
    refine ⟨a, b, ?_, ?_, fun i j => ?_, lt_qMUBValue (by norm_num) ?_ ?_⟩
    · rw [hab]; simp; norm_num [abs_div]
    · rw [hab]; simp; norm_num [abs_div]
    · rw [hab]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num [abs_div]
    · norm_num [sourceBound]
    · norm_num [sourceBound]

end QubitMub

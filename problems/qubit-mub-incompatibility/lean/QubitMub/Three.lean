import QubitMub.ThreePivots
import QubitMub.OneLarge

/-!
# Two and three large overlaps in dimension three
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

theorem sum_distinct {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin 3 → ℝ) :
    ∑ x, f x = f i + f j + f k := by
  have h : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    revert i j k
    decide
  rw [h, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton, add_assoc]

theorem distinct_cases {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 2) ∨
      (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
  revert i j k
  decide

theorem eq_of_distinct {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin 3) :
    x = i ∨ x = j ∨ x = k := by
  revert i j k x
  decide

/-- The moduli of the `2 × 2` minors of a unitary matrix. -/
theorem normSq_minor {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U * Uᴴ = 1) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    normSq (U i j * U k k - U i k * U k j) = normSq (U j i) := by
  have h := normSq_adjugate hU i j
  rw [adjugate_fin_three] at h
  rw [← h, ← normSq_neg]
  congr 1
  rcases distinct_cases hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp <;> ring

/-- The bound of one overlap by three others. -/
theorem third_bound (a b : Bases 3) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    normSq (overlap a b i j) * (1 - (1 - ‖overlap a b k k‖ ^ 2) * √2 / 4) ≤
      1 - (‖overlap a b i i‖ ^ 2 + ‖overlap a b j j‖ ^ 2) / 2 - (1 - ‖overlap a b k k‖ ^ 2) / 2 +
        (1 - ‖overlap a b k k‖ ^ 2) * √2 / 8 := by
  have h1 := sum_normSq_overlap a b i
  have h2 := sum_normSq_overlap a b j
  have h3 := sum_normSq_overlap' a b j
  have h4 := sum_normSq_overlap' a b k
  have hm := normSq_minor (overlap_mul_conjTranspose a b) hij hik hjk
  rw [sum_distinct hij hik hjk] at h1 h2 h3 h4
  simp only [normSq_eq_norm_sq] at h1 h2 h3 h4 hm ⊢
  refine third_bound_num (x := ‖overlap a b i k‖) (y := ‖overlap a b k j‖)
    (z := ‖overlap a b j i‖) (norm_nonneg _) (norm_nonneg _)
    (norm_overlap_le_one a b k k) h1 h3 (by linarith) ?_
  rw [← hm]
  have h := abs_norm_sub_norm_le (overlap a b i j * overlap a b k k)
    (overlap a b i k * overlap a b k j)
  rw [norm_mul, norm_mul] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The cell `(i, k)` is bounded through the cell `(j, i)`. -/
theorem overlap_le_of_le (a b : Bases 3) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hc : ‖overlap a b j j‖ ≤ ‖overlap a b k k‖) :
    normSq (overlap a b i k) ≤ normSq (overlap a b j i) := by
  have h2 := sum_normSq_overlap a b j
  have h4 := sum_normSq_overlap' a b k
  rw [sum_distinct hij hik hjk] at h2 h4
  have h := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq] at h
  linarith

/-- The cell `(k, i)` is bounded through the cell `(i, j)`. -/
theorem overlap_le_of_le' (a b : Bases 3) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hc : ‖overlap a b j j‖ ≤ ‖overlap a b k k‖) :
    normSq (overlap a b k i) ≤ normSq (overlap a b i j) := by
  have h2 := sum_normSq_overlap' a b j
  have h4 := sum_normSq_overlap a b k
  rw [sum_distinct hij hik hjk] at h2 h4
  have h := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq] at h
  linarith

/-- The bilinear family with the three diagonal pivots. -/
theorem jointlyMeasurable_of_threePivots (a b : Bases 3) {c : Fin 3 → ℝ} {g : ℝ}
    (hc : ∀ i, c i = ‖overlap a b i i‖) (hc0 : ∀ i, 0 < c i)
    (hg : g * (c 0 + c 1 + c 2 - 1) = 2 * √2 + 3 - 1 / c 0 - 1 / c 1 - 1 / c 2)
    (hgc : ∀ i, 1 ≤ g * c i) (hM1 : ∀ i, (1 - c i) * (g - 1 / c i) ≤ 1)
    (hoff : ∀ i j, i ≠ j → g ^ 2 * normSq (overlap a b i j) ≤
      (1 - (1 - c i) * (g - 1 / c i)) * (1 - (1 - c j) * (g - 1 / c j))) :
    JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
      (depolarise (qMUBValue 3) (measurement b)) := by
  refine jointlyMeasurable_of_pivots (by norm_num) a b (Equiv.refl _) Finset.univ c
    (fun i => (1 - c i) * (g - 1 / c i)) g hc (fun i _ => hc0 i) ?_ (fun i => by simp)
    (fun i _ => hgc i) (fun i _ => hM1 i) fun i j hne => ?_
  · rw [Fin.sum_univ_three, Fin.sum_univ_three]
    linarith
  · exact hoff i j fun e => hne ⟨e.symm, Finset.mem_univ _⟩

/-- For two different indices there is a third one. -/
theorem exists_third {i j : Fin 3} (hij : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
  revert i j
  decide

/-- Three diagonal overlaps at least `1 / √2`. -/
theorem jointlyMeasurable_of_diagLarge (a b : Bases 3) (h : ∀ i, √2 / 2 ≤ ‖overlap a b i i‖) :
    JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
      (depolarise (qMUBValue 3) (measurement b)) := by
  have h0 : 7 / 5 ≤ √2 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, ∀ i, c i = ‖overlap a b i i‖ := ⟨_, fun _ => rfl⟩
  have hl : ∀ i, √2 / 2 ≤ c i := fun i => (h i).trans_eq (hc i).symm
  have h1 : ∀ i, c i ≤ 1 := fun i => (hc i).trans_le (norm_overlap_le_one a b i i)
  have hL : 0 < c 0 + c 1 + c 2 - 1 := by linarith [hl 0, hl 1, hl 2]
  obtain ⟨g, hg⟩ : ∃ g, g * (c 0 + c 1 + c 2 - 1) =
      2 * √2 + 3 - 1 / c 0 - 1 / c 1 - 1 / c 2 := ⟨_, div_mul_cancel₀ _ hL.ne'⟩
  have hgen : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      g * (c i + c j + c k - 1) = 2 * √2 + 3 - 1 / c i - 1 / c j - 1 / c k := by
    intro i j k hij hik hjk
    have e1 := sum_distinct hij hik hjk c
    have e2 := sum_distinct hij hik hjk fun i => 1 / c i
    rw [Fin.sum_univ_three] at e1 e2
    rw [← e1, hg]
    linarith
  refine jointlyMeasurable_of_threePivots a b hc (fun i => by linarith [hl i]) hg ?_ ?_ ?_
  · intro i
    obtain ⟨j, hij⟩ := exists_ne i
    obtain ⟨k, hik, hjk⟩ := exists_third hij.symm
    exact three_pivot_ge (hl i) (hl j) (hl k) (h1 j) (h1 k) (hgen i j k hij.symm hik hjk)
  · intro i
    obtain ⟨j, hij⟩ := exists_ne i
    obtain ⟨k, hik, hjk⟩ := exists_third hij.symm
    exact three_pivot_le (by linarith [hl i]) (by linarith [hl j]) (by linarith [hl k]) (h1 i)
      (h1 j) (h1 k) (hgen i j k hij.symm hik hjk)
  · intro i j hij
    obtain ⟨k, hik, hjk⟩ := exists_third hij
    refine three_pivot_cell (hl i) (hl j) (by linarith [hl k]) (h1 k) (hgen i j k hij hik hjk) ?_
    rw [hc, hc, hc]
    exact third_bound a b hij hik hjk

theorem one_div_sqrt_two : 1 / √2 = √2 / 2 := by
  rw [div_eq_div_iff (by positivity) (by norm_num), Real.mul_self_sqrt (by norm_num), one_mul]

theorem overlap_reindex {d : ℕ} (a b : Bases d) (σ : Equiv.Perm (Fin d)) (i j : Fin d) :
    overlap (a.reindex (Equiv.refl _)) (b.reindex σ.symm) i j = overlap a b i (σ j) := by
  rw [overlap, overlap, OrthonormalBasis.reindex_apply, OrthonormalBasis.reindex_apply,
    Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply]

/-- Three overlaps of at least `1 / √2` in three different rows and columns, dimension three. -/
theorem jointlyMeasurable_of_threeLarge (a b : Bases 3) (σ : Equiv.Perm (Fin 3))
    (h : ∀ i, 1 / √2 ≤ ‖⟪a i, b (σ i)⟫_ℂ‖) :
    JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
      (depolarise (qMUBValue 3) (measurement b)) := by
  refine jointlyMeasurable_of_reindex (Equiv.refl _) σ.symm
    (jointlyMeasurable_of_diagLarge _ _ fun i => ?_)
  rw [overlap_reindex, ← one_div_sqrt_two, overlap_eq_inner]
  exact h i

set_option maxHeartbeats 1600000 in
-- nine cells in one context
/-- Two diagonal overlaps at least `1 / √2`, with the two cells of the third index and of the
smaller one at most `93 / 200`. -/
theorem jointlyMeasurable_of_diagTwo (a b : Bases 3) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hj : √2 / 2 ≤ ‖overlap a b j j‖)
    (hle : ‖overlap a b j j‖ ≤ ‖overlap a b k k‖) (hp : normSq (overlap a b i j) ≤ 93 / 200)
    (hp' : normSq (overlap a b j i) ≤ 93 / 200) :
    JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
      (depolarise (qMUBValue 3) (measurement b)) := by
  have hk := hj.trans hle
  have hpk := (overlap_le_of_le a b hij hik hjk hle).trans hp'
  have hpk' := (overlap_le_of_le' a b hij hik hjk hle).trans hp
  have hall := eq_of_distinct hij hik hjk
  by_cases hi : √2 / 2 ≤ ‖overlap a b i i‖
  · refine jointlyMeasurable_of_diagLarge a b fun x => ?_
    rcases hall x with rfl | rfl | rfl <;> assumption
  have h0 : 7 / 5 ≤ √2 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, ∀ i, c i = ‖overlap a b i i‖ := ⟨_, fun _ => rfl⟩
  have h1 : ∀ i, c i ≤ 1 := fun i => (hc i).trans_le (norm_overlap_le_one a b i i)
  have hpos : 0 < ‖overlap a b j j‖ + ‖overlap a b k k‖ := by linarith
  obtain ⟨g₂, hg₂⟩ : ∃ g, g * (‖overlap a b j j‖ + ‖overlap a b k k‖) =
      2 * √2 + 2 - 1 / ‖overlap a b j j‖ - 1 / ‖overlap a b k k‖ :=
    ⟨_, div_mul_cancel₀ _ hpos.ne'⟩
  rcases le_total (g₂ * ‖overlap a b i i‖) 1 with hgi | hgi
  · -- two pivots
    refine jointlyMeasurable_of_twoPivots (by norm_num) a b hjk hjk hj hk hg₂ ?_ ?_ ?_
    · intro x y hx hyj hyk
      obtain rfl : y = i := by
        rcases hall y with e | e | e
        · exact e
        · exact absurd e hyj
        · exact absurd e hyk
      rcases hx with rfl | rfl
      · exact hp'
      · exact hpk'
    · intro x y hy hxj hxk
      obtain rfl : x = i := by
        rcases hall x with e | e | e
        · exact e
        · exact absurd e hxj
        · exact absurd e hxk
      rcases hy with rfl | rfl
      · exact hp
      · exact hpk
    · intro x y hxj hxk hyj hyk
      obtain rfl : x = i := by
        rcases hall x with e | e | e
        · exact e
        · exact absurd e hxj
        · exact absurd e hxk
      obtain rfl : y = x := by
        rcases hall y with e | e | e
        · exact e
        · exact absurd e hyj
        · exact absurd e hyk
      exact hgi
  · -- three pivots
    have hsm := two_pivot_small hj hk hg₂
    have hg20 : 1 ≤ g₂ * ‖overlap a b j j‖ :=
      two_pivot_ge hj hk (norm_overlap_le_one a b k k) hg₂
    rw [← hc, ← hc] at hg₂
    rw [← hc] at hgi hg20 hj hk hi
    rw [← hc j, ← hc k] at hle
    have hi' := (not_le.1 hi).le
    have hg2p : 0 < g₂ := by
      by_contra hn
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (show 0 ≤ c j by linarith)
      linarith
    have hia : 343 / 500 ≤ c i := le_of_mul_le_mul_left (hsm.trans hgi) hg2p
    have hL : 0 < c i + c j + c k - 1 := by linarith
    obtain ⟨g, hg⟩ : ∃ g, g * (c i + c j + c k - 1) =
        2 * √2 + 3 - 1 / c i - 1 / c j - 1 / c k := ⟨_, div_mul_cancel₀ _ hL.ne'⟩
    have hgcyc : g * (c i + c k + c j - 1) = 2 * √2 + 3 - 1 / c i - 1 / c k - 1 / c j := by
      linarith
    have hgjk : g * (c j + c k + c i - 1) = 2 * √2 + 3 - 1 / c j - 1 / c k - 1 / c i := by
      linarith
    have hgkj : g * (c k + c j + c i - 1) = 2 * √2 + 3 - 1 / c k - 1 / c j - 1 / c i := by
      linarith
    have hgi3 : 1 ≤ g * c i := by
      refine le_of_mul_le_mul_right ?_ hL
      have hci : c i ≠ 0 := by linarith
      have e : g * c i * (c i + c j + c k - 1) =
          c i * (g₂ * (c j + c k)) + (c i - 1) := by
        have : g * c i * (c i + c j + c k - 1) = c i * (g * (c i + c j + c k - 1)) := by ring
        rw [this, hg, hg₂]
        field_simp
        ring
      rw [e]
      have := mul_le_mul_of_nonneg_right hgi (show 0 ≤ c j + c k by linarith)
      linarith
    have hg0 : 0 < g := by
      by_contra hn
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (show 0 ≤ c i by linarith)
      linarith
    have hlow : ∀ x, c i ≤ c x := by
      intro x
      rcases hall x with rfl | rfl | rfl <;> linarith
    have e1 := sum_distinct hij hik hjk c
    have e2 := sum_distinct hij hik hjk fun i => 1 / c i
    rw [Fin.sum_univ_three] at e1 e2
    have hWij := third_bound a b hij hik hjk
    have hWji := third_bound a b hij.symm hjk hik
    have hWik := third_bound a b hik hij hjk.symm
    have hWki := third_bound a b hik.symm hjk.symm hij
    have hWjk := third_bound a b hjk hij.symm hik.symm
    have hWkj := third_bound a b hjk.symm hik.symm hij.symm
    simp only [← hc] at hWij hWji hWik hWki hWjk hWkj
    have hsub : ∀ x y, x ≠ y → normSq (overlap a b x y) ≤ 1 - c x ^ 2 := fun x y hxy => by
      rw [hc, ← normSq_eq_norm_sq]
      linarith [normSq_add_le_row a b x hxy.symm]
    have hsub' : ∀ x y, x ≠ y → normSq (overlap a b x y) ≤ 1 - c y ^ 2 := fun x y hxy => by
      rw [hc, ← normSq_eq_norm_sq]
      linarith [normSq_add_le_col a b y hxy]
    refine jointlyMeasurable_of_threePivots a b hc (fun x => by linarith [hlow x])
      (by rw [e1, hg]; linarith)
      (fun x => hgi3.trans (mul_le_mul_of_nonneg_left (hlow x) hg0.le)) ?_ ?_
    · intro x
      rcases hall x with rfl | rfl | rfl
      · exact three_pivot_le (by linarith) (by linarith) (by linarith) (h1 _) (h1 _) (h1 _) hg
      · exact three_pivot_le (by linarith) (by linarith) (by linarith) (h1 _) (h1 _) (h1 _) hgjk
      · exact three_pivot_le (by linarith) (by linarith) (by linarith) (h1 _) (h1 _) (h1 _) hgkj
    · have hIJ := alpha_cell hia hi' hj (h1 j) hk (h1 k) hg (normSq_nonneg _) hp
        (hsub' i j hij) hWij
      have hJI := alpha_cell hia hi' hj (h1 j) hk (h1 k) hg (normSq_nonneg _) hp'
        (hsub j i hij.symm) (by rw [add_comm (c i ^ 2)]; exact hWji)
      have hIK := alpha_cell hia hi' hk (h1 k) hj (h1 j) hgcyc (normSq_nonneg _) hpk
        (hsub' i k hik) hWik
      have hKI := alpha_cell hia hi' hk (h1 k) hj (h1 j) hgcyc (normSq_nonneg _) hpk'
        (hsub k i hik.symm) (by rw [add_comm (c i ^ 2)]; exact hWki)
      have hJK := three_pivot_cell hj hk (by linarith) (h1 i) hgjk hWjk
      have hKJ := three_pivot_cell hk hj (by linarith) (h1 i) hgkj hWkj
      intro x y hxy
      rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hIJ
      · exact hIK
      · rw [mul_comm (1 - (1 - c x) * (g - 1 / c x))]; exact hJI
      · exact absurd rfl hxy
      · exact hJK
      · rw [mul_comm (1 - (1 - c x) * (g - 1 / c x))]; exact hKI
      · exact hKJ
      · exact absurd rfl hxy

/-- Dimension three: two overlaps of at least `1 / √2` at `(j, σ j)` and `(k, σ k)`, the first not
larger than the second, and `|u_iσj|^2`, `|u_jσi|^2 ≤ 93 / 200` for the third index `i`. -/
theorem jointlyMeasurable_of_alpha (a b : Bases 3) (σ : Equiv.Perm (Fin 3)) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hj : 1 / √2 ≤ ‖⟪a j, b (σ j)⟫_ℂ‖)
    (hle : ‖⟪a j, b (σ j)⟫_ℂ‖ ≤ ‖⟪a k, b (σ k)⟫_ℂ‖)
    (hp : ‖⟪a i, b (σ j)⟫_ℂ‖ ^ 2 ≤ 93 / 200) (hp' : ‖⟪a j, b (σ i)⟫_ℂ‖ ^ 2 ≤ 93 / 200) :
    JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
      (depolarise (qMUBValue 3) (measurement b)) := by
  refine jointlyMeasurable_of_reindex (Equiv.refl _) σ.symm
    (jointlyMeasurable_of_diagTwo _ _ hij hik hjk ?_ ?_ ?_ ?_)
  · rw [overlap_reindex, ← one_div_sqrt_two, overlap_eq_inner]
    exact hj
  · rw [overlap_reindex, overlap_reindex, overlap_eq_inner, overlap_eq_inner]
    exact hle
  · rw [overlap_reindex, normSq_eq_norm_sq, overlap_eq_inner]
    exact hp
  · rw [overlap_reindex, normSq_eq_norm_sq, overlap_eq_inner]
    exact hp'

end QubitMub

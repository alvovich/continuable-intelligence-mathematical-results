import BThreeLowerLimit.Counting

set_option autoImplicit false

namespace BThreeLowerLimit

open Finset

/-- Disjoint boxes under the line `a + b = N`. -/
theorem sum_blocks_le (A : Set ℕ) {e : ℕ → ℕ} (he : Monotone e) {N m : ℕ} (h : e m ≤ N) :
    ∑ i ∈ range m, ((sec A (e (i + 1)) \ sec A (e i)) ×ˢ sec A (N - e (i + 1))).card ≤
      (pairs A N).card := by
  have key : ∀ i j : ℕ, i < j → Disjoint
      ((sec A (e (i + 1)) \ sec A (e i)) ×ˢ sec A (N - e (i + 1)))
      ((sec A (e (j + 1)) \ sec A (e j)) ×ˢ sec A (N - e (j + 1))) := by
    intro i j hij
    rw [disjoint_left]
    intro p hp hp'
    simp only [mem_product, mem_sdiff] at hp hp'
    exact hp'.1.2 (sec_mono A (he hij) hp.1.1)
  rw [← card_biUnion]
  · refine card_le_card fun p hp => ?_
    simp only [mem_biUnion, mem_range, mem_product, mem_sdiff] at hp
    obtain ⟨i, hi, ⟨h1, -⟩, h2⟩ := hp
    have h3 : e (i + 1) ≤ e m := he hi
    have h4 := (mem_sec.1 h1).1.2
    have h5 := (mem_sec.1 h2).1.2
    exact mem_pairs.2 ⟨⟨sec_mono A (h3.trans h) h1, sec_mono A (Nat.sub_le _ _) h2⟩, by omega⟩
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact key i j h'
    · exact (key j i h').symm

/-- Summation by parts against a linear minorant. -/
theorem abel_le {c g : ℕ → ℝ} {κ : ℝ} (h0 : c 0 = 0) (hc : ∀ i, κ * i ≤ c i) (hg : Antitone g)
    (k : ℕ) : κ * ∑ i ∈ range k, g (i + 1) + (c k - κ * k) * g k ≤
      ∑ i ∈ range k, (c (i + 1) - c i) * g (i + 1) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ]
    have h1 := hc k
    have h2 : g (k + 1) ≤ g k := hg k.le_succ
    have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h1)
    push_cast
    nlinarith

/-- A cube comes out of a cube root. -/
theorem cbrt_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x ^ 3 * y) ^ (1 / 3 : ℝ) = x * y ^ (1 / 3 : ℝ) := by
  rw [Real.mul_rpow (pow_nonneg hx 3) hy, ← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
  norm_num

/-- The cube of a cube root. -/
theorem cbrt_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- The Riemann sum of the profile, in integers. -/
noncomputable def profileSum (m : ℕ) : ℝ :=
  ∑ i ∈ range m, ((m : ℝ) ^ 3 - ((i + 1 : ℕ) : ℝ) ^ 3) ^ (1 / 3 : ℝ)

theorem profileSum_nonneg (m : ℕ) : 0 ≤ profileSum m := by
  refine sum_nonneg fun i hi => Real.rpow_nonneg (sub_nonneg.2 ?_) _
  have : ((i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast mem_range.1 hi
  gcongr

/-- A lower bound for the counting function along the cubes. -/
theorem count_lower {A : Set ℕ} {l : ℝ} {x₀ q : ℕ} (hq : x₀ ≤ q)
    (h : ∀ k : ℕ, x₀ ≤ k → l * (k : ℝ) ^ (1 / 3 : ℝ) ≤ (sec A k).card) (i : ℕ) :
    l * (q : ℝ) ^ (1 / 3 : ℝ) * i ≤ (sec A (i ^ 3 * q)).card := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · have h1 : x₀ ≤ i ^ 3 * q := hq.trans (Nat.le_mul_of_pos_left _ (pow_pos hi 3))
    have h2 := h _ h1
    push_cast at h2
    rw [cbrt_mul (Nat.cast_nonneg i) (Nat.cast_nonneg q)] at h2
    calc l * (q : ℝ) ^ (1 / 3 : ℝ) * i = l * (i * (q : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ _ := h2

/-- A lower bound for the counting function forces many pairs. -/
theorem pairs_lower {A : Set ℕ} {l : ℝ} (hl : 0 ≤ l) {x₀ q : ℕ} (hq : x₀ ≤ q)
    (h : ∀ k : ℕ, x₀ ≤ k → l * (k : ℝ) ^ (1 / 3 : ℝ) ≤ (sec A k).card) (m : ℕ) :
    l ^ 2 * ((q : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * profileSum m ≤ (pairs A (m ^ 3 * q)).card := by
  set r : ℝ := (q : ℝ) ^ (1 / 3 : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have he : Monotone fun i : ℕ => i ^ 3 * q := fun i j hij =>
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hij 3)
  set c : ℕ → ℝ := fun i => ((sec A (i ^ 3 * q)).card : ℝ) with hcdef
  set g : ℕ → ℝ := fun i => ((sec A (m ^ 3 * q - i ^ 3 * q)).card : ℝ) with hgdef
  have h0 : c 0 = 0 := by
    simp [hcdef, sec]
  have hc : ∀ i : ℕ, l * r * i ≤ c i := fun i => count_lower hq h i
  have hg : Antitone g := fun i j hij => by
    simp only [hgdef]
    exact_mod_cast card_le_card (sec_mono A (Nat.sub_le_sub_left (he hij) _))
  have hgl : ∀ i ∈ range m,
      l * r * ((m : ℝ) ^ 3 - ((i + 1 : ℕ) : ℝ) ^ 3) ^ (1 / 3 : ℝ) ≤ g (i + 1) := by
    intro i hi
    have hi' : i + 1 ≤ m := mem_range.1 hi
    have hle : (i + 1) ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hi' 3
    rcases hi'.eq_or_lt with h1 | h1
    · rw [h1, sub_self, Real.zero_rpow (by norm_num), mul_zero]
      exact Nat.cast_nonneg _
    · have h2 : (i + 1) ^ 3 < m ^ 3 := Nat.pow_lt_pow_left h1 (by norm_num)
      have h3 : m ^ 3 * q - (i + 1) ^ 3 * q = (m ^ 3 - (i + 1) ^ 3) * q :=
        (Nat.sub_mul _ _ _).symm
      have h4 : x₀ ≤ (m ^ 3 - (i + 1) ^ 3) * q :=
        hq.trans (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt h2))
      have h5 := h _ h4
      rw [← h3] at h5
      refine le_trans (le_of_eq ?_) h5
      rw [h3, Nat.cast_mul, Nat.cast_sub hle, Real.mul_rpow _ (Nat.cast_nonneg q)]
      · push_cast
        ring
      · rw [sub_nonneg]
        exact_mod_cast hle
  have h1 := sum_blocks_le A he (N := m ^ 3 * q) (m := m) le_rfl
  have h2 : ∑ i ∈ range m, (c (i + 1) - c i) * g (i + 1) ≤ (pairs A (m ^ 3 * q)).card := by
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 h1)
    rw [Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    have hs : sec A (i ^ 3 * q) ⊆ sec A ((i + 1) ^ 3 * q) := sec_mono A (he i.le_succ)
    rw [card_product, card_sdiff_of_subset hs, Nat.cast_mul, Nat.cast_sub (card_le_card hs)]
  have h3 := abel_le h0 hc hg m
  have h4 : 0 ≤ (c m - l * r * m) * g m :=
    mul_nonneg (sub_nonneg.2 (hc m)) (Nat.cast_nonneg _)
  have h5 : l * r * profileSum m ≤ ∑ i ∈ range m, g (i + 1) := by
    rw [profileSum, mul_sum]
    exact sum_le_sum hgl
  have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hl hr0)
  calc l ^ 2 * r ^ 2 * profileSum m = l * r * (l * r * profileSum m) := by ring
    _ ≤ (pairs A (m ^ 3 * q)).card := by linarith

end BThreeLowerLimit

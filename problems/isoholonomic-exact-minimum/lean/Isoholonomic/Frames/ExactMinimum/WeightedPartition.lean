import Mathlib

open scoped BigOperators
open Finset

namespace IsoholonomicPartition

/-- Balancing integer class sizes minimizes twice the number of same-class pairs. -/
theorem balanced_pair_count_minimal {C : Type*} [Fintype C]
    (a b : C → ℤ) (q : ℤ)
    (total : (∑ c, a c) = ∑ c, b c)
    (balanced : ∀ c, b c = q ∨ b c = q + 1) :
    (∑ c, b c * (b c - 1)) ≤ ∑ c, a c * (a c - 1) := by
  have hb (c : C) : b c * (b c - 1) = 2 * q * b c - q * (q + 1) := by
    rcases balanced c with h | h <;> rw [h] <;> ring
  have ha (c : C) : 2 * q * a c - q * (q + 1) ≤ a c * (a c - 1) := by
    have h : 0 ≤ (a c - q) * (a c - q - 1) := by
      by_cases hn : a c ≤ q
      · apply mul_nonneg_of_nonpos_of_nonpos <;> omega
      · apply mul_nonneg <;> omega
    linarith only [h]
  calc
    (∑ c, b c * (b c - 1)) = ∑ c, (2 * q * b c - q * (q + 1)) :=
      sum_congr rfl (fun c _ => hb c)
    _ = ∑ c, (2 * q * a c - q * (q + 1)) := by
      simp only [sum_sub_distrib, ← mul_sum, total]
    _ ≤ ∑ c, a c * (a c - 1) := sum_le_sum (fun c _ => ha c)

theorem sum_adjacent_differences (p : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ range m, (p (k + 1) - p k)) = p m - p 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    ring

/-- A spectral pair weight is a sum of rectangle weights indexed by the
discrete intervals containing the pair. The weights are nonnegative for ascending phases. -/
theorem pair_weight_interval_sum (p : ℕ → ℝ) {i j n : ℕ}
    (h0 : p 0 = 0) (h1 : p (n + 1) = 1) (hj : j ≤ n) :
    p (i + 1) * (1 - p (j + 1)) =
      ∑ a ∈ range (i + 1), ∑ b ∈ Ico (j + 1) (n + 1),
        (p (a + 1) - p a) * (p (b + 1) - p b) := by
  have hb : (∑ b ∈ Ico (j + 1) (n + 1), (p (b + 1) - p b)) =
      1 - p (j + 1) := by
    rw [sum_Ico_eq_sub _ (Nat.succ_le_succ hj),
      sum_adjacent_differences, sum_adjacent_differences, h1]
    ring
  simp only [← mul_sum, ← sum_mul, sum_adjacent_differences, h0, sub_zero, hb]


/-- The number of positions of residue `c` in the interval starting at `a` of length `m`. -/
def residueCount (d a m c : ℕ) : ℕ :=
  ∑ j ∈ range m, if (a + j) % d = c then 1 else 0

private theorem add_residue_inj {d a i j : ℕ} (hi : i < d) (hj : j < d)
    (h : (a + i) % d = (a + j) % d) : i = j := by
  have hmod : i ≡ j [MOD d] := Nat.ModEq.add_left_cancel' a h
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hmod

private theorem residueCount_add (d a m n c : ℕ) :
    residueCount d a (m + n) c =
      residueCount d a m c + residueCount d (a + m) n c := by
  unfold residueCount
  rw [sum_range_add]
  simp only [Nat.add_assoc]

private theorem residueCount_full {d : ℕ} (hd : 0 < d) (a : ℕ) (c : Fin d) :
    residueCount d a d c = 1 := by
  let shift : Fin d → Fin d := fun i => ⟨(a + i) % d, Nat.mod_lt _ hd⟩
  have hinj : Function.Injective shift := by
    intro i j hij
    apply Fin.ext
    exact add_residue_inj i.isLt j.isLt (congrArg Fin.val hij)
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hinj) c
  have hi' : (a + i.val) % d = c.val := congrArg Fin.val hi
  unfold residueCount
  rw [sum_eq_single_of_mem i.val (mem_range.mpr i.isLt)]
  · simp [hi']
  · intro j hj hji
    have hne : (a + j) % d ≠ c.val := by
      intro heq
      exact hji (add_residue_inj (mem_range.mp hj) i.isLt (heq.trans hi'.symm))
    simp [hne]

private theorem residueCount_short {d a m c : ℕ} (hm : m ≤ d) :
    residueCount d a m c ≤ 1 := by
  unfold residueCount
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi, hic⟩ := mem_filter.mp hi
  obtain ⟨hj, hjc⟩ := mem_filter.mp hj
  exact add_residue_inj ((mem_range.mp hi).trans_le hm)
    ((mem_range.mp hj).trans_le hm) (hic.trans hjc.symm)

private theorem residueCount_mul_add {d : ℕ} (hd : 0 < d) (c : Fin d)
    (q r a : ℕ) :
    residueCount d a (q * d + r) c = q + residueCount d (a + q * d) r c := by
  induction q generalizing a with
  | zero => simp
  | succ q ih =>
    have h : (q + 1) * d = d + q * d := by rw [Nat.add_mul, one_mul, Nat.add_comm]
    rw [h, Nat.add_assoc d, residueCount_add, residueCount_full hd a c, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1]

/-- Coloring consecutive positions by their residue modulo `d` balances
the counts of every interval, including those starting off the residue boundary. -/
theorem residueCount_balanced {d : ℕ} (hd : 0 < d) (a m : ℕ) (c : Fin d) :
    residueCount d a m c = m / d ∨ residueCount d a m c = m / d + 1 := by
  have hsplit : m / d * d + m % d = m := by simpa [Nat.mul_comm] using Nat.div_add_mod m d
  have hcount := residueCount_mul_add hd c (m / d) (m % d) a
  rw [hsplit] at hcount
  have hr := residueCount_short (d := d) (a := a + m / d * d) (c := c.val)
    (Nat.mod_lt m hd).le
  omega


def roundRobin {d : ℕ} (hd : 0 < d) (i : ℕ) : Fin d :=
  ⟨i % d, Nat.mod_lt i hd⟩

private def classIndicator {d : ℕ} (f : ℕ → Fin d) (a b i : ℕ) (c : Fin d) : ℤ :=
  if a ≤ i ∧ i < b ∧ f i = c then 1 else 0

private def classCount {d : ℕ} (n : ℕ) (f : ℕ → Fin d) (a b : ℕ) (c : Fin d) : ℤ :=
  ∑ i ∈ range n, classIndicator f a b i c

private theorem sum_classCount {d : ℕ} (n : ℕ) (f : ℕ → Fin d) (a b : ℕ) :
    (∑ c, classCount n f a b c) =
      ∑ i ∈ range n, if a ≤ i ∧ i < b then (1 : ℤ) else 0 := by
  unfold classCount
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : a ≤ i ∧ i < b
  · have ha := h.1
    have hb := h.2
    simp [classIndicator, ha, hb]
  · simp [classIndicator, show ¬ (a ≤ i ∧ i < b ∧ f i = _) from fun hx => h ⟨hx.1, hx.2.1⟩, h]

private theorem classCount_roundRobin {d : ℕ} (hd : 0 < d)
    {n a b : ℕ} (hb : b ≤ n) (c : Fin d) :
    classCount n (roundRobin hd) a b c = (residueCount d a (b - a) c : ℤ) := by
  have hs : ((range n).filter fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  calc
    _ = ∑ i ∈ Ico a b, if roundRobin hd i = c then (1 : ℤ) else 0 := by
      rw [← hs, sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases ha : a ≤ i <;> by_cases hb' : i < b <;> simp [classIndicator, ha, hb']
    _ = _ := by
      rw [sum_Ico_eq_sum_range]
      unfold residueCount
      push_cast
      apply sum_congr rfl
      intro i _
      simp [roundRobin, Fin.ext_iff]

private theorem interval_square_count_minimal {d : ℕ} (hd : 0 < d)
    {n a b : ℕ} (hb : b ≤ n) (f : ℕ → Fin d) :
    (∑ c, ((classCount n (roundRobin hd) a b c : ℤ) : ℝ) ^ 2) ≤
      ∑ c, ((classCount n f a b c : ℤ) : ℝ) ^ 2 := by
  have htotal : (∑ c, classCount n f a b c) = ∑ c, classCount n (roundRobin hd) a b c := by
    rw [sum_classCount, sum_classCount]
  have hbalanced (c : Fin d) :
      classCount n (roundRobin hd) a b c = ((b - a) / d : ℕ) ∨
        classCount n (roundRobin hd) a b c = ((b - a) / d : ℕ) + 1 := by
    rw [classCount_roundRobin hd hb]
    rcases residueCount_balanced hd a (b - a) c with h | h <;> rw [h] <;> simp
  have h := balanced_pair_count_minimal _ _ (((b - a) / d : ℕ) : ℤ) htotal hbalanced
  have expand (g : ℕ → Fin d) :
      (∑ c, classCount n g a b c * (classCount n g a b c - 1)) =
        (∑ c, classCount n g a b c ^ 2) - ∑ c, classCount n g a b c := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun c _ => by ring)
  rw [expand, expand, htotal] at h
  have h' : (∑ c, classCount n (roundRobin hd) a b c ^ 2) ≤
      ∑ c, classCount n f a b c ^ 2 := by linarith only [h]
  exact_mod_cast h'


private def width (p : ℕ → ℝ) (k : ℕ) : ℝ := p (k + 1) - p k

private def pairWeight (p : ℕ → ℝ) (i j : ℕ) : ℝ :=
  p (min i j + 1) * (1 - p (max i j + 1))

private theorem pairWeight_rectangles (p : ℕ → ℝ) {i j n : ℕ}
    (hi : i < n) (hj : j < n) (h0 : p 0 = 0) (h1 : p (n + 1) = 1) :
    pairWeight p i j =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1),
        if (a ≤ i ∧ i < b) ∧ (a ≤ j ∧ j < b) then width p a * width p b else 0 := by
  have hmax : max i j ≤ n := max_le hi.le hj.le
  have hleft :
      ((range (n + 1)).filter fun a => a ≤ min i j) = range (min i j + 1) := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  have hright :
      ((range (n + 1)).filter fun b => max i j < b) = Ico (max i j + 1) (n + 1) := by
    ext b
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  unfold pairWeight
  rw [pair_weight_interval_sum p h0 h1 hmax, ← hleft, ← hright]
  simp_rw [sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : a ≤ min i j
  · simp only [ha, if_true]
    apply sum_congr rfl
    intro b _
    have hh : max i j < b ↔ (a ≤ i ∧ i < b) ∧ (a ≤ j ∧ j < b) := by omega
    simp only [hh, width]
  · simp only [ha, if_false]
    symm
    apply sum_eq_zero
    intro b _
    have hh : ¬ ((a ≤ i ∧ i < b) ∧ (a ≤ j ∧ j < b)) := by omega
    simp [hh]

private theorem indicators_product_sum {d : ℕ} (f : ℕ → Fin d) (a b i j : ℕ) :
    (∑ c, (classIndicator f a b i c : ℝ) * (classIndicator f a b j c : ℝ)) =
      if ((a ≤ i ∧ i < b) ∧ (a ≤ j ∧ j < b)) ∧ f i = f j then 1 else 0 := by
  by_cases hi : a ≤ i ∧ i < b
  · by_cases hj : a ≤ j ∧ j < b
    · simp only [classIndicator, hi.1, hi.2, hj.1, hj.2, true_and,
        Int.cast_ite, Int.cast_one, Int.cast_zero]
      rw [sum_eq_single (f i)]
      · simp [eq_comm]
      · intro c _ hc
        simp [Ne.symm hc]
      · simp
    · simp only [hj, and_false, false_and, if_false]
      apply sum_eq_zero
      intro c _
      have h : ¬ (a ≤ j ∧ j < b ∧ f j = c) := fun h => hj ⟨h.1, h.2.1⟩
      simp [classIndicator, h]
  · simp only [hi, false_and, if_false]
    apply sum_eq_zero
    intro c _
    have h : ¬ (a ≤ i ∧ i < b ∧ f i = c) := fun h => hi ⟨h.1, h.2.1⟩
    simp [classIndicator, h]

private def orderedCost {d : ℕ} (n : ℕ) (p : ℕ → ℝ) (f : ℕ → Fin d) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, if f i = f j then pairWeight p i j else 0

private theorem orderedCost_rectangles {d n : ℕ} (p : ℕ → ℝ) (f : ℕ → Fin d)
    (h0 : p 0 = 0) (h1 : p (n + 1) = 1) :
    orderedCost n p f =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), width p a * width p b *
        (∑ c, ((classCount n f a b c : ℤ) : ℝ) ^ 2) := by
  let term := fun (i j a b : ℕ) =>
    if ((a ≤ i ∧ i < b) ∧ (a ≤ j ∧ j < b)) ∧ f i = f j then
      width p a * width p b else 0
  calc
    _ = ∑ ij ∈ (range n) ×ˢ (range n),
          ∑ ab ∈ (range (n + 1)) ×ˢ (range (n + 1)), term ij.1 ij.2 ab.1 ab.2 := by
      unfold orderedCost
      simp only [sum_product]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [pairWeight_rectangles p (mem_range.mp hi) (mem_range.mp hj) h0 h1]
      by_cases heq : f i = f j
      · simp [term, heq]
      · simp [term, heq]
    _ = ∑ ab ∈ (range (n + 1)) ×ˢ (range (n + 1)),
          ∑ ij ∈ (range n) ×ˢ (range n), term ij.1 ij.2 ab.1 ab.2 := sum_comm
    _ = _ := by
      simp only [sum_product]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      let w := width p a * width p b
      change (∑ i ∈ range n, ∑ j ∈ range n, term i j a b) =
        w * ∑ c, ((classCount n f a b c : ℤ) : ℝ) ^ 2
      have ht (i j : ℕ) : term i j a b = w * ∑ c,
          (classIndicator f a b i c : ℝ) * (classIndicator f a b j c : ℝ) := by
        rw [indicators_product_sum]
        dsimp [term, w]
        split_ifs <;> ring
      simp_rw [ht, ← mul_sum]
      congr 1
      calc
        _ = ∑ c, ∑ i ∈ range n, ∑ j ∈ range n,
              (classIndicator f a b i c : ℝ) * (classIndicator f a b j c : ℝ) := by
          conv_lhs =>
            arg 2
            intro i
            rw [sum_comm]
          rw [sum_comm]
        _ = _ := by
          apply sum_congr rfl
          intro c _
          simp_rw [← mul_sum, ← sum_mul, classCount, Int.cast_sum, pow_two]

private theorem orderedCost_minimal {d n : ℕ} (hd : 0 < d)
    (p : ℕ → ℝ) (ascending : ∀ k ≤ n, p k ≤ p (k + 1)) (f : ℕ → Fin d)
    (h0 : p 0 = 0) (h1 : p (n + 1) = 1) :
    orderedCost n p (roundRobin hd) ≤ orderedCost n p f := by
  rw [orderedCost_rectangles p _ h0 h1, orderedCost_rectangles p _ h0 h1]
  apply sum_le_sum
  intro a ha
  apply sum_le_sum
  intro b hb
  apply mul_le_mul_of_nonneg_left
    (interval_square_count_minimal hd (Nat.le_of_lt_succ (mem_range.mp hb)) f)
  exact mul_nonneg (sub_nonneg.mpr (ascending a (Nat.le_of_lt_succ (mem_range.mp ha))))
    (sub_nonneg.mpr (ascending b (Nat.le_of_lt_succ (mem_range.mp hb))))


private theorem symmetric_sum_split (s : Finset ℕ) (h : ℕ → ℕ → ℝ)
    (hs : ∀ i j, h i j = h j i) :
    (∑ i ∈ s, ∑ j ∈ s, h i j) =
      2 * (∑ i ∈ s, ∑ j ∈ s, if i < j then h i j else 0) + ∑ i ∈ s, h i i := by
  have decomp (i j : ℕ) : h i j = (if i < j then h i j else 0) +
      (if j < i then h i j else 0) + (if i = j then h i j else 0) := by
    rcases lt_trichotomy i j with hl | he | hg
    · simp [hl, not_lt_of_gt hl, ne_of_lt hl]
    · simp [he]
    · simp [hg, not_lt_of_gt hg, ne_of_gt hg]
  have swap : (∑ i ∈ s, ∑ j ∈ s, if j < i then h i j else 0) =
      ∑ i ∈ s, ∑ j ∈ s, if i < j then h i j else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs j i]
  have diag : (∑ i ∈ s, ∑ j ∈ s, if i = j then h i j else 0) =
      ∑ i ∈ s, h i i := by
    apply sum_congr rfl
    intro i hi
    simp [hi]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ((if i < j then h i j else 0) +
        (if j < i then h i j else 0) + (if i = j then h i j else 0)) :=
      sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => decomp i j))
    _ = _ := by simp_rw [sum_add_distrib, swap, diag, two_mul]

/-- The strict same-class cost over the ascending phases `p 1, ..., p n`. -/
def sameClassPairCost {d : ℕ} (n : ℕ) (p : ℕ → ℝ) (f : ℕ → Fin d) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, if i < j ∧ f i = f j then
    p (i + 1) * (1 - p (j + 1)) else 0

private theorem orderedCost_split {d : ℕ} (n : ℕ) (p : ℕ → ℝ) (f : ℕ → Fin d) :
    orderedCost n p f = 2 * sameClassPairCost n p f +
      ∑ i ∈ range n, p (i + 1) * (1 - p (i + 1)) := by
  let term := fun i j => if f i = f j then pairWeight p i j else 0
  have hsymm i j : term i j = term j i := by
    simp only [term, pairWeight, min_comm i j, max_comm i j, eq_comm (a := f i)]
  have hdiag i : term i i = p (i + 1) * (1 - p (i + 1)) := by
    simp [term, pairWeight]
  have hstrict i j : (if i < j then term i j else 0) =
      if i < j ∧ f i = f j then p (i + 1) * (1 - p (j + 1)) else 0 := by
    by_cases hij : i < j
    · simp [term, pairWeight, hij, min_eq_left hij.le, max_eq_right hij.le]
    · simp [hij]
  unfold orderedCost sameClassPairCost
  calc
    _ = 2 * (∑ i ∈ range n, ∑ j ∈ range n, if i < j then term i j else 0) +
        ∑ i ∈ range n, term i i := symmetric_sum_split (range n) term hsymm
    _ = _ := by simp_rw [hstrict, hdiag]

/-- Residue classes of ascending phases minimize total within-class pair weight
over every coloring by the available `d` labels. -/
theorem roundRobin_minimizes_pairCost {d n : ℕ} (hd : 0 < d)
    (p : ℕ → ℝ) (ascending : ∀ k ≤ n, p k ≤ p (k + 1)) (f : ℕ → Fin d)
    (h0 : p 0 = 0) (h1 : p (n + 1) = 1) :
    sameClassPairCost n p (roundRobin hd) ≤ sameClassPairCost n p f := by
  have h := orderedCost_minimal hd p ascending f h0 h1
  rw [orderedCost_split, orderedCost_split] at h
  linarith only [h]


theorem roundRobin_pairCost_eq {d : ℕ} (hd : 0 < d) (n : ℕ) (p : ℕ → ℝ) :
    sameClassPairCost n p (roundRobin hd) =
      ∑ i ∈ range n, ∑ j ∈ range n, if i < j ∧ i % d = j % d then
        p (i + 1) * (1 - p (j + 1)) else 0 := by
  simp [sameClassPairCost, roundRobin, Fin.ext_iff]

theorem roundRobin_pairCost_isLeast {d n : ℕ} (hd : 0 < d)
    (p : ℕ → ℝ) (ascending : ∀ k ≤ n, p k ≤ p (k + 1))
    (h0 : p 0 = 0) (h1 : p (n + 1) = 1) :
    IsLeast (Set.range (sameClassPairCost (d := d) n p)) (sameClassPairCost n p (roundRobin hd))
      := by
  refine ⟨⟨roundRobin hd, rfl⟩, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact roundRobin_minimizes_pairCost hd p ascending f h0 h1

example : sameClassPairCost 3 (fun _ => (1 / 2 : ℝ)) (roundRobin (d := 2) (by decide)) =
    (1 / 4 : ℝ) := by
  norm_num [roundRobin_pairCost_eq, sum_range_succ]

end IsoholonomicPartition

#print axioms IsoholonomicPartition.balanced_pair_count_minimal
#print axioms IsoholonomicPartition.pair_weight_interval_sum
#print axioms IsoholonomicPartition.residueCount_balanced
#print axioms IsoholonomicPartition.roundRobin_minimizes_pairCost
#print axioms IsoholonomicPartition.roundRobin_pairCost_eq
#print axioms IsoholonomicPartition.roundRobin_pairCost_isLeast

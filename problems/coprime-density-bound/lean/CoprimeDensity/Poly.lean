import CoprimeDensity.Statement

/-!
# The sums over pairwise coprime sets

The recurrence for the sums, their truncated alternating sums, and the comparison with the full
alternating sum.
-/

set_option autoImplicit false

open Finset

namespace CoprimeDensity

/-- The elements of `F` that are coprime to `m`. -/
def coprimeTo (F : Finset ℕ) (m : ℕ) : Finset ℕ := {n ∈ F | m.Coprime n}

theorem coprimeTo_subset (F : Finset ℕ) (m : ℕ) : coprimeTo F m ⊆ F := filter_subset _ _

theorem coprimeSum_zero (F : Finset ℕ) : coprimeSum F 0 = 1 := by
  unfold coprimeSum
  rw [filter_true_of_mem, powersetCard_zero, sum_singleton, prod_empty]
  intro s hs m hm
  rw [powersetCard_zero, mem_singleton] at hs
  rw [hs] at hm
  exact absurd hm (notMem_empty m)

theorem coprimeSum_one (F : Finset ℕ) : coprimeSum F 1 = ∑ m ∈ F, (1 / m : ℚ) := by
  unfold coprimeSum
  rw [filter_true_of_mem, powersetCard_one, sum_map]
  · simp
  · intro s hs m hm m' hm' hne
    obtain ⟨a, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hs).2
    rw [mem_singleton] at hm hm'
    exact absurd (hm.trans hm'.symm) hne

theorem coprimeSum_nonneg (F : Finset ℕ) (k : ℕ) : 0 ≤ coprimeSum F k :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity

theorem coprimeSum_mono {F G : Finset ℕ} (h : F ⊆ G) (k : ℕ) :
    coprimeSum F k ≤ coprimeSum G k :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (powersetCard_mono h))
    fun _ _ _ => prod_nonneg fun _ _ => by positivity

theorem coprimeSum_eq_zero {F : Finset ℕ} {k : ℕ} (h : #F < k) : coprimeSum F k = 0 := by
  unfold coprimeSum
  rw [powersetCard_eq_empty.2 h, filter_empty, sum_empty]

/-- The recurrence for the sums. -/
theorem coprimeSum_insert {F : Finset ℕ} {m : ℕ} (hm : m ∉ F) (k : ℕ) :
    coprimeSum (insert m F) (k + 1) =
      coprimeSum F (k + 1) + 1 / m * coprimeSum (coprimeTo F m) k := by
  unfold coprimeSum
  rw [powersetCard_succ_insert hm, filter_union, sum_union]
  · congr 1
    rw [filter_image, sum_image]
    · have e : {s ∈ F.powersetCard k | ∀ a ∈ insert m s, ∀ b ∈ insert m s, a ≠ b → a.Coprime b} =
          {s ∈ (coprimeTo F m).powersetCard k | ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a.Coprime b} := by
        ext s
        simp only [mem_filter, mem_powersetCard]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨fun a ha => ?_, h2⟩, fun a ha b hb => h3 a (mem_insert_of_mem ha) b
            (mem_insert_of_mem hb)⟩
          refine mem_filter.2 ⟨h1 ha, h3 m (mem_insert_self _ _) a (mem_insert_of_mem ha) ?_⟩
          rintro rfl
          exact hm (h1 ha)
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1.trans (coprimeTo_subset F m), h2⟩, fun a ha b hb hne => ?_⟩
          rw [mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact absurd rfl hne
          · exact (mem_filter.1 (h1 hb)).2
          · exact (mem_filter.1 (h1 ha)).2.symm
          · exact h3 a ha b hb hne
      rw [mul_sum]
      refine sum_congr e fun s hs => prod_insert fun hms => hm ?_
      exact coprimeTo_subset F m ((mem_powersetCard.1 (mem_filter.1 hs).1).1 hms)
    · intro s hs t ht hst
      have h1 : m ∉ s := fun h => hm ((mem_powersetCard.1 (mem_filter.1 hs).1).1 h)
      have h2 : m ∉ t := fun h => hm ((mem_powersetCard.1 (mem_filter.1 ht).1).1 h)
      have h3 : (insert m s).erase m = (insert m t).erase m := by
        rw [show insert m s = insert m t from hst]
      rwa [erase_insert h1, erase_insert h2] at h3
  · rw [disjoint_left]
    intro s hs ht
    obtain ⟨t, -, rfl⟩ := mem_image.1 (mem_filter.1 ht).1
    exact hm ((mem_powersetCard.1 (mem_filter.1 hs).1).1 (mem_insert_self _ _))

/-- The truncated alternating sum. -/
def trunc (F : Finset ℕ) (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), (-1) ^ k * coprimeSum F k

theorem trunc_zero (F : Finset ℕ) : trunc F 0 = 1 := by
  simp [trunc, coprimeSum_zero]

theorem trunc_succ (F : Finset ℕ) (n : ℕ) :
    trunc F (n + 1) = trunc F n + (-1) ^ (n + 1) * coprimeSum F (n + 1) := by
  unfold trunc
  rw [sum_range_succ]

theorem trunc_one (F : Finset ℕ) : trunc F 1 = 1 - ∑ m ∈ F, (1 / m : ℚ) := by
  rw [trunc_succ, trunc_zero, coprimeSum_one]
  ring

theorem trunc_two (F : Finset ℕ) : trunc F 2 = trunc F 1 + coprimeSum F 2 := by
  rw [trunc_succ]
  ring

theorem trunc_three (F : Finset ℕ) : trunc F 3 = trunc F 2 - coprimeSum F 3 := by
  rw [trunc_succ]
  ring

theorem bound_eq (F : Finset ℕ) : bound F = 1 - trunc F 3 := by
  rw [trunc_three, trunc_two, trunc_one, bound]
  ring

/-- The recurrence for the truncated sums. -/
theorem trunc_insert {F : Finset ℕ} {m : ℕ} (hm : m ∉ F) (n : ℕ) :
    trunc (insert m F) (n + 1) = trunc F (n + 1) - 1 / m * trunc (coprimeTo F m) n := by
  induction n with
  | zero =>
    rw [trunc_one, trunc_one, trunc_zero, sum_insert hm]
    ring
  | succ n ih =>
    rw [trunc_succ, ih, trunc_succ F (n + 1), trunc_succ (coprimeTo F m) n,
      coprimeSum_insert hm]
    ring

/-- The full alternating sum. -/
def full (F : Finset ℕ) : ℚ := trunc F #F

theorem trunc_eq_full {F : Finset ℕ} {n : ℕ} (h : #F ≤ n) : trunc F n = full F := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [trunc_succ, ih, coprimeSum_eq_zero (by omega), mul_zero, add_zero]

theorem full_empty : full ∅ = 1 := trunc_zero ∅

/-- The recurrence for the full sum. -/
theorem full_insert {F : Finset ℕ} {m : ℕ} (hm : m ∉ F) :
    full (insert m F) = full F - 1 / m * full (coprimeTo F m) := by
  rw [← trunc_eq_full (n := #F + 1) (card_insert_le m F), trunc_insert hm,
    trunc_eq_full (Nat.le_succ _), trunc_eq_full (card_le_card (coprimeTo_subset F m))]

/-- A recurrence is applied to pairwise non-coprime elements. -/
theorem pivot {f g : Finset ℕ → ℚ}
    (hfg : ∀ (F : Finset ℕ) (m : ℕ), m ∉ F → f (insert m F) = f F - 1 / m * g (coprimeTo F m))
    {A N : Finset ℕ} (hAN : Disjoint A N) (hA : ∀ m ∈ A, ∀ n ∈ A, ¬ m.Coprime n) :
    f (A ∪ N) = f N - ∑ m ∈ A, 1 / m * g (coprimeTo N m) := by
  induction A using Finset.induction_on with
  | empty => rw [empty_union, sum_empty, sub_zero]
  | insert m A hm ih =>
    have h1 : m ∉ A ∪ N := by
      rw [mem_union, not_or]
      exact ⟨hm, disjoint_left.1 hAN (mem_insert_self _ _)⟩
    have h2 : coprimeTo (A ∪ N) m = coprimeTo N m := by
      unfold coprimeTo
      rw [filter_union, filter_false_of_mem, empty_union]
      exact fun n hn => hA m (mem_insert_self _ _) n (mem_insert_of_mem hn)
    rw [insert_union, hfg _ _ h1, h2,
      ih (disjoint_of_subset_left (subset_insert _ _) hAN) fun a ha b hb =>
        hA a (mem_insert_of_mem ha) b (mem_insert_of_mem hb), sum_insert hm]
    ring

/-- The same for an inequality. -/
theorem pivot_le {f g : Finset ℕ → ℚ} {M : Finset ℕ}
    (hfg : ∀ (F : Finset ℕ) (m : ℕ), m ∉ F → insert m F ⊆ M →
      f F - 1 / m * g (coprimeTo F m) ≤ f (insert m F))
    {A N : Finset ℕ} (hM : A ∪ N ⊆ M) (hAN : Disjoint A N)
    (hA : ∀ m ∈ A, ∀ n ∈ A, ¬ m.Coprime n) :
    f N - ∑ m ∈ A, 1 / m * g (coprimeTo N m) ≤ f (A ∪ N) := by
  induction A using Finset.induction_on with
  | empty => rw [empty_union, sum_empty, sub_zero]
  | insert m A hm ih =>
    have h1 : m ∉ A ∪ N := by
      rw [mem_union, not_or]
      exact ⟨hm, disjoint_left.1 hAN (mem_insert_self _ _)⟩
    have h2 : coprimeTo (A ∪ N) m = coprimeTo N m := by
      unfold coprimeTo
      rw [filter_union, filter_false_of_mem, empty_union]
      exact fun n hn => hA m (mem_insert_self _ _) n (mem_insert_of_mem hn)
    have h3 := hfg (A ∪ N) m h1 (by rwa [insert_union] at hM)
    rw [h2] at h3
    have h4 := ih ((union_subset_union (subset_insert _ _) (Subset.refl _)).trans hM)
      (disjoint_of_subset_left (subset_insert _ _) hAN) fun a ha b hb =>
        hA a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    rw [insert_union, sum_insert hm]
    linarith

/-- Consecutive sums. -/
theorem succ_mul_coprimeSum_le (n : ℕ) : ∀ F : Finset ℕ, #F ≤ n → ∀ k : ℕ,
    ((k : ℚ) + 1) * coprimeSum F (k + 1) ≤ coprimeSum F 1 * coprimeSum F k := by
  induction n with
  | zero =>
    intro F hF k
    rw [coprimeSum_eq_zero (by omega), mul_zero]
    exact mul_nonneg (coprimeSum_nonneg _ _) (coprimeSum_nonneg _ _)
  | succ n ih =>
    intro F hF k
    rcases F.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
    · exact ih ∅ (by simp) k
    cases k with
    | zero =>
      rw [coprimeSum_zero]
      push_cast
      linarith
    | succ j =>
      obtain ⟨G, hG, rfl⟩ : ∃ G, m ∉ G ∧ insert m G = F :=
        ⟨F.erase m, notMem_erase m F, insert_erase hm⟩
      rw [card_insert_of_notMem hG] at hF
      have h1 := ih G (by omega) (j + 1)
      have h2 := ih (coprimeTo G m) ((card_le_card (coprimeTo_subset G m)).trans (by omega)) j
      have h3 := coprimeSum_mono (coprimeTo_subset G m) 1
      have h4 := coprimeSum_mono (coprimeTo_subset G m) (j + 1)
      have h5 := coprimeSum_nonneg (coprimeTo G m) j
      have hw : (0 : ℚ) ≤ 1 / m := by positivity
      rw [coprimeSum_insert hG, coprimeSum_insert hG, coprimeSum_insert hG, coprimeSum_zero]
      push_cast at h1 h2 ⊢
      have h6 := mul_le_mul_of_nonneg_left h2 hw
      have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 h5) hw
      have h8 := mul_le_mul_of_nonneg_left h4 hw
      have h9 : 0 ≤ (1 / m : ℚ) * (1 / m) * coprimeSum (coprimeTo G m) j := by positivity
      nlinarith

/-- The full sum is at least the sum truncated after triples. -/
theorem trunc_three_le_full {F : Finset ℕ} (h : ∑ m ∈ F, (1 / m : ℚ) ≤ 5) :
    trunc F 3 ≤ full F := by
  have hdec : ∀ k, 4 ≤ k → coprimeSum F (k + 1) ≤ coprimeSum F k := by
    intro k hk
    have h1 := succ_mul_coprimeSum_le #F F le_rfl k
    rw [coprimeSum_one] at h1
    have h2 : (4 : ℚ) ≤ k := by exact_mod_cast hk
    have h3 := coprimeSum_nonneg F k
    have h4 : (∑ m ∈ F, (1 / m : ℚ)) * coprimeSum F k ≤ 5 * coprimeSum F k :=
      mul_le_mul_of_nonneg_right h h3
    have h5 := coprimeSum_nonneg F (k + 1)
    nlinarith
  have key : ∀ n, trunc F 3 ≤ trunc F (3 + 2 * n) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have e : 3 + 2 * (n + 1) = 3 + 2 * n + 1 + 1 := by ring
      rw [e, trunc_succ F (3 + 2 * n + 1), trunc_succ F (3 + 2 * n)]
      have h1 : (-1 : ℚ) ^ (3 + 2 * n + 1) = 1 :=
        Even.neg_one_pow ⟨n + 2, by ring⟩
      have h2 : (-1 : ℚ) ^ (3 + 2 * n + 1 + 1) = -1 :=
        Odd.neg_one_pow ⟨n + 2, by ring⟩
      rw [h1, h2]
      have h3 := hdec (3 + 2 * n + 1) (by omega)
      linarith
  rw [← trunc_eq_full (n := 3 + 2 * #F) (by omega)]
  exact key #F

end CoprimeDensity

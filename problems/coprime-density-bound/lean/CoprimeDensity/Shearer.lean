import CoprimeDensity.Poly

/-!
# The lemma of Shearer

The region in which the full alternating sums of all subsets are positive. There the uncovered
density is at least the full alternating sum.
-/

set_option autoImplicit false

open Finset

namespace CoprimeDensity

/-- All subsets have positive full sums. -/
def Region (F : Finset ℕ) : Prop := ∀ G ⊆ F, 0 < full G

theorem Region.subset {F G : Finset ℕ} (h : Region F) (hG : G ⊆ F) : Region G :=
  fun _ hH => h _ (hH.trans hG)

/-- An inequality for real numbers. -/
theorem ratio_step {a a' b b' c d w : ℚ} (ha : 0 < a) (hw : 0 ≤ w) (hd : 0 ≤ d)
    (h1 : a * b' ≤ b * a') (h2 : a * c ≤ b * d) (h3 : 0 ≤ a - w * a') :
    (a - w * a') * c ≤ (b - w * b') * d := by
  have h4 : b * (a - w * a') ≤ (b - w * b') * a := by
    have := mul_le_mul_of_nonneg_left h1 hw
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 hd
  have h6 := mul_le_mul_of_nonneg_left h2 h3
  have h7 : a * ((a - w * a') * c) ≤ a * ((b - w * b') * d) := by linarith
  exact le_of_mul_le_mul_left h7 ha

/-- The ratios of full sums increase when the set is made smaller. -/
theorem ratio (n : ℕ) : ∀ H : Finset ℕ, #H ≤ n → Region H → ∀ G ⊆ H, ∀ (K : ℕ → Prop)
    [DecidablePred K], full H * full {x ∈ G | K x} ≤ full G * full {x ∈ H | K x} := by
  induction n with
  | zero =>
    intro H hH _ G hG K _
    obtain rfl := card_eq_zero.1 (Nat.le_zero.1 hH)
    obtain rfl := subset_empty.1 hG
    exact le_rfl
  | succ n ih =>
    intro H hH hR G hG K _
    by_cases hK : ∀ y ∈ H, K y
    · rw [filter_true_of_mem hK, filter_true_of_mem fun y hy => hK y (hG hy), mul_comm]
    push Not at hK
    obtain ⟨y, hy, hyK⟩ := hK
    obtain ⟨H₀, hH₀, rfl⟩ : ∃ H₀, y ∉ H₀ ∧ insert y H₀ = H :=
      ⟨H.erase y, notMem_erase y H, insert_erase hy⟩
    rw [card_insert_of_notMem hH₀] at hH
    have hR₀ : Region H₀ := hR.subset (subset_insert _ _)
    have hcard : #H₀ ≤ n := by omega
    have hw : (0 : ℚ) ≤ 1 / y := by positivity
    have ha := hR₀ H₀ (Subset.refl _)
    have ha' := hR₀ _ (coprimeTo_subset H₀ y)
    have hfull := hR _ (Subset.refl _)
    rw [full_insert hH₀] at hfull
    rw [filter_insert, if_neg hyK]
    have hd := hR₀ _ (filter_subset K H₀)
    by_cases hyG : y ∈ G
    · obtain ⟨G₀, hG₀, rfl⟩ : ∃ G₀, y ∉ G₀ ∧ insert y G₀ = G :=
        ⟨G.erase y, notMem_erase y G, insert_erase hyG⟩
      have hsub : G₀ ⊆ H₀ := (insert_subset_insert_iff hG₀).1 hG
      rw [filter_insert, if_neg hyK, full_insert hH₀, full_insert hG₀]
      exact ratio_step ha hw hd.le (ih H₀ hcard hR₀ G₀ hsub fun x => y.Coprime x)
        (ih H₀ hcard hR₀ G₀ hsub K) hfull.le
    · have hsub : G ⊆ H₀ := fun x hx => (mem_insert.1 (hG hx)).resolve_left fun h => hyG (h ▸ hx)
      have h1 := ih H₀ hcard hR₀ G hsub K
      have h2 := hR₀ _ ((filter_subset K G).trans hsub)
      refine le_trans ?_ h1
      refine mul_le_mul_of_nonneg_right ?_ h2.le
      rw [full_insert hH₀]
      have := mul_nonneg hw ha'.le
      linarith

/-- The lemma of Shearer, as an inequality for ratios. -/
theorem shearer {U : Finset ℕ → ℚ} {M : Finset ℕ}
    (hU : ∀ (F : Finset ℕ) (m : ℕ), m ∉ F → insert m F ⊆ M →
      U F - 1 / m * U (coprimeTo F m) ≤ U (insert m F)) (n : ℕ) :
    ∀ H : Finset ℕ, #H ≤ n → H ⊆ M → Region H → ∀ (K : ℕ → Prop) [DecidablePred K],
      full H * U {x ∈ H | K x} ≤ U H * full {x ∈ H | K x} := by
  induction n with
  | zero =>
    intro H hH _ _ K _
    obtain rfl := card_eq_zero.1 (Nat.le_zero.1 hH)
    rw [filter_empty, mul_comm]
  | succ n ih =>
    intro H hH hM hR K _
    by_cases hK : ∀ y ∈ H, K y
    · rw [filter_true_of_mem hK, mul_comm]
    push Not at hK
    obtain ⟨y, hy, hyK⟩ := hK
    obtain ⟨H₀, hH₀, rfl⟩ : ∃ H₀, y ∉ H₀ ∧ insert y H₀ = H :=
      ⟨H.erase y, notMem_erase y H, insert_erase hy⟩
    rw [card_insert_of_notMem hH₀] at hH
    have hR₀ : Region H₀ := hR.subset (subset_insert _ _)
    have hM₀ : H₀ ⊆ M := (subset_insert _ _).trans hM
    have hcard : #H₀ ≤ n := by omega
    have hw : (0 : ℚ) ≤ 1 / y := by positivity
    have ha := hR₀ H₀ (Subset.refl _)
    have hfull := hR _ (Subset.refl _)
    rw [full_insert hH₀] at hfull
    rw [filter_insert, if_neg hyK, full_insert hH₀]
    have hd := hR₀ _ (filter_subset K H₀)
    refine (ratio_step ha hw hd.le (ih H₀ hcard hM₀ hR₀ fun x => y.Coprime x)
      (ih H₀ hcard hM₀ hR₀ K) hfull.le).trans ?_
    exact mul_le_mul_of_nonneg_right (hU H₀ y hH₀ hM) hd.le

/-- The lemma of Shearer. -/
theorem full_le {U : Finset ℕ → ℚ} {M : Finset ℕ} (hU1 : U ∅ = 1)
    (hU : ∀ (F : Finset ℕ) (m : ℕ), m ∉ F → insert m F ⊆ M →
      U F - 1 / m * U (coprimeTo F m) ≤ U (insert m F)) {H : Finset ℕ} (hM : H ⊆ M)
    (hR : Region H) : full H ≤ U H := by
  have h := shearer hU #H H le_rfl hM hR fun _ => False
  rw [filter_false, hU1, full_empty, mul_one, mul_one] at h
  exact h

/-- A set with a small sum of reciprocals is in the region. -/
theorem region_aux (n : ℕ) : ∀ G : Finset ℕ, #G ≤ n → ∑ m ∈ G, (1 / m : ℚ) < 1 →
    1 - ∑ m ∈ G, (1 / m : ℚ) ≤ full G ∧ full G ≤ 1 := by
  induction n with
  | zero =>
    intro G hG _
    obtain rfl := card_eq_zero.1 (Nat.le_zero.1 hG)
    rw [sum_empty, sub_zero, full_empty]
    exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    intro G hG h1
    rcases G.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact ih ∅ (by simp) h1
    obtain ⟨H, hH, rfl⟩ : ∃ H, y ∉ H ∧ insert y H = G :=
      ⟨G.erase y, notMem_erase y G, insert_erase hy⟩
    rw [card_insert_of_notMem hH] at hG
    rw [sum_insert hH] at h1 ⊢
    have hw : (0 : ℚ) ≤ 1 / y := by positivity
    have hsub : ∑ m ∈ coprimeTo H y, (1 / m : ℚ) ≤ ∑ m ∈ H, (1 / m : ℚ) :=
      sum_le_sum_of_subset_of_nonneg (coprimeTo_subset H y) fun _ _ _ => by positivity
    obtain ⟨a1, a2⟩ := ih H (by omega) (by linarith)
    obtain ⟨b1, b2⟩ := ih (coprimeTo H y)
      ((card_le_card (coprimeTo_subset H y)).trans (by omega)) (by linarith)
    rw [full_insert hH]
    have h2 : 0 ≤ full (coprimeTo H y) := by linarith
    have h3 := mul_nonneg hw h2
    have h4 := mul_le_mul_of_nonneg_left b2 hw
    constructor <;> linarith

theorem region_of_sum_lt {F : Finset ℕ} (h : ∑ m ∈ F, (1 / m : ℚ) < 1) : Region F := by
  intro G hG
  have h1 : ∑ m ∈ G, (1 / m : ℚ) ≤ ∑ m ∈ F, (1 / m : ℚ) :=
    sum_le_sum_of_subset_of_nonneg hG fun _ _ _ => by positivity
  have := (region_aux #G G le_rfl (by linarith)).1
  linarith

/-- Pairwise non-coprime elements are added to a set of the region. -/
theorem region_union {B V : Finset ℕ} (hV : Region V) (hBV : Disjoint B V)
    (hB : ∀ m ∈ B, ∀ n ∈ B, ¬ m.Coprime n) (h : 0 < full (B ∪ V)) : Region (B ∪ V) := by
  have hfull : ∀ (F : Finset ℕ) (m : ℕ), m ∉ F →
      full (insert m F) = full F - 1 / m * full (coprimeTo F m) := fun F m hm => full_insert hm
  intro G hG
  have e : G = (G ∩ B) ∪ (G ∩ V) := by
    rw [← inter_union_distrib_left, inter_eq_left.2 hG]
  have hd : Disjoint (G ∩ B) (G ∩ V) :=
    disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hBV)
  have hsub : G ∩ V ⊆ V := inter_subset_right
  rw [e, pivot hfull hd fun m hm n hn => hB m (mem_inter.1 hm).2 n (mem_inter.1 hn).2]
  rw [pivot hfull hBV hB] at h
  have hVpos := hV V (Subset.refl _)
  have hGpos := hV _ hsub
  have h1 : ∑ m ∈ G ∩ B, 1 / (m : ℚ) * full (coprimeTo (G ∩ V) m) ≤
      ∑ m ∈ B, 1 / (m : ℚ) * full (coprimeTo (G ∩ V) m) :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun m _ _ =>
      mul_nonneg (by positivity) (hV _ ((coprimeTo_subset _ _).trans hsub)).le
  have h2 : full V * ∑ m ∈ B, 1 / (m : ℚ) * full (coprimeTo (G ∩ V) m) ≤
      full (G ∩ V) * ∑ m ∈ B, 1 / (m : ℚ) * full (coprimeTo V m) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun m _ => ?_
    have h3 := ratio #V V le_rfl hV (G ∩ V) hsub fun x => m.Coprime x
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℚ) ≤ 1 / m by positivity)
    unfold coprimeTo
    linarith
  have h5 := mul_pos hGpos h
  have h6 : 0 < full V * (full (G ∩ V) -
      ∑ m ∈ B, 1 / (m : ℚ) * full (coprimeTo (G ∩ V) m)) := by linarith
  have h7 := (mul_pos_iff_of_pos_left hVpos).1 h6
  linarith

end CoprimeDensity

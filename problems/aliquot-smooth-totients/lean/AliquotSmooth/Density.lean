import AliquotSmooth.Blocks

/-!
# Few primes that divide exactly once

The integers with at most `j` primes that divide them exactly once have upper density at most
`θ`, for every `θ > 0`.
-/

set_option autoImplicit false

open Finset Filter

namespace AliquotSmooth

theorem cast_factor {p : ℕ} (hp : p.Prime) :
    (((p ^ 2 - (p - 1) : ℕ) : ℝ)) = (p : ℝ) ^ 2 * (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
  have h1 : p - 1 ≤ p ^ 2 := (Nat.sub_le p 1).trans (Nat.le_self_pow two_ne_zero p)
  have h2 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
  field_simp

/-- The integers below `X` with no prime of `B` dividing them exactly once. -/
theorem card_no_simple_le (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (X : ℕ) :
    (#{x ∈ range X | ∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} : ℝ) ≤
      (X + ∏ p ∈ B, (p : ℝ) ^ 2) * ∏ p ∈ B, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
  set Q := ∏ p ∈ B, p ^ 2 with hQdef
  have hQ : 0 < Q := prod_pos fun p hp => pow_pos (hB p hp).pos 2
  set L := Q * (X / Q + 1) with hLdef
  have hL : 0 < L := Nat.mul_pos hQ (Nat.succ_pos _)
  have hXL : X ≤ L := (Nat.lt_mul_div_succ X hQ).le
  have hLX : L ≤ X + Q := by
    rw [hLdef, mul_add, mul_one]
    have := Nat.mul_div_le X Q
    omega
  have h1 := card_no_simple B hB hL (dvd_mul_right Q _)
  have h2 : #{x ∈ range X | ∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} ≤
      #{x ∈ range L | ∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} :=
    card_le_card (filter_subset_filter _ (range_subset_range.2 hXL))
  have hQR : ((Q : ℕ) : ℝ) = ∏ p ∈ B, (p : ℝ) ^ 2 := by rw [hQdef]; push_cast; rfl
  have hQpos : (0 : ℝ) < ∏ p ∈ B, (p : ℝ) ^ 2 := by rw [← hQR]; exact_mod_cast hQ
  have h3 : (#{x ∈ range L | ∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} : ℝ) * ∏ p ∈ B, (p : ℝ) ^ 2 =
      (L : ℝ) * ((∏ p ∈ B, (p : ℝ) ^ 2) * ∏ p ∈ B, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2)) := by
    have h4 : ((#{x ∈ range L | ∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} * Q : ℕ) : ℝ) =
        ((L * ∏ p ∈ B, (p ^ 2 - (p - 1)) : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_mul, hQR, Nat.cast_prod] at h4
    rw [h4, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun p hp => cast_factor (hB p hp)
  have hP : 0 ≤ ∏ p ∈ B, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
    refine prod_nonneg fun p hp => ?_
    have h2p : (2 : ℝ) ≤ p := by exact_mod_cast (hB p hp).two_le
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have h5 : (#{x ∈ range L | ∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} : ℝ) =
      (L : ℝ) * ∏ p ∈ B, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
    have := h3
    rw [mul_left_comm] at this
    exact mul_right_cancel₀ hQpos.ne' (by linarith)
  have h6 : (L : ℝ) ≤ X + ∏ p ∈ B, (p : ℝ) ^ 2 := by
    rw [← hQR]
    exact_mod_cast hLX
  calc (#{x ∈ range X | ∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} : ℝ)
      ≤ #{x ∈ range L | ∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} := by exact_mod_cast h2
    _ = (L : ℝ) * ∏ p ∈ B, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) := h5
    _ ≤ _ := mul_le_mul_of_nonneg_right h6 hP

/-- The product is at most an exponential. -/
theorem prod_le_exp (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∏ p ∈ B, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) ≤ Real.exp (-∑ p ∈ B, 1 / (2 * (p : ℝ))) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod (fun p hp => ?_) fun p hp => ?_
  · have h2p : (2 : ℝ) ≤ p := by exact_mod_cast (hB p hp).two_le
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  · have h2p : (2 : ℝ) ≤ p := by exact_mod_cast (hB p hp).two_le
    have h1 : 1 / (2 * (p : ℝ)) ≤ ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 := Real.add_one_le_exp (-(1 / (2 * (p : ℝ))))
    linarith

/-- The sum of `1 / (2p)` over the primes in an interval is as large as we like. -/
theorem exists_block (K : ℝ) (a : ℕ) :
    ∃ b, a ≤ b ∧ K ≤ ∑ p ∈ Ico a b with p.Prime, 1 / (2 * (p : ℝ)) := by
  have h := not_summable_one_div_on_primes
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n)] at h
  have hsum : ∀ n, ∑ i ∈ range n, Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i =
      ∑ p ∈ range n with p.Prime, (1 : ℝ) / p := by
    intro n
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  obtain ⟨n, hn⟩ := (tendsto_atTop.1 h (2 * K + ∑ p ∈ range a with p.Prime, (1 : ℝ) / p)).exists
  refine ⟨max a n, le_max_left _ _, ?_⟩
  have h1 : ∑ p ∈ range n with p.Prime, (1 : ℝ) / p ≤ ∑ p ∈ range (max a n) with p.Prime,
      (1 : ℝ) / p :=
    sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (range_subset_range.2 (le_max_right _ _))) fun _ _ _ => by positivity
  have h2 : ∑ p ∈ range (max a n) with p.Prime, (1 : ℝ) / p =
      ∑ p ∈ range a with p.Prime, (1 : ℝ) / p +
        ∑ p ∈ Ico a (max a n) with p.Prime, (1 : ℝ) / p := by
    rw [range_eq_Ico, range_eq_Ico, ← sum_union]
    · congr 1
      rw [← filter_union, Ico_union_Ico_eq_Ico (Nat.zero_le a) (le_max_left a n)]
    · exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive 0 a (max a n))
  have h3 : ∑ p ∈ Ico a (max a n) with p.Prime, 1 / (2 * (p : ℝ)) =
      (1 / 2) * ∑ p ∈ Ico a (max a n) with p.Prime, (1 : ℝ) / p := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [one_div_mul_one_div]
  rw [hsum] at hn
  rw [h3]
  linarith

/-- A prime divides exactly once. -/
theorem mem_simplePrimes {p m : ℕ} (hp : p.Prime) (h : p ∣ m ∧ ¬ p ^ 2 ∣ m) :
    p ∈ simplePrimes m := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact h.2 (dvd_zero _)
  have h1 := (hp.pow_dvd_iff_le_factorization hm).1 (by rw [pow_one]; exact h.1)
  have h2 : ¬ 2 ≤ m.factorization p := fun h' => h.2 ((hp.pow_dvd_iff_le_factorization hm).2 h')
  refine mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, h.1, hm⟩, by omega⟩

/-- The integers with few primes that divide them exactly once. -/
theorem density_few_simple {θ : ℝ} (hθ : 0 < θ) (j : ℕ) : ∃ C : ℝ, ∀ X : ℕ,
    (#{m ∈ range X | #(simplePrimes m) ≤ j} : ℝ) ≤ θ * X + C := by
  classical
  set K := Real.log ((j + 1) / θ) with hK
  have hexpK : Real.exp (-K) = θ / (j + 1) := by
    rw [hK, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  -- the ends of the blocks
  let e : ℕ → ℕ := fun i => Nat.rec 0 (fun _ a => Classical.choose (exists_block K a)) i
  have he : ∀ i, e i ≤ e (i + 1) ∧
      K ≤ ∑ p ∈ Ico (e i) (e (i + 1)) with p.Prime, 1 / (2 * (p : ℝ)) := fun i =>
    Classical.choose_spec (exists_block K (e i))
  have hmono : Monotone e := monotone_nat_of_le_succ fun i => (he i).1
  let B : ℕ → Finset ℕ := fun i => {p ∈ Ico (e i) (e (i + 1)) | p.Prime}
  have hBp : ∀ i, ∀ p ∈ B i, p.Prime := fun i p hp => (mem_filter.1 hp).2
  have hdisj : ∀ i i', i ≠ i' → Disjoint (B i) (B i') := by
    intro i i' hii'
    rw [disjoint_left]
    intro p hp hp'
    have h1 := mem_Ico.1 (mem_filter.1 hp).1
    have h2 := mem_Ico.1 (mem_filter.1 hp').1
    rcases lt_or_gt_of_ne hii' with h | h
    · have : e (i + 1) ≤ e i' := hmono h
      omega
    · have : e (i' + 1) ≤ e i := hmono h
      omega
  refine ⟨θ / (j + 1) * ∑ i ∈ range (j + 1), ∏ p ∈ B i, (p : ℝ) ^ 2, fun X => ?_⟩
  have hcover : {m ∈ range X | #(simplePrimes m) ≤ j} ⊆
      (range (j + 1)).biUnion fun i => {x ∈ range X | ∀ p ∈ B i, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} := by
    intro m hm
    obtain ⟨hmX, hmj⟩ := mem_filter.1 hm
    rw [mem_biUnion]
    by_contra hcon
    push Not at hcon
    have hsel : ∀ i ∈ range (j + 1), ∃ p ∈ B i, p ∣ m ∧ ¬ p ^ 2 ∣ m := by
      intro i hi
      have := hcon i hi
      rw [mem_filter, not_and] at this
      have h2 := this hmX
      push Not at h2
      exact h2
    choose! g hg using hsel
    have hinj : Set.InjOn g (range (j + 1)) := by
      intro i hi i' hi' hii'
      by_contra hne
      exact disjoint_left.1 (hdisj i i' hne) (hg i hi).1 (hii' ▸ (hg i' hi').1)
    have hmaps : ∀ i ∈ range (j + 1), g i ∈ simplePrimes m := fun i hi =>
      mem_simplePrimes (hBp i _ (hg i hi).1) (hg i hi).2
    have := card_le_card_of_injOn g hmaps hinj
    rw [card_range] at this
    omega
  have h1 := card_le_card hcover
  have h2 := card_biUnion_le (s := range (j + 1))
    (t := fun i => {x ∈ range X | ∀ p ∈ B i, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)})
  have h3 : (#{m ∈ range X | #(simplePrimes m) ≤ j} : ℝ) ≤
      ∑ i ∈ range (j + 1), (#{x ∈ range X | ∀ p ∈ B i, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} : ℝ) := by
    exact_mod_cast h1.trans h2
  refine h3.trans ?_
  have h4 : ∀ i ∈ range (j + 1), (#{x ∈ range X | ∀ p ∈ B i, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} : ℝ) ≤
      (X + ∏ p ∈ B i, (p : ℝ) ^ 2) * (θ / (j + 1)) := by
    intro i _
    refine (card_no_simple_le (B i) (hBp i) X).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (prod_le_exp (B i) (hBp i)).trans ?_
    rw [← hexpK]
    exact Real.exp_le_exp.2 (neg_le_neg (he i).2)
  refine (sum_le_sum h4).trans (le_of_eq ?_)
  rw [← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

end AliquotSmooth

import BThreeLowerLimit.Statement

set_option autoImplicit false

namespace BThreeLowerLimit

open Finset

open Classical in
/-- The elements of `A` between `1` and `N`. -/
noncomputable def sec (A : Set ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (· ∈ A)

/-- The ordered pairs of positive elements of `A` with sum at most `N`. -/
noncomputable def pairs (A : Set ℕ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (sec A N ×ˢ sec A N).filter fun p => p.1 + p.2 ≤ N

theorem mem_sec {A : Set ℕ} {N a : ℕ} : a ∈ sec A N ↔ (1 ≤ a ∧ a ≤ N) ∧ a ∈ A := by
  classical
  simp [sec]

theorem mem_pairs {A : Set ℕ} {N : ℕ} {p : ℕ × ℕ} :
    p ∈ pairs A N ↔ (p.1 ∈ sec A N ∧ p.2 ∈ sec A N) ∧ p.1 + p.2 ≤ N := by
  simp [pairs]

/-- Equal sums of three elements have equal multisets of summands. -/
theorem IsBThree.triple {A : Set ℕ} (hA : IsBThree A) {a b c d e f : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A) (h : a + b + c = d + e + f) :
    ({a, b, c} : Multiset ℕ) = {d, e, f} := by
  apply hA
  · simp [ha, hb, hc]
  · simp [hd, he, hf]
  · simp
  · simp
  · simpa [add_assoc] using h

/-- An integer has at most two representations `a + b - c` with `c` different from `a` and `b`. -/
theorem IsBThree.unique {A : Set ℕ} (hA : IsBThree A) {a b c d e f : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A) (hca : c ≠ a) (hcb : c ≠ b)
    (h : a + b + f = d + e + c) : c = f ∧ ((a = d ∧ b = e) ∨ (a = e ∧ b = d)) := by
  have key := hA.triple ha hb hf hd he hc h
  have h1 : c ∈ ({a, b, f} : Multiset ℕ) := by rw [key]; simp
  have h2 : a ∈ ({d, e, c} : Multiset ℕ) := by rw [← key]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1 h2
  omega

/-- The sections grow with the end point. -/
theorem sec_mono (A : Set ℕ) {M N : ℕ} (h : M ≤ N) : sec A M ⊆ sec A N := fun _ ha =>
  mem_sec.2 ⟨⟨(mem_sec.1 ha).1.1, (mem_sec.1 ha).1.2.trans h⟩, (mem_sec.1 ha).2⟩

/-- The pairs of `P` whose sum lies in the window of length `H` that ends at `x`. -/
def win (P : Finset (ℕ × ℕ)) (H x : ℕ) : Finset (ℕ × ℕ) :=
  P.filter fun p => p.1 + p.2 ≤ x ∧ x < p.1 + p.2 + H

theorem mem_win {P : Finset (ℕ × ℕ)} {H x : ℕ} {p : ℕ × ℕ} :
    p ∈ win P H x ↔ p ∈ P ∧ p.1 + p.2 ≤ x ∧ x < p.1 + p.2 + H := by
  simp [win]

/-- A weighted sum over the windows is a sum over the pairs. -/
theorem sum_win {P : Finset (ℕ × ℕ)} {H : ℕ} {X : Finset ℕ}
    (hX : ∀ p ∈ P, Ico (p.1 + p.2) (p.1 + p.2 + H) ⊆ X) (f : ℕ → ℝ) :
    ∑ x ∈ X, ((win P H x).card : ℝ) * f x =
      ∑ p ∈ P, ∑ x ∈ Ico (p.1 + p.2) (p.1 + p.2 + H), f x := by
  have e : ∀ x ∈ X, ((win P H x).card : ℝ) * f x =
      ∑ p ∈ P, if p.1 + p.2 ≤ x ∧ x < p.1 + p.2 + H then f x else 0 := by
    intro x _
    rw [← sum_filter, sum_const, nsmul_eq_mul, win]
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_Ico]
  exact ⟨fun h => h.2, fun h => ⟨hX p hp (mem_Ico.2 h), h⟩⟩

/-- The quadruples counted by the mixed second moment of the window functions: the last element is
at most `N`, the other three are at most `M`. -/
noncomputable def quads (A : Set ℕ) (N M H : ℕ) (X : Finset ℕ) :
    Finset (Σ _ : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) :=
  X.sigma fun x => win (sec A M ×ˢ sec A M) H x ×ˢ win (sec A M ×ˢ sec A N) H x

theorem mem_quads {A : Set ℕ} {N M H : ℕ} {X : Finset ℕ} {x a b c d : ℕ}
    (h : ⟨x, (a, b), (c, d)⟩ ∈ quads A N M H X) :
    (a ∈ sec A M ∧ b ∈ sec A M ∧ c ∈ sec A M ∧ d ∈ sec A N) ∧
      (a + b ≤ x ∧ x < a + b + H) ∧ c + d ≤ x ∧ x < c + d + H := by
  simp only [quads, mem_sigma, mem_product, mem_win] at h
  tauto

theorem card_quads (A : Set ℕ) (N M H : ℕ) (X : Finset ℕ) :
    (quads A N M H X).card = ∑ x ∈ X, (win (sec A M ×ˢ sec A M) H x).card *
      (win (sec A M ×ˢ sec A N) H x).card := by
  simp [quads, card_sigma]

/-- Quadruples in which `c` is different from `a` and `b`. -/
theorem card_nondegenerate {A : Set ℕ} (hA : IsBThree A) (N M H : ℕ) (X : Finset ℕ) :
    ((quads A N M H X).filter fun z => z.2.2.1 ≠ z.2.1.1 ∧ z.2.2.1 ≠ z.2.1.2).card ≤
      2 * ((sec A N).card * (H * H)) := by
  classical
  have e : (sec A N).card * (H * H) = (sec A N ×ˢ (range H ×ˢ range H)).card := by simp
  rw [e]
  refine card_le_mul_card_image_of_maps_to
    (f := fun z => (z.2.2.2, z.1 - (z.2.1.1 + z.2.1.2), z.1 - (z.2.2.1 + z.2.2.2))) ?_ 2 ?_
  · rintro ⟨x, ⟨a, b⟩, ⟨c, d⟩⟩ hz
    obtain ⟨⟨-, -, -, hd⟩, h1, h2⟩ := mem_quads (mem_filter.1 hz).1
    simp only [mem_product, mem_range]
    exact ⟨hd, by omega, by omega⟩
  · rintro ⟨d₀, i, j⟩ -
    set F := ((quads A N M H X).filter fun z => z.2.2.1 ≠ z.2.1.1 ∧ z.2.2.1 ≠ z.2.1.2).filter
      fun z => (z.2.2.2, z.1 - (z.2.1.1 + z.2.1.2), z.1 - (z.2.2.1 + z.2.2.2)) = (d₀, i, j) with hF
    rcases F.eq_empty_or_nonempty with h0 | ⟨⟨x, ⟨a, b⟩, ⟨c, d⟩⟩, hz⟩
    · simp [h0]
    · have hsub : F ⊆ {⟨x, (a, b), (c, d)⟩, ⟨x, (b, a), (c, d)⟩} := by
        rintro ⟨x', ⟨a', b'⟩, ⟨c', d'⟩⟩ hz'
        simp only [hF, mem_filter, Prod.mk.injEq] at hz hz'
        obtain ⟨⟨hq, hca, hcb⟩, rfl, hi, hj⟩ := hz
        obtain ⟨⟨hq', -, -⟩, hd, hi', hj'⟩ := hz'
        obtain ⟨⟨ha, hb, hc, -⟩, h1, h2⟩ := mem_quads hq
        obtain ⟨⟨ha', hb', hc', -⟩, h1', h2'⟩ := mem_quads hq'
        have hs : a + b + c' = a' + b' + c := by omega
        obtain ⟨hcc, hab⟩ := hA.unique (mem_sec.1 ha).2 (mem_sec.1 hb).2 (mem_sec.1 hc).2
          (mem_sec.1 ha').2 (mem_sec.1 hb').2 (mem_sec.1 hc').2 hca hcb hs
        have hx : x' = x := by omega
        subst hcc hx hd
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      exact (card_le_card hsub).trans card_le_two

/-- Quadruples in which `c` equals the first element of the first pair. -/
theorem card_degenerate_fst (A : Set ℕ) (N M H : ℕ) (X : Finset ℕ) :
    ((quads A N M H X).filter fun z => z.2.2.1 = z.2.1.1).card ≤
      (sec A M).card ^ 2 * (sec A N).card * H := by
  have e : (sec A M).card ^ 2 * (sec A N).card * H =
      (sec A M ×ˢ (sec A M ×ˢ (sec A N ×ˢ range H))).card := by simp; ring
  rw [e]
  refine card_le_card_of_injOn
    (fun z => (z.2.1.1, z.2.1.2, z.2.2.2, z.1 - (z.2.1.1 + z.2.1.2))) ?_ ?_
  · rintro ⟨x, ⟨a, b⟩, ⟨c, d⟩⟩ hz
    obtain ⟨⟨ha, hb, -, hd⟩, h1, -⟩ := mem_quads (mem_filter.1 hz).1
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
    exact ⟨ha, hb, hd, by omega⟩
  · rintro ⟨x, ⟨a, b⟩, ⟨c, d⟩⟩ hz ⟨x', ⟨a', b'⟩, ⟨c', d'⟩⟩ hz' h
    obtain ⟨hq, hc⟩ := mem_filter.1 hz
    obtain ⟨hq', hc'⟩ := mem_filter.1 hz'
    obtain ⟨-, h1, -⟩ := mem_quads hq
    obtain ⟨-, h1', -⟩ := mem_quads hq'
    simp only [Prod.mk.injEq] at h hc hc'
    obtain ⟨rfl, rfl, rfl, hx⟩ := h
    have hx : x = x' := by omega
    subst hx hc hc'
    rfl

/-- Quadruples in which `c` equals the second element of the first pair. -/
theorem card_degenerate_snd (A : Set ℕ) (N M H : ℕ) (X : Finset ℕ) :
    ((quads A N M H X).filter fun z => z.2.2.1 = z.2.1.2).card ≤
      (sec A M).card ^ 2 * (sec A N).card * H := by
  have e : (sec A M).card ^ 2 * (sec A N).card * H =
      (sec A M ×ˢ (sec A M ×ˢ (sec A N ×ˢ range H))).card := by simp; ring
  rw [e]
  refine card_le_card_of_injOn
    (fun z => (z.2.1.1, z.2.1.2, z.2.2.2, z.1 - (z.2.1.1 + z.2.1.2))) ?_ ?_
  · rintro ⟨x, ⟨a, b⟩, ⟨c, d⟩⟩ hz
    obtain ⟨⟨ha, hb, -, hd⟩, h1, -⟩ := mem_quads (mem_filter.1 hz).1
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
    exact ⟨ha, hb, hd, by omega⟩
  · rintro ⟨x, ⟨a, b⟩, ⟨c, d⟩⟩ hz ⟨x', ⟨a', b'⟩, ⟨c', d'⟩⟩ hz' h
    obtain ⟨hq, hc⟩ := mem_filter.1 hz
    obtain ⟨hq', hc'⟩ := mem_filter.1 hz'
    obtain ⟨-, h1, -⟩ := mem_quads hq
    obtain ⟨-, h1', -⟩ := mem_quads hq'
    simp only [Prod.mk.injEq] at h hc hc'
    obtain ⟨rfl, rfl, rfl, hx⟩ := h
    have hx : x = x' := by omega
    subst hx hc hc'
    rfl

/-- The mixed second moment of the window functions. -/
theorem card_quads_le {A : Set ℕ} (hA : IsBThree A) (N M H : ℕ) (X : Finset ℕ) :
    (quads A N M H X).card ≤
      2 * ((sec A N).card * (H * H)) + 2 * ((sec A M).card ^ 2 * (sec A N).card * H) := by
  classical
  have hsub : quads A N M H X ⊆
      ((quads A N M H X).filter fun z => z.2.2.1 ≠ z.2.1.1 ∧ z.2.2.1 ≠ z.2.1.2) ∪
        (((quads A N M H X).filter fun z => z.2.2.1 = z.2.1.1) ∪
          (quads A N M H X).filter fun z => z.2.2.1 = z.2.1.2) := by
    intro z hz
    simp only [mem_union, mem_filter, hz, true_and]
    tauto
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_union_le ((quads A N M H X).filter fun z => z.2.2.1 = z.2.1.1)
    ((quads A N M H X).filter fun z => z.2.2.1 = z.2.1.2)
  have h3 := card_nondegenerate hA N M H X
  have h4 := card_degenerate_fst A N M H X
  have h5 := card_degenerate_snd A N M H X
  omega

/-- At every point the mixed product contains the square of the window function of the near pairs
and twice the square of the window function of the far pairs. -/
theorem win_mul_le (A : Set ℕ) {N M : ℕ} (h : N ≤ M) (H x : ℕ) :
    (win (pairs A N) H x).card ^ 2 + 2 * (win (sec A N ×ˢ (sec A M \ sec A N)) H x).card ^ 2 ≤
      (win (sec A M ×ˢ sec A M) H x).card * (win (sec A M ×ˢ sec A N) H x).card := by
  set W := win (pairs A N) H x with hW
  set V := win (sec A N ×ˢ (sec A M \ sec A N)) H x with hV
  set V' := V.image Prod.swap with hV'
  have hc : V'.card = V.card := card_image_of_injective _ Prod.swap_injective
  have hm := sec_mono A h
  have h1 : ∀ p ∈ W, p.1 ∈ sec A N ∧ p.2 ∈ sec A N ∧ p.1 + p.2 ≤ x ∧ x < p.1 + p.2 + H := by
    intro p hp
    rw [hW, mem_win, mem_pairs] at hp
    tauto
  have h2 : ∀ p ∈ V, p.1 ∈ sec A N ∧ p.2 ∈ sec A M ∧ p.2 ∉ sec A N ∧
      p.1 + p.2 ≤ x ∧ x < p.1 + p.2 + H := by
    intro p hp
    rw [hV, mem_win, mem_product, mem_sdiff] at hp
    tauto
  have h3 : ∀ p ∈ V', p.2 ∈ sec A N ∧ p.1 ∈ sec A M ∧ p.1 ∉ sec A N ∧
      p.1 + p.2 ≤ x ∧ x < p.1 + p.2 + H := by
    intro p hp
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hp
    have := h2 p' hp'
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [add_comm p'.2 p'.1]
    exact this
  have d1 : Disjoint W V' := disjoint_left.2 fun p hp hp' => (h3 p hp').2.2.1 (h1 p hp).1
  have d2 : Disjoint (W ∪ V') V := by
    rw [disjoint_left]
    intro p hp hp'
    rcases mem_union.1 hp with hp | hp
    · exact (h2 p hp').2.2.1 (h1 p hp).2.1
    · exact (h3 p hp).2.2.1 (h2 p hp').1
  have s1 : W ∪ V' ⊆ win (sec A M ×ˢ sec A N) H x := by
    intro p hp
    rw [mem_win, mem_product]
    rcases mem_union.1 hp with hp | hp
    · have := h1 p hp
      exact ⟨⟨hm this.1, this.2.1⟩, this.2.2⟩
    · have := h3 p hp
      exact ⟨⟨this.2.1, this.1⟩, this.2.2.2⟩
  have s2 : W ∪ V' ∪ V ⊆ win (sec A M ×ˢ sec A M) H x := by
    intro p hp
    rw [mem_win, mem_product]
    rcases mem_union.1 hp with hp | hp
    · have := mem_win.1 (s1 hp)
      exact ⟨⟨(mem_product.1 this.1).1, hm (mem_product.1 this.1).2⟩, this.2⟩
    · have := h2 p hp
      exact ⟨⟨hm this.1, this.2.1⟩, this.2.2.2⟩
  have c1 := card_le_card s1
  have c2 := card_le_card s2
  rw [card_union_of_disjoint d1, hc] at c1
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hc] at c2
  calc W.card ^ 2 + 2 * V.card ^ 2 ≤ (W.card + V.card + V.card) * (W.card + V.card) := by
        nlinarith
    _ ≤ _ := Nat.mul_le_mul c2 c1

/-- The upper bound for the two second moments. -/
theorem moments_upper {A : Set ℕ} (hA : IsBThree A) {N M : ℕ} (h : N ≤ M) (H : ℕ)
    (X : Finset ℕ) :
    ∑ x ∈ X, ((win (pairs A N) H x).card ^ 2 +
        2 * (win (sec A N ×ˢ (sec A M \ sec A N)) H x).card ^ 2) ≤
      2 * ((sec A N).card * (H * H)) + 2 * ((sec A M).card ^ 2 * (sec A N).card * H) := by
  refine (sum_le_sum fun x _ => win_mul_le A h H x).trans ?_
  rw [← card_quads]
  exact card_quads_le hA N M H X

/-- A crude bound for the counting function of a `B₃` set. -/
theorem card_pow_le {A : Set ℕ} (hA : IsBThree A) (N : ℕ) :
    (sec A N).card ^ 3 ≤ 27 * (3 * N + 1) := by
  classical
  have e : (sec A N).card ^ 3 = (sec A N ×ˢ (sec A N ×ˢ sec A N)).card := by
    simp only [card_product]
    ring
  have e' : 3 * N + 1 = (range (3 * N + 1)).card := by simp
  rw [e, e']
  refine card_le_mul_card_image_of_maps_to (f := fun p => p.1 + p.2.1 + p.2.2) ?_ 27 ?_
  · rintro ⟨a, b, c⟩ hp
    simp only [mem_product] at hp
    have h1 := (mem_sec.1 hp.1).1.2
    have h2 := (mem_sec.1 hp.2.1).1.2
    have h3 := (mem_sec.1 hp.2.2).1.2
    simp only [mem_range]
    omega
  · intro s _
    set F := (sec A N ×ˢ (sec A N ×ˢ sec A N)).filter fun p => p.1 + p.2.1 + p.2.2 = s with hF
    rcases F.eq_empty_or_nonempty with h0 | ⟨⟨a, b, c⟩, hz⟩
    · simp [h0]
    · set E : Finset ℕ := {a, b, c} with hE
      have hsub : F ⊆ E ×ˢ (E ×ˢ E) := by
        rintro ⟨a', b', c'⟩ hz'
        simp only [hF, mem_filter, mem_product] at hz hz'
        have key := hA.triple (mem_sec.1 hz'.1.1).2 (mem_sec.1 hz'.1.2.1).2
          (mem_sec.1 hz'.1.2.2).2 (mem_sec.1 hz.1.1).2 (mem_sec.1 hz.1.2.1).2
          (mem_sec.1 hz.1.2.2).2 (hz'.2.trans hz.2.symm)
        have mem : ∀ x ∈ ({a', b', c'} : Multiset ℕ), x ∈ E := by
          intro x hx
          rw [key] at hx
          simpa [hE] using hx
        simp only [mem_product]
        exact ⟨mem _ (by simp), mem _ (by simp), mem _ (by simp)⟩
      have h3 : E.card ≤ 3 := card_le_three
      calc F.card ≤ (E ×ˢ (E ×ˢ E)).card := card_le_card hsub
        _ = E.card * (E.card * E.card) := by simp only [card_product]
        _ ≤ 3 * (3 * 3) := by gcongr
        _ = 27 := by norm_num

end BThreeLowerLimit

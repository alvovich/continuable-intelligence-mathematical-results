import ProgressFibers.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Card

/-!
# Number of queries of the reachable predecessor test

Under total residual inclusion in a fiber with `k` nonaccepting states, the reachable
predecessor test asks `k - 1` queries (truncated subtraction, that is `max(0, k - 1)`), while
Lemma 1 restricted to the fiber has `k.choose 2 = k(k-1)/2` candidate pairs. The abstract part
is a count on a finite set carrying a strict total order.
-/

namespace ProgressFibers

open Set

section Abstract

variable {α : Type*}

/-- A strict total order on the members of a finite set. -/
structure StrictTotalOn (N : Finset α) (r : α → α → Prop) : Prop where
  irrefl : ∀ x ∈ N, ¬ r x x
  trans : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, r x y → r y z → r x z
  total : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → r x y ∨ r y x

variable {N : Finset α} {r : α → α → Prop}

theorem StrictTotalOn.exists_least (h : StrictTotalOn N r) (hN : N.Nonempty) :
    ∃ x ∈ N, ∀ y ∈ N, ¬ r y x := by
  let rN : N → N → Prop := fun x y => r x y
  have : IsTrans N rN := ⟨fun x y z hxy hyz => h.trans x x.2 y y.2 z z.2 hxy hyz⟩
  have : Std.Irrefl rN := ⟨fun x => h.irrefl x x.2⟩
  have hwf : WellFounded rN := Finite.wellFounded_of_trans_of_irrefl rN
  obtain ⟨x, -, hx⟩ := hwf.has_min Set.univ ⟨⟨hN.choose, hN.choose_spec⟩, trivial⟩
  exact ⟨x, x.2, fun y hy hyx => hx ⟨y, hy⟩ trivial hyx⟩

/-- Members with a strictly lower member: all but the least one. -/
theorem StrictTotalOn.card_filter_has_lower [DecidableRel r] (h : StrictTotalOn N r) :
    (N.filter fun q => ∃ p ∈ N, r p q).card = N.card - 1 := by
  classical
  rcases N.eq_empty_or_nonempty with rfl | hN
  · simp
  obtain ⟨x, hx, hleast⟩ := h.exists_least hN
  have heq : (N.filter fun q => ∃ p ∈ N, r p q) = N.erase x := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hq, p, hp, hpq⟩
      refine ⟨?_, hq⟩
      rintro rfl
      exact hleast p hp hpq
    · rintro ⟨hqx, hq⟩
      refine ⟨hq, x, hx, ?_⟩
      rcases h.total x hx q hq (Ne.symm hqx) with hxq | hqx'
      · exact hxq
      · exact (hleast q hq hqx').elim
  rw [heq, Finset.card_erase_of_mem hx]

/-- Ordered comparable pairs of distinct members: one for each two-element subset. -/
theorem StrictTotalOn.card_filter_pairs [DecidableRel r] (h : StrictTotalOn N r) :
    ((N ×ˢ N).filter fun pq => r pq.1 pq.2).card = N.card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun pq _ => ({pq.1, pq.2} : Finset α)) ?_ ?_ ?_
  · rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_filter, Finset.mem_product] at hpq
    obtain ⟨⟨hp, hq⟩, hr⟩ := hpq
    have hne : p ≠ q := by rintro rfl; exact h.irrefl p hp hr
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair hne⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hp
    · exact hq
  · rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' heq
    simp only [Finset.mem_filter, Finset.mem_product] at hpq hpq'
    obtain ⟨⟨hp, hq⟩, hr⟩ := hpq
    obtain ⟨⟨hp', hq'⟩, hr'⟩ := hpq'
    have hp'mem : p' ∈ ({p, q} : Finset α) := by
      simp only at heq; rw [heq]; simp
    have hq'mem : q' ∈ ({p, q} : Finset α) := by
      simp only at heq; rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'mem hq'mem
    rcases hp'mem with h1 | h1 <;> rcases hq'mem with h2 | h2
    · rw [h1, h2] at hr'
      exact (h.irrefl p hp hr').elim
    · rw [h1, h2]
    · rw [h1, h2] at hr'
      exact (h.irrefl p hp (h.trans p hp q hq p hp hr hr')).elim
    · rw [h1, h2] at hr'
      exact (h.irrefl q hq hr').elim
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    obtain ⟨hsub, hcard⟩ := ht
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    have hx : x ∈ N := hsub (by simp)
    have hy : y ∈ N := hsub (by simp)
    rcases h.total x hx y hy hxy with hr | hr
    · exact ⟨(x, y), by simp [hx, hy, hr], rfl⟩
    · exact ⟨(y, x), by simp [hx, hy, hr], Finset.pair_comm y x⟩

end Abstract

section Package

variable {A Q M : Type*}

theorem winning_eq_univ_of_accept {D : DFA A Q} {p : Q} (hp : p ∈ D.accept) :
    winning D p = univ :=
  eq_univ_of_forall fun _ => ⟨0, hp⟩

/-- A strictly lower state is nonaccepting. -/
theorem Improves.lower_not_accept {D : DFA A Q} {p q : Q} (h : Improves D p q) :
    p ∉ D.accept := fun hp =>
  h.2 (by rw [winning_eq_univ_of_accept hp]; exact subset_univ _)

open Classical in
/-- The nonaccepting states of the jointly reachable fiber at `s`. -/
noncomputable def fiberNonaccepting [Fintype Q] (D : DFA A Q) (m : Memory A M) (s : M) : Finset Q :=
  Finset.univ.filter fun q => Reachable D m s q ∧ q ∉ D.accept

open Classical in
/-- The queries of the reachable predecessor test at `s`: nonaccepting `q` in the fiber with
nonempty `B_s(q)`. -/
noncomputable def predecessorQueries [Fintype Q] (D : DFA A Q) (m : Memory A M) (s : M) :
    Finset Q :=
  Finset.univ.filter fun q =>
    Reachable D m s q ∧ q ∉ D.accept ∧ ∃ p, Reachable D m s p ∧ Improves D p q

open Classical in
/-- The candidate pairs of Lemma 1 with both endpoints restricted to the fiber at `s`. -/
noncomputable def fiberLassoPairs [Fintype Q] (D : DFA A Q) (m : Memory A M) (s : M) :
    Finset (Q × Q) :=
  Finset.univ.filter fun pq =>
    Reachable D m s pq.1 ∧ Reachable D m s pq.2 ∧ Improves D pq.1 pq.2 ∧ pq.2 ∉ D.accept

/-- Strict residual inclusion is a strict total order on the nonaccepting fiber. -/
theorem strictTotalOn_fiberNonaccepting [Fintype Q] {D : DFA A Q} {m : Memory A M} {s : M}
    (hsep : ResidualSeparated D)
    (htotal : ∀ p q, Reachable D m s p → Reachable D m s q →
      winning D p ⊆ winning D q ∨ winning D q ⊆ winning D p) :
    StrictTotalOn (fiberNonaccepting D m s) (Improves D) := by
  classical
  refine ⟨fun x _ hx => hx.2 subset_rfl, fun x _ y _ z _ hxy hyz => ?_, fun x hx y hy hne => ?_⟩
  · exact ⟨hxy.1.trans hyz.1, fun hzx => hxy.2 (hyz.1.trans hzx)⟩
  · simp only [fiberNonaccepting, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases htotal x y hx.1 hy.1 with hxy | hyx
    · exact Or.inl ⟨hxy, fun hyx => hne (hsep (subset_antisymm hxy hyx))⟩
    · exact Or.inr ⟨hyx, fun hxy => hne (hsep (subset_antisymm hxy hyx))⟩

/-- Under total residual inclusion in the fiber, a fiber with `k` nonaccepting states yields
`k - 1` queries of the reachable predecessor test (truncated subtraction: `max(0, k - 1)`). -/
theorem card_predecessorQueries [Fintype Q] {D : DFA A Q} {m : Memory A M} {s : M}
    (hsep : ResidualSeparated D)
    (htotal : ∀ p q, Reachable D m s p → Reachable D m s q →
      winning D p ⊆ winning D q ∨ winning D q ⊆ winning D p) :
    (predecessorQueries D m s).card = (fiberNonaccepting D m s).card - 1 := by
  classical
  rw [← (strictTotalOn_fiberNonaccepting hsep htotal).card_filter_has_lower]
  congr 1
  ext q
  simp only [predecessorQueries, fiberNonaccepting, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hq, hqa, p, hp, hpq⟩
    exact ⟨⟨hq, hqa⟩, p, ⟨hp, hpq.lower_not_accept⟩, hpq⟩
  · rintro ⟨⟨hq, hqa⟩, p, ⟨hp, _⟩, hpq⟩
    exact ⟨hq, hqa, p, hp, hpq⟩

/-- The same count in the form `max(0, k - 1)` over the integers. -/
theorem card_predecessorQueries_int [Fintype Q] {D : DFA A Q} {m : Memory A M} {s : M}
    (hsep : ResidualSeparated D)
    (htotal : ∀ p q, Reachable D m s p → Reachable D m s q →
      winning D p ⊆ winning D q ∨ winning D q ⊆ winning D p) :
    ((predecessorQueries D m s).card : ℤ) = max 0 (((fiberNonaccepting D m s).card : ℤ) - 1) := by
  rw [card_predecessorQueries hsep htotal]
  omega

/-- Lemma 1 with both endpoints restricted to the fiber has `k.choose 2` candidate pairs. -/
theorem card_fiberLassoPairs [Fintype Q] {D : DFA A Q} {m : Memory A M} {s : M}
    (hsep : ResidualSeparated D)
    (htotal : ∀ p q, Reachable D m s p → Reachable D m s q →
      winning D p ⊆ winning D q ∨ winning D q ⊆ winning D p) :
    (fiberLassoPairs D m s).card = (fiberNonaccepting D m s).card.choose 2 := by
  classical
  rw [← (strictTotalOn_fiberNonaccepting hsep htotal).card_filter_pairs]
  congr 1
  ext ⟨p, q⟩
  simp only [fiberLassoPairs, fiberNonaccepting, Finset.mem_filter, Finset.mem_univ,
    Finset.mem_product, true_and]
  constructor
  · rintro ⟨hp, hq, hpq, hqa⟩
    exact ⟨⟨⟨hp, hpq.lower_not_accept⟩, hq, hqa⟩, hpq⟩
  · rintro ⟨⟨⟨hp, _⟩, hq, hqa⟩, hpq⟩
    exact ⟨hp, hq, hpq, hqa⟩

/-- The pair count in the closed form `k(k-1)/2`. -/
theorem card_fiberLassoPairs_eq [Fintype Q] {D : DFA A Q} {m : Memory A M} {s : M}
    (hsep : ResidualSeparated D)
    (htotal : ∀ p q, Reachable D m s p → Reachable D m s q →
      winning D p ⊆ winning D q ∨ winning D q ⊆ winning D p) :
    (fiberLassoPairs D m s).card =
      (fiberNonaccepting D m s).card * ((fiberNonaccepting D m s).card - 1) / 2 := by
  rw [card_fiberLassoPairs hsep htotal, Nat.choose_two_right]

end Package

end ProgressFibers

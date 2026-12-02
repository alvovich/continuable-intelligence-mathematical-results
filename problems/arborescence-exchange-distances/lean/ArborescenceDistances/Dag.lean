import ArborescenceDistances.Monotone

/-! # Exact monotone routes on directed acyclic graphs -/

namespace ArborescenceDistances

open Finset Relation

variable {V A : Type*} [DecidableEq V] [DecidableEq A]

/-- No nonempty directed walk on the original identifiers returns to its first vertex. -/
def InputAcyclic (tail head : A → V) : Prop :=
  ∀ v, ¬ TransGen (fun x y => ∃ a, tail a = x ∧ head a = y) v v

namespace Digraph
variable {b : ℕ} (D : Digraph V A b)

omit [DecidableEq A] [DecidableEq V] in
theorem headOrder_lt (hinj : Function.Injective D.block)
    (hloop : ∀ a, D.tail a ≠ D.head a) (a : A) :
    D.block (D.tail a) < D.block (D.head a) :=
  lt_of_le_of_ne (D.ordered a) (fun h => hloop a (hinj h))

omit [DecidableEq A] in
theorem tree_of_indegree_strict (horder : ∀ a, D.block (D.tail a) < D.block (D.head a))
    {S : Finset A} {r : V}
    (hind : ∀ v, (D.Incoming S v).card = if v = r then 0 else 1) : D.Tree S r := by
  refine ⟨hind, ?_⟩
  have reaches (n : ℕ) (v : V) (rank : (D.block v).val = n) : D.Reaches S r v := by
    induction n using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hvr : v = r
      · subst v
        exact .refl
      have hcard : (D.Incoming S v).card = 1 := by simpa only [if_neg hvr] using hind v
      obtain ⟨a, ha⟩ := card_pos.mp (hcard.symm ▸ Nat.zero_lt_one)
      have hed := D.mem_incoming.mp ha
      have hlt : (D.block (D.tail a)).val < n := by
        have h := horder a
        change (D.block (D.tail a)).val < (D.block (D.head a)).val at h
        rwa [hed.2, rank] at h
      exact (ih _ hlt (D.tail a) rfl).tail ⟨a, hed.1, rfl, hed.2⟩
  intro v
  exact reaches _ v rfl

omit [DecidableEq A] in
theorem headCard_of_unique_zero (hinj : Function.Injective D.block)
    {k : ℕ} {fixed : Option V} {S : Finset A} {r : V} (hr : D.block r = 0)
    (hS : D.Feasible k fixed S) (v : V) :
    headCard D.head S v = if v = r then 0 else k := by
  obtain ⟨pieces, hpart, htrees⟩ := hS
  have hp : Partition (D.Incoming S v) (fun i => D.Incoming (pieces i) v) := by
    constructor
    · intro a
      simp only [mem_incoming, hpart.covers]
      aesop
    · intro a i j hi hj
      exact hpart.unique (D.mem_incoming.mp hi).1 (D.mem_incoming.mp hj).1
  change (D.Incoming S v).card = _
  rw [hp.card]
  have hcard (i : Fin k) : (D.Incoming (pieces i) v).card = if v = r then 0 else 1 := by
    obtain ⟨r', _, ht⟩ := htrees i
    obtain rfl : r' = r := hinj ((D.root_in_zero ht).trans hr.symm)
    exact ht.indegree v
  simp only [hcard]
  split <;> simp

omit [DecidableEq A] in
theorem feasible_of_headCard_strict [Finite V]
    (horder : ∀ a, D.block (D.tail a) < D.block (D.head a)) {k : ℕ} {fixed : Option V}
    {S : Finset A} {r : V} (hr : D.RootAllowed fixed r)
    (hs : ∀ v, headCard D.head S v = if v = r then 0 else k) :
    D.Feasible k fixed S := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let U := {v : V // v ≠ r}
  let index (v : U) : Fin k ≃ {a // a ∈ D.Incoming S v.1} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe]
      change headCard D.head S v.1 = k
      simpa only [if_neg v.2] using hs v.1)).symm
  let pick (i : Fin k) (v : U) : A := (index v i).1
  let pieces (i : Fin k) := (univ : Finset U).image (pick i)
  have spec (i : Fin k) (v : U) : pick i v ∈ S ∧ D.head (pick i v) = v :=
    D.mem_incoming.mp (index v i).2
  have emptyRoot : D.Incoming S r = ∅ := by
    apply card_eq_zero.mp
    change headCard D.head S r = 0
    simp [hs]
  refine ⟨pieces, ⟨?_, ?_⟩, ?_⟩
  · intro a
    constructor
    · intro ha
      have hv : D.head a ≠ r := by
        intro h
        have hmem : a ∈ D.Incoming S r := D.mem_incoming.mpr ⟨ha, h⟩
        simp [emptyRoot] at hmem
      let v : U := ⟨D.head a, hv⟩
      obtain ⟨i, hi⟩ := (index v).surjective ⟨a, D.mem_incoming.mpr ⟨ha, rfl⟩⟩
      exact ⟨i, mem_image.mpr ⟨v, mem_univ _, congrArg Subtype.val hi⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨u, _, rfl⟩ := mem_image.mp hi
      exact (spec i u).1
  · intro a i j hi hj
    obtain ⟨u, _, hu⟩ := mem_image.mp hi
    obtain ⟨v, _, hv⟩ := mem_image.mp hj
    have huv : u = v := Subtype.ext
      ((spec i u).2.symm.trans ((congrArg D.head (hu.trans hv.symm)).trans (spec j v).2))
    subst v
    exact (index u).injective (Subtype.ext (hu.trans hv.symm))
  · intro i
    refine ⟨r, hr, D.tree_of_indegree_strict horder ?_⟩
    intro v
    by_cases hvr : v = r
    · subst v
      rw [if_pos rfl]
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha', hr'⟩ := D.mem_incoming.mp ha
      obtain ⟨u, _, rfl⟩ := mem_image.mp ha'
      exact u.2 ((spec i u).2.symm.trans hr')
    · rw [if_neg hvr]
      let u : U := ⟨v, hvr⟩
      apply card_eq_one.mpr
      refine ⟨pick i u, ?_⟩
      ext a
      simp only [mem_singleton, mem_incoming]
      constructor
      · rintro ⟨ha, hv⟩
        obtain ⟨z, _, rfl⟩ := mem_image.mp ha
        have hzu : z = u := Subtype.ext ((spec i z).2.symm.trans hv)
        rw [hzu]
      · rintro rfl
        exact ⟨mem_image.mpr ⟨u, mem_univ _, rfl⟩, (spec i u).2⟩

end Digraph

/-- On an acyclic arc-identified digraph the exact shortest route is monotone,
with parallel arc identifiers allowed and with either root convention. -/
theorem input_dag_monotone [Finite V] [Nonempty V] {tail head : A → V}
    {k : ℕ} {fixed : Option V} (hk : 0 < k) (hdag : InputAcyclic tail head)
    (S T : InputState tail head k fixed) :
    Walk (fun u v : InputState tail head k fixed => TowardExchange T.1 u.1 v.1)
        (S.1 \ T.1).card S T ∧
      routeDistance (fun u v : InputState tail head k fixed => Exchange u.1 v.1) S T =
        (↑(S.1 \ T.1).card : ℕ∞) := by
  obtain ⟨b, D, rfl, rfl, fiber⟩ := exists_ordered_scc_digraph tail head
  have hblock : Function.Injective D.block := by
    intro x y he
    obtain ⟨hxy, hyx⟩ := (fiber x y).mp he
    rcases reflTransGen_iff_eq_or_transGen.mp hxy with h | h
    · exact h.symm
    · exact (hdag x (h.trans_left hyx)).elim
  have horder : ∀ a, D.block (D.tail a) < D.block (D.head a) :=
    D.headOrder_lt hblock (fun a h => hdag (D.tail a) (.single ⟨a, rfl, h.symm⟩))
  obtain ⟨r, hr⟩ := D.nonemptyBlock 0
  have hs : D.Feasible k fixed S.1 := D.feasible_iff_input.mpr S.2
  have hfixed : D.RootAllowed fixed r := by
    obtain ⟨pieces, _, htrees⟩ := hs
    obtain ⟨r', hallowed, ht⟩ := htrees ⟨0, hk⟩
    rwa [show r' = r from hblock ((D.root_in_zero ht).trans hr.symm)] at hallowed
  have keep {X : Finset A} {a e : A}
      (hX : InputFeasible D.tail D.head k fixed X) (ha : a ∈ X) (he : e ∉ X)
      (hhead : D.head a = D.head e) : InputFeasible D.tail D.head k fixed (insert e (X.erase a)) :=
    D.feasible_iff_input.mp (D.feasible_of_headCard_strict horder hfixed fun v =>
      (headCard_eq_of_swap D.head ha he hhead v).trans
        (D.headCard_of_unique_zero hblock hr (D.feasible_iff_input.mpr hX) v))
  have same (v : V) : headCard D.head S.1 v = headCard D.head T.1 v :=
    (D.headCard_of_unique_zero hblock hr hs v).trans
      (D.headCard_of_unique_zero hblock hr (D.feasible_iff_input.mpr T.2) v).symm
  have hm := walk_toward_of_headCard D.head keep S T same
  exact ⟨hm, routeDistance_eq_natCast (shortest_of_toward_walk hm rfl)⟩

end ArborescenceDistances

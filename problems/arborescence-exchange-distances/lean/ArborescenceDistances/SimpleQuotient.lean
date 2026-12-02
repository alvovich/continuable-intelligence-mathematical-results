import ArborescenceDistances.QuotientBounds

/-! # The sharper quotient state bound for simple input digraphs -/

namespace ArborescenceDistances

open Finset

namespace Digraph
variable {V A : Type*} {b : ℕ} (D : Digraph V A b)
variable [DecidableEq V] [Fintype V] [DecidableEq A] [Finite A]

abbrev LocalVertex (c : Fin (b + 1)) := {v // D.block v = c}

abbrev InternalPair (c : Fin (b + 1)) :=
  ↥((univ : Finset (D.LocalVertex c)).offDiag)

abbrev DummyClass (c : Fin (b + 1)) := D.LocalVertex c × Bool × Bool

omit [DecidableEq V] [Fintype V] [DecidableEq A] [Finite A] in
private theorem tail_of_local_some (c : Fin (b + 1)) {u v : V}
    (h : D.localTail c u = some v) : u = v := by
  by_cases hc : D.block u = c
  · exact Option.some.inj (by simpa only [localTail, if_pos hc] using h)
  · simp [localTail, hc] at h

omit [Fintype V] [Finite A] in
private theorem selected_internal_card_le_one (simple : SimpleInput D.tail D.head)
    (c : Fin (b + 1)) (S T X : Finset A) (u v : V) (p q : Bool) :
    counts (D.refinedKey c S T) X (some u, v, p, q) ≤ 1 := by
  apply card_le_one_iff.mpr
  rintro a e ha he
  have h1 := (mem_filter.mp ha).2
  have h2 := (mem_filter.mp he).2
  have ht : D.tail a = u := D.tail_of_local_some c (congrArg Prod.fst h1)
  have hu : D.tail e = u := D.tail_of_local_some c (congrArg Prod.fst h2)
  have hv : D.head a = v := congrArg (fun x : Option V × V × Bool × Bool => x.2.1) h1
  have hw : D.head e = v := congrArg (fun x : Option V × V × Bool × Bool => x.2.1) h2
  exact simple.2 (Prod.ext (ht.trans hu.symm) (hv.trans hw.symm))

omit [Fintype V] [Finite A] in
private theorem transfer_internal_presence (simple : SimpleInput D.tail D.head)
    (c : Fin (b + 1)) (S T X Y : Finset A) (u v : V) (p q : Bool)
    (hx : 0 < counts (D.refinedKey c S T) X (some u, v, p, q))
    (hy : ∃ p' q', 0 < counts (D.refinedKey c S T) Y (some u, v, p', q')) :
    0 < counts (D.refinedKey c S T) Y (some u, v, p, q) := by
  obtain ⟨p', q', hy⟩ := hy
  obtain ⟨a, ha⟩ := card_pos.mp hx
  obtain ⟨e, he⟩ := card_pos.mp hy
  have h1 := (mem_filter.mp ha).2
  have h2 := (mem_filter.mp he).2
  have ht : D.tail a = u := D.tail_of_local_some c (congrArg Prod.fst h1)
  have hu : D.tail e = u := D.tail_of_local_some c (congrArg Prod.fst h2)
  have hv : D.head a = v := congrArg (fun x : Option V × V × Bool × Bool => x.2.1) h1
  have hw : D.head e = v := congrArg (fun x : Option V × V × Bool × Bool => x.2.1) h2
  have eq : a = e := simple.2 (Prod.ext (ht.trans hu.symm) (hv.trans hw.symm))
  exact card_pos.mpr ⟨e, mem_filter.mpr ⟨(mem_filter.mp he).1, eq ▸ h1⟩⟩

omit [Fintype V] [Finite A] in
private theorem loop_count_zero (simple : SimpleInput D.tail D.head)
    (c : Fin (b + 1)) (S T X : Finset A) (u : V) (p q : Bool) :
    counts (D.refinedKey c S T) X (some u, u, p, q) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hh := (mem_filter.mp ha).2
  have ht : D.tail a = u := D.tail_of_local_some c (congrArg Prod.fst hh)
  have hh' : D.head a = u := congrArg (fun x : Option V × V × Bool × Bool => x.2.1) hh
  exact simple.1 a (ht.trans hh'.symm)

/-- In a simple input every nonloop ordered local pair consumes at most a single bit,
while dummy-root classes still use bounded counts. -/
theorem local_simple_count_vectors_bound {k : ℕ} {fixed : Option V} {c : Fin (b + 1)}
    (simple : SimpleInput D.tail D.head) (S T : D.LocalState k fixed c) :
    Nat.card (Set.range (D.localCounts S T)) ≤
      2 ^ (Fintype.card (D.LocalVertex c) * (Fintype.card (D.LocalVertex c) - 1)) *
        (k + 1) ^ (4 * Fintype.card (D.LocalVertex c)) := by
  classical
  let raw := D.localCounts S T
  let dummy (p : D.DummyClass c) := D.keyProjection c (none, p)
  let present (f : Option V × V × Bool × Bool → ℕ) (p : D.InternalPair c) : Prop :=
    ∃ i j, 0 < f (some p.1.1.1, p.1.2.1, i, j)
  let encode : Set.range raw → (D.InternalPair c → Bool) × (D.DummyClass c → Fin (k + 1)) :=
    fun f => (fun p => decide (present f.1 p), fun p =>
      ⟨f.1 (dummy p), Nat.lt_succ_of_le (by
        obtain ⟨X, hx⟩ := f.2
        rw [← hx]
        exact D.count_le_local_k S T X _)⟩)
  have injective : Function.Injective encode := by
    intro X Y eq
    apply Subtype.ext
    funext p
    by_cases hp : p ∈ Set.range (D.keyProjection c)
    · obtain ⟨⟨u, v, i, j⟩, rfl⟩ := hp
      cases u with
      | none =>
        exact congrArg Fin.val (congrFun (congrArg Prod.snd eq) (v, i, j))
      | some u =>
        obtain ⟨U, hu⟩ := X.2
        obtain ⟨W, hw⟩ := Y.2
        rw [← hu, ← hw]
        change counts (D.refinedKey c S.1 T.1) U.1 (some u.1, v.1, i, j) =
          counts (D.refinedKey c S.1 T.1) W.1 (some u.1, v.1, i, j)
        by_cases h : u = v
        · subst v
          rw [D.loop_count_zero simple, D.loop_count_zero simple]
        let pair : D.InternalPair c := ⟨(u, v), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, h⟩⟩
        have he := congrFun (congrArg Prod.fst eq) pair
        have iff' : present X.1 pair ↔ present Y.1 pair := by
          simpa only [encode, decide_eq_decide] using he
        rw [← hu, ← hw] at iff'
        have le1 := D.selected_internal_card_le_one simple c S.1 T.1 U.1 u.1 v.1 i j
        have le2 := D.selected_internal_card_le_one simple c S.1 T.1 W.1 u.1 v.1 i j
        have iff_pos :
            0 < counts (D.refinedKey c S.1 T.1) U.1 (some u.1, v.1, i, j) ↔
              0 < counts (D.refinedKey c S.1 T.1) W.1 (some u.1, v.1, i, j) := by
          refine ⟨fun h => D.transfer_internal_presence simple _ _ _ _ _ _ _ _ _ h
            (iff'.mp ⟨i, j, h⟩), fun h => D.transfer_internal_presence simple _ _ _ _ _ _ _ _ _ h
            (iff'.mpr ⟨i, j, h⟩)⟩
        omega
    · obtain ⟨U, hu⟩ := X.2
      obtain ⟨W, hw⟩ := Y.2
      rw [← hu, ← hw]
      change D.localCounts S T U p = D.localCounts S T W p
      rw [D.count_zero_off_class S T U p hp, D.count_zero_off_class S T W p hp]
  have h := Nat.card_le_card_of_injective encode injective
  have hcard : Fintype.card (D.InternalPair c) =
      Fintype.card (D.LocalVertex c) * (Fintype.card (D.LocalVertex c) - 1) := by
    simp only [InternalPair, Fintype.card_coe, offDiag_card, card_univ,
      Nat.mul_sub_left_distrib, mul_one]
  simpa [Nat.card_eq_fintype_card, hcard, Fintype.card_prod, Fintype.card_fun,
    DummyClass, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_sub_left_distrib] using h

end Digraph
end ArborescenceDistances

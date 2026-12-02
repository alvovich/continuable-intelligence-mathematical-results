import ArborescenceDistances.SmallMonotone

/-! # The actual endpoint-refined quotient is bounded by its component order -/

namespace ArborescenceDistances

open Finset

namespace Digraph
variable {V A : Type*} {b : ℕ} (D : Digraph V A b) [DecidableEq V] [DecidableEq A]

/-- The key used by the existing endpoint-refined orbit quotient. -/
def refinedKey (c : Fin (b + 1)) (S T : Finset A) (a : A) : Option V × V × Bool × Bool :=
  (D.localTail c (D.tail a), D.head a, decide (a ∈ S), decide (a ∈ T))

/-- Compact keys mention only actual component vertices and the optional dummy root. -/
abbrev BlockClass (c : Fin (b + 1)) :=
  Option {v // D.block v = c} × {v // D.block v = c} × Bool × Bool

/-- The compact coordinates are the corresponding explicit coordinates of the original quotient. -/
def keyProjection (c : Fin (b + 1)) :
    D.BlockClass c → Option V × V × Bool × Bool :=
  fun p => (p.1.map Subtype.val, p.2.1, p.2.2)

omit [DecidableEq V] in
private theorem supported_key_image (c : Fin (b + 1)) (S T : Finset A) (a : A)
    (h : D.block (D.head a) = c) : D.refinedKey c S T a ∈ Set.range (D.keyProjection c) := by
  refine ⟨(D.clip c (D.tail a), ⟨D.head a, h⟩, decide (a ∈ S), decide (a ∈ T)), ?_⟩
  change (D.clip c (D.tail a) |>.map Subtype.val, _, _) = _
  rw [D.map_clip]
  rfl

omit [DecidableEq A] in
private theorem local_headCard_le {k : ℕ} {fixed : Option V} {c : Fin (b + 1)}
    (S : D.LocalState k fixed c) (v : V) : headCard D.head S.1 v ≤ k := by
  by_cases hv : D.block v = c
  · obtain ⟨pieces, part, trees⟩ := S.2
    have p : Partition (D.Incoming S.1 v) (fun i => D.Incoming (pieces i) v) := by
      constructor
      · intro a
        simp only [mem_incoming, part.covers]
        aesop
      · intro a i j hi hj
        exact part.unique (D.mem_incoming.mp hi).1 (D.mem_incoming.mp hj).1
    change (D.Incoming S.1 v).card ≤ _
    rw [p.card]
    have hi (i : Fin k) : (D.Incoming (pieces i) v).card ≤ 1 := by
      obtain ⟨r, _, h⟩ := trees i
      rw [h.indegree v hv]
      split <;> omega
    calc
      _ ≤ ∑ _i : Fin k, 1 := sum_le_sum fun i _ => hi i
      _ = _ := by simp
  · unfold headCard
    have he : S.1.filter (fun a => D.head a = v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a h
      obtain ⟨ha, he⟩ := mem_filter.mp h
      exact hv (he ▸ D.local_feasible_supported S.2 a ha)
    simp [he]

theorem count_le_local_k [Finite A] {k : ℕ} {fixed : Option V} {c : Fin (b + 1)}
    (S T U : D.LocalState k fixed c) (p : Option V × V × Bool × Bool) :
    D.localCounts S T U p ≤ k := by
  apply le_trans (card_le_card (t := U.1.filter (fun a => D.head a = p.2.1)) ?_)
    (D.local_headCard_le U p.2.1)
  intro a h
  obtain ⟨ha, hkey⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨ha, congrArg (fun p : Option V × V × Bool × Bool => p.2.1) hkey⟩

theorem count_zero_off_class [Finite A] {k : ℕ} {fixed : Option V} {c : Fin (b + 1)}
    (S T U : D.LocalState k fixed c) (p : Option V × V × Bool × Bool)
    (hp : p ∉ Set.range (D.keyProjection c)) : D.localCounts S T U p = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro a h
  obtain ⟨ha, hkey⟩ := mem_filter.mp h
  have hi := D.supported_key_image c S.1 T.1 a (D.local_feasible_supported U.2 a ha)
  change D.refinedKey c S.1 T.1 a = p at hkey
  exact hp (hkey ▸ hi)

/-- The actual count-vector image has the claimed component-size state bound. -/
theorem local_count_vectors_bound [Fintype V] [Finite A] {k : ℕ} {fixed : Option V}
    {c : Fin (b + 1)}
    (S T : D.LocalState k fixed c) :
    Nat.card (Set.range (D.localCounts S T)) ≤
      (k + 1) ^ (4 * Fintype.card {v // D.block v = c} *
        (Fintype.card {v // D.block v = c} + 1)) := by
  let q := D.localCounts S T
  let encode : Set.range q → (D.BlockClass c → Fin (k + 1)) := fun U p =>
    ⟨U.1 (D.keyProjection c p), Nat.lt_succ_of_le (by
      obtain ⟨X, hX⟩ := U.2
      rw [← hX]
      exact D.count_le_local_k S T X _)⟩
  have hinj : Function.Injective encode := by
    intro U W h
    apply Subtype.ext
    funext p
    by_cases hp : p ∈ Set.range (D.keyProjection c)
    · obtain ⟨r, rfl⟩ := hp
      exact congrArg Fin.val (congrFun h r)
    · obtain ⟨X, hx⟩ := U.2
      obtain ⟨Y, hy⟩ := W.2
      rw [← hx, ← hy]
      exact (D.count_zero_off_class S T X p hp).trans (D.count_zero_off_class S T Y p hp).symm
  have h := Nat.card_le_card_of_injective encode hinj
  simpa [Nat.card_eq_fintype_card, BlockClass, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_option, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

end Digraph
end ArborescenceDistances

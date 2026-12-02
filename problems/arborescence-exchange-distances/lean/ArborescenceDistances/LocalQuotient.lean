import ArborescenceDistances.Quotient

/-!
# The quotient of a local arborescence-packing graph

Classes preserve the local tail and actual head. Endpoint membership bits
pin the specified start and target. Parallel arc identifiers are permuted
only within a class.
-/

namespace ArborescenceDistances.Digraph

open Finset

variable {V A : Type*} {b : ℕ} [DecidableEq V] [DecidableEq A] [Finite A]
variable (D : Digraph V A b)

omit [DecidableEq A] [Finite A] in
/-- Permuting arc identifiers within local parallel classes preserves each local tree. -/
theorem localTree_map {c : Fin (b + 1)} {S : Finset A} {r : Option V}
    (T : D.LocalTree S c r) (e : Equiv.Perm A)
    (hh : ∀ a, D.head (e a) = D.head a)
    (ht : ∀ a, D.localTail c (D.tail (e a)) = D.localTail c (D.tail a)) :
    D.LocalTree (S.map e.toEmbedding) c r := by
  refine ⟨T.root, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨d, hd, rfl⟩ := mem_map.mp ha
    rw [Equiv.toEmbedding_apply, hh]
    exact T.supported d hd
  · intro v hv
    have hi : D.Incoming (S.map e.toEmbedding) v = (D.Incoming S v).map e.toEmbedding := by
      ext a
      simp only [mem_incoming, mem_map_equiv]
      have h := hh (e.symm a)
      rw [e.apply_symm_apply] at h
      rw [h]
    rw [hi, card_map]
    exact T.indegree v hv
  · intro v hv
    have step : D.LocalStep S c ≤ D.LocalStep (S.map e.toEmbedding) c := by
      rintro u w ⟨a, ha, hc, hta, hha⟩
      exact ⟨e a, mem_map_of_mem e.toEmbedding ha, by simpa [hh a] using hc,
        (ht a).trans hta, by simpa [hh a] using hha⟩
    exact Relation.ReflTransGen.mono step r (some v) (T.reaches v hv)

omit [DecidableEq A] [Finite A] in
theorem localFeasible_map {k : ℕ} {fixed : Option V} {c : Fin (b + 1)} {S : Finset A}
    (h : D.LocalFeasible k fixed c S) (e : Equiv.Perm A)
    (hh : ∀ a, D.head (e a) = D.head a)
    (ht : ∀ a, D.localTail c (D.tail (e a)) = D.localTail c (D.tail a)) :
    D.LocalFeasible k fixed c (S.map e.toEmbedding) := by
  obtain ⟨pieces, part, trees⟩ := h
  refine ⟨fun i => (pieces i).map e.toEmbedding, ?_, ?_⟩
  · constructor
    · intro a
      simpa only [mem_map_equiv] using part.covers (e.symm a)
    · intro a i j hi hj
      exact part.unique (mem_map_equiv.mp hi) (mem_map_equiv.mp hj)
  · intro i
    obtain ⟨r, allowed, tree⟩ := trees i
    exact ⟨r, allowed, D.localTree_map tree e hh ht⟩

/-- The count vector for the local endpoint-refined parallel classes. -/
def localCounts {k : ℕ} {fixed : Option V} {c : Fin (b + 1)}
    (S T X : D.LocalState k fixed c) : Option V × V × Bool × Bool → ℕ :=
  counts (fun a =>
    (D.localTail c (D.tail a), D.head a, decide (a ∈ S.val), decide (a ∈ T.val))) X.val

/-- Exact shortest lengths in the local graph survive the endpoint-refined quotient. -/
theorem local_quotient_within_iff {k : ℕ} {fixed : Option V} {c : Fin (b + 1)}
    {n : ℕ} (S T : D.LocalState k fixed c) :
    Within (fun u v : D.LocalState k fixed c => Exchange u.val v.val) n S T ↔
      Within (QuotEdge (fun u v : D.LocalState k fixed c => Exchange u.val v.val)
        (D.localCounts S T)) n (D.localCounts S T S) (D.localCounts S T T) := by
  let key (a : A) := (D.localTail c (D.tail a), D.head a, decide (a ∈ S.val), decide (a ∈ T.val))
  apply quotient_within_iff
  · rintro X q ⟨_, U, W, hU, hW, hUW⟩
    change counts key U.val = counts key X.val at hU
    change counts key W.val = q at hW
    obtain ⟨e, he, hX⟩ := (counts_eq_iff_perm key U.val X.val).mp hU
    have hh (a : A) : D.head (e a) = D.head a := congrArg (fun x => x.2.1) (he a)
    have ht (a : A) : D.localTail c (D.tail (e a)) = D.localTail c (D.tail a) :=
      congrArg Prod.fst (he a)
    let Y : D.LocalState k fixed c :=
      ⟨W.val.map e.toEmbedding, D.localFeasible_map W.property e hh ht⟩
    refine ⟨Y, ?_, ?_⟩
    · change Exchange X.val (W.val.map e.toEmbedding)
      rw [← hX, Exchange, ← Finset.map_sdiff, ← Finset.map_sdiff, card_map, card_map]
      exact hUW
    · change counts key (W.val.map e.toEmbedding) = q
      exact ((counts_eq_iff_perm key W.val _).mpr ⟨e, he, rfl⟩).symm.trans hW
  · intro X h
    apply Subtype.ext
    change counts key X.val = counts key T.val at h
    obtain ⟨e, he, hm⟩ := (counts_eq_iff_perm key T.val X.val).mp h.symm
    have hp (a : A) : e a ∈ T.val ↔ a ∈ T.val := by
      simpa [key] using congrArg (fun x : Option V × V × Bool × Bool => x.2.2.2) (he a)
    ext a
    rw [← hm, mem_map_equiv, ← hp (e.symm a), e.apply_symm_apply]

end ArborescenceDistances.Digraph

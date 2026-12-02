import ArborescenceDistances.SmallFree
import ArborescenceDistances.SourceBridge
import ArborescenceDistances.SmallMonotone

/-! # Sharp monotone statements for the original small source block -/

namespace ArborescenceDistances

open Finset

variable {A V : Type*} [DecidableEq A] [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
theorem walk_of_same_size {Valid : Finset A → Prop} {N : Finset A} {m : ℕ}
    (valid : ∀ X ⊆ N, X.card = m → Valid X) (S T : {X : Finset A // Valid X})
    (hs : S.1 ⊆ N) (ht : T.1 ⊆ N) (hsc : S.1.card = m) (htc : T.1.card = m) :
    Walk (fun u v : {X : Finset A // Valid X} => TowardExchange T.1 u.1 v.1)
      (S.1 \ T.1).card S T := by
  let lift (u : {X : Finset A // X ⊆ N ∧ X.card = m}) : {X : Finset A // Valid X} :=
    ⟨u.1, valid u.1 u.2.1 u.2.2⟩
  let s : {X : Finset A // X ⊆ N ∧ X.card = m} := ⟨S.1, hs, hsc⟩
  let t : {X : Finset A // X ⊆ N ∧ X.card = m} := ⟨T.1, ht, htc⟩
  have step (u : {X : Finset A // X ⊆ N ∧ X.card = m}) (hne : u.1 ≠ t.1) :
      ∃ v : {X : Finset A // X ⊆ N ∧ X.card = m}, TowardExchange t.1 u.1 v.1 := by
    have card_eq : u.1.card = t.1.card := u.2.2.trans t.2.2.symm
    have nsub (h : u.1 ⊆ t.1) : False := hne (eq_of_subset_of_card_le h card_eq.ge)
    have nsub' (h : t.1 ⊆ u.1) : False := hne (eq_of_subset_of_card_le h card_eq.le).symm
    obtain ⟨a, ha, han⟩ := not_subset.mp nsub
    obtain ⟨e, he, hen⟩ := not_subset.mp nsub'
    let X := insert e (u.1.erase a)
    have hX : X ⊆ N := insert_subset_iff.mpr ⟨ht he, (erase_subset _ _).trans u.2.1⟩
    have hsize : X.card = m := by
      change (insert e (u.1.erase a)).card = m
      rw [card_insert_of_notMem (fun h => hen (mem_erase.mp h).2), card_erase_of_mem ha]
      have hp := card_pos.mpr (show u.1.Nonempty from ⟨a, ha⟩)
      omega
    exact ⟨⟨X, hX, hsize⟩, a, mem_sdiff.mpr ⟨ha, han⟩, e, mem_sdiff.mpr ⟨he, hen⟩, rfl⟩
  exact (walk_of_toward_step s t step).map lift id

variable (tail head : A → V)

omit [DecidableEq A] in
theorem simple_head_le (X : Finset A) (v : V)
    (loop : ∀ a ∈ X, tail a ≠ head a)
    (simple : Set.InjOn (fun a => (tail a, head a)) (X : Set A)) :
    headCard head X v ≤ Fintype.card V - 1 := by
  change (X.filter (fun a => head a = v)).card ≤ _
  rw [← card_univ (α := V), ← card_erase_of_mem (mem_univ v)]
  apply card_le_card_of_injOn tail
  · intro a ha
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    exact fun h => loop a (mem_filter.mp ha).1 (h.trans (mem_filter.mp ha).2.symm)
  · intro a ha e he h
    apply simple (mem_filter.mp ha).1 (mem_filter.mp he).1
    exact Prod.ext h ((mem_filter.mp ha).2.trans (mem_filter.mp he).2.symm)

omit [DecidableEq A] [DecidableEq V] in
theorem simple_size_le (X : Finset A)
    (loop : ∀ a ∈ X, tail a ≠ head a)
    (simple : Set.InjOn (fun a => (tail a, head a)) (X : Set A)) :
    X.card ≤ Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hX : internalArcs tail head X (univ : Finset V) = X := by ext a; simp
  rw [← hX, ← card_univ (α := V)]
  exact internal_card_le tail head
    (fun a ha => loop a ((mem_internalArcs _ _).mp ha).1)
    (simple.mono (fun _ ha => ((mem_internalArcs _ _).mp ha).1))

theorem small_fixed_unique {S T : Finset A} {r : V} {k : ℕ}
    (small : Fintype.card V ≤ k + 1)
    (loop : ∀ a ∈ S ∪ T, tail a ≠ head a)
    (simple : Set.InjOn (fun a => (tail a, head a)) ((S ∪ T : Finset A) : Set A))
    (hs : InputFeasible tail head k (some r) S) (ht : InputFeasible tail head k (some r) T) :
    S = T := by
  have hsd := (inputFeasible_fixed_constraints tail head hs).1
  have htd := (inputFeasible_fixed_constraints tail head ht).1
  have hsize : S.card = T.card := (inputFeasible_card _ _ hs).trans (inputFeasible_card _ _ ht).symm
  apply (eq_of_subset_of_card_le (s := T) (t := S) ?_ hsize.le).symm
  intro a ha
  by_contra hn
  have hv : head a ≠ r := by
    intro h
    have hr : a ∈ T.filter (fun e => head e = r) := mem_filter.mpr ⟨ha, h⟩
    have hp := card_pos.mpr (show (T.filter (fun e => head e = r)).Nonempty from ⟨a, hr⟩)
    have hz : headCard head T r = 0 := by simpa only [ite_true] using htd r
    exact (Nat.ne_of_gt hp) hz
  let p := fun a' => head a' = head a
  have hlt : (S.filter p).card < ((S ∪ T).filter p).card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset_filter _ subset_union_left, ?_⟩
    intro h
    have hm : a ∈ (S ∪ T).filter p := mem_filter.mpr ⟨mem_union_right S ha, rfl⟩
    rw [← h] at hm
    exact hn (mem_filter.mp hm).1
  have hge : (S.filter p).card = k := by simpa only [headCard, p, if_neg hv] using hsd (head a)
  have hle := simple_head_le tail head (S ∪ T) (head a) loop simple
  change ((S ∪ T).filter p).card ≤ Fintype.card V - 1 at hle
  omega

theorem small_free_unique {S T : Finset A} {k : ℕ}
    (small : Fintype.card V ≤ k)
    (loop : ∀ a ∈ S ∪ T, tail a ≠ head a)
    (simple : Set.InjOn (fun a => (tail a, head a)) ((S ∪ T : Finset A) : Set A))
    (hs : InputFeasible tail head k none S) (ht : InputFeasible tail head k none T) :
    S = T := by
  have hS := inputFeasible_card _ _ hs
  have hT := inputFeasible_card _ _ ht
  have hU := (simple_size_le tail head (S ∪ T) loop simple).trans (Nat.mul_le_mul_right _ small)
  exact (eq_of_subset_of_card_le subset_union_left (by omega : (S ∪ T).card ≤ S.card)).trans
    (eq_of_subset_of_card_le subset_union_right (by omega : (S ∪ T).card ≤ T.card)).symm

namespace Digraph
variable {b : ℕ} (D : Digraph V A b)

/-- All original arcs admitted by the source, with no arcs from outside the block. -/
def SourceArc (a : A) : Prop := D.block (D.head a) = 0

omit [DecidableEq A] [DecidableEq V] [Fintype V] in
theorem source_induced_simple (base : D.SourceVertex)
    (simple : SimpleInput D.tail D.head) :
    let tail := D.toSourceVertex base ∘ D.tail
    let head := D.toSourceVertex base ∘ D.head
    (∀ a, D.SourceArc a → tail a ≠ head a) ∧
      Set.InjOn (fun a => (tail a, head a)) {a | D.SourceArc a} := by
  intro tail head
  have ht (a : A) (ha : D.SourceArc a) : (tail a).1 = D.tail a := by
    simp [tail, toSourceVertex, D.sourceArc_tail_zero ha]
  have hh (a : A) (ha : D.SourceArc a) : (head a).1 = D.head a := by
    have h : D.block (D.head a) = 0 := ha
    simp [head, toSourceVertex, h]
  constructor
  · intro a ha he
    exact simple.1 a ((ht a ha).symm.trans ((congrArg Subtype.val he).trans (hh a ha)))
  · intro a ha e he hp
    apply simple.2
    exact Prod.ext ((ht a ha).symm.trans ((congrArg (fun p => p.1.1) hp).trans (ht e he)))
      ((hh a ha).symm.trans ((congrArg (fun p => p.2.1) hp).trans (hh e he)))

/-- In the original source, small simple feasible endpoints have monotone shortest walks. -/
theorem small_source_monotone {k : ℕ} {fixed : Option V} (base : D.SourceVertex)
    (fixed_in : ∀ v, fixed = some v → D.block v = 0)
    (simple : SimpleInput D.tail D.head)
    (small : Fintype.card D.SourceVertex ≤ k + 1) (S T : D.LocalState k fixed 0) :
    Walk (fun u v : D.LocalState k fixed 0 => TowardExchange T.1 u.1 v.1)
      (S.1 \ T.1).card S T := by
  let tail := D.toSourceVertex base ∘ D.tail
  let head := D.toSourceVertex base ∘ D.head
  have supports' {X : Finset A} (hX : X ⊆ S.1 ∪ T.1) : ∀ a ∈ X, D.SourceArc a := by
    intro a ha
    rcases mem_union.mp (hX ha) with h | h
    · exact D.local_feasible_supported S.2 a h
    · exact D.local_feasible_supported T.2 a h
  obtain ⟨loop, inj⟩ := D.source_induced_simple base simple
  have loop' {X : Finset A} (hX : X ⊆ S.1 ∪ T.1) : ∀ a ∈ X, tail a ≠ head a :=
    fun a ha => loop a (supports' hX a ha)
  have inj' {X : Finset A} (hX : X ⊆ S.1 ∪ T.1) :
      Set.InjOn (fun a => (tail a, head a)) (X : Set A) :=
    inj.mono (fun a ha => supports' hX a ha)
  have sf : InputFeasible tail head k (fixed.map (D.toSourceVertex base)) S.1 :=
    (D.sourceFeasible_iff base (D.local_feasible_supported S.2) fixed_in).mp S.2
  have tf : InputFeasible tail head k (fixed.map (D.toSourceVertex base)) T.1 :=
    (D.sourceFeasible_iff base (D.local_feasible_supported T.2) fixed_in).mp T.2
  have trivial_walk (h : S.1 = T.1) :
      Walk (fun u v : D.LocalState k fixed 0 => TowardExchange T.1 u.1 v.1)
        (S.1 \ T.1).card S T := by
    obtain rfl : S = T := Subtype.ext h
    let edge (u v : D.LocalState k fixed 0) := TowardExchange S.1 u.1 v.1
    simpa using (Walk.refl (edge := edge) S)
  cases fixed with
  | some r =>
    exact trivial_walk
      (small_fixed_unique tail head small (loop' Subset.rfl) (inj' Subset.rfl) sf tf)
  | none =>
    by_cases hs : Fintype.card D.SourceVertex ≤ k
    · exact trivial_walk
        (small_free_unique tail head hs (loop' Subset.rfl) (inj' Subset.rfl) sf tf)
    let : Nonempty D.SourceVertex := ⟨base⟩
    apply walk_of_same_size (N := S.1 ∪ T.1) (m := k * (Fintype.card D.SourceVertex - 1))
      ?_ S T subset_union_left subset_union_right (inputFeasible_card tail head sf)
      (inputFeasible_card tail head tf)
    intro X hX hcard
    apply (D.sourceFeasible_iff base (supports' hX) (by simp)).mpr
    exact small_simple_free_of_size tail head X k small hcard
      (fun v => (simple_head_le tail head X v (loop' hX) (inj' hX)).trans (by omega))
      (loop' hX) (inj' hX)

end Digraph
end ArborescenceDistances

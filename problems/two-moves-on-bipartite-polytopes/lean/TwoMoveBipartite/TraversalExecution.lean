import TwoMoveBipartite.ListedTraversal

/-! # Linear-time marked traversal and exact induced reachability -/

namespace TwoMoveBipartite

open Finset Relation

variable {n : ℕ}

/-- Rows already processed, and the cumulative count of entries scanned. -/
structure VisitState (n : ℕ) where
  queue : QueueState n
  done : Mask n
  probes : ℕ

def VisitState.init (s : Fin n) : VisitState n :=
  ⟨⟨(Mask.empty n).mark s, [s]⟩, Mask.empty n, 0⟩

/-- Pop a marked vertex, scan its original neighbor row, and mark all new scheduled vertices. -/
def VisitState.advance (g : ListedGraph n) (allowed : Mask n) (q : VisitState n) : VisitState n :=
  match q.queue.todo with
  | [] => q
  | u :: pending =>
    ⟨(QueueState.mk q.queue.seen pending).scan allowed g.neighbors[u.1], q.done.mark u,
      q.probes + g.neighbors[u.1].length⟩

/-- At most one row is processed per original vertex. -/
def visit (g : ListedGraph n) (allowed : Mask n) : ℕ → VisitState n → VisitState n :=
  Nat.rec id fun _ rec q => rec (q.advance g allowed)

namespace VisitState

/-- The traversal frontier and processed rows determine its remaining work. -/
structure Valid (g : ListedGraph n) (allowed : Mask n) (s : Fin n) (q : VisitState n) : Prop where
  anchor : s ∈ q.queue.seen.selected
  reached : ∀ v ∈ q.queue.seen.selected, Within g.toSimpleGraph allowed.selected s v
  partition : ∀ v, v ∈ q.queue.seen.selected ↔ v ∈ q.done.selected ∨ v ∈ q.queue.todo
  processed : ∀ u ∈ q.done.selected, ∀ v ∈ allowed.selected, g.toSimpleGraph.Adj u v →
    v ∈ q.queue.seen.selected
  disjoint : ∀ v ∈ q.queue.todo, v ∉ q.done.selected
  pending_nodup : q.queue.todo.Nodup

theorem valid_init (g : ListedGraph n) (allowed : Mask n) (s : Fin n) (hs : s ∈ allowed.selected) :
    Valid g allowed s (init s) where
  anchor := by
    change s ∈ ((Mask.empty n).mark s).selected
    exact (Mask.mem_mark _ _ _).mpr (Or.inl rfl)
  reached := by
    intro v hv
    change v ∈ ((Mask.empty n).mark s).selected at hv
    have hv' : v = s := by
      simpa only [Mask.mem_mark, Mask.empty_selected, notMem_empty, or_false] using hv
    subst v
    exact Within.refl hs
  partition := by
    intro v
    simp only [init, Mask.mem_mark, Mask.empty_selected, notMem_empty, or_false,
      false_or, List.mem_singleton]
  processed := by intro v hv; simp [init] at hv
  disjoint := by intro v _; simp [init]
  pending_nodup := by simp [init]

@[simp] theorem mark_selected (M : Mask n) (v : Fin n) :
    (M.mark v).selected = insert v M.selected := by
  ext u
  simp only [Mask.mem_mark, mem_insert]

theorem valid_advance {g : ListedGraph n} {allowed : Mask n} {s : Fin n} {q : VisitState n}
    (h : Valid g allowed s q) : Valid g allowed s (q.advance g allowed) := by
  cases he : q.queue.todo with
  | nil => simpa only [advance, he] using h
  | cons u rest =>
    let base : QueueState n := ⟨q.queue.seen, rest⟩
    let next := base.scan allowed g.neighbors[u.1]
    have eq : q.advance g allowed = ⟨next, q.done.mark u, q.probes + g.neighbors[u.1].length⟩ :=
      by simp only [advance, he, next, base]
    rw [eq]
    have huq : u ∈ q.queue.todo := by rw [he]; exact List.mem_cons_self ..
    have hus := (h.partition u).mpr (Or.inr huq)
    have seen (v : Fin n) : v ∈ next.seen.selected ↔
        v ∈ q.queue.seen.selected ∨ g.toSimpleGraph.Adj u v ∧ v ∈ allowed.selected :=
      QueueState.mem_seen_scan allowed base _ v
    have todo (v : Fin n) : v ∈ next.todo ↔ v ∈ rest ∨
        g.toSimpleGraph.Adj u v ∧ v ∈ allowed.selected ∧ v ∉ q.queue.seen.selected :=
      QueueState.mem_todo_scan allowed base _ v
    refine ⟨(seen s).mpr (Or.inl h.anchor), ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases (seen v).mp hv with hs | ⟨he, hv⟩
      · exact h.reached _ hs
      · have path := h.reached _ hus
        exact path.trans (Within.edge path.2.1 hv he)
    · intro v
      change v ∈ next.seen.selected ↔ v ∈ (q.done.mark u).selected ∨ v ∈ next.todo
      rw [seen, todo, Mask.mem_mark, h.partition v, he, List.mem_cons]
      tauto
    · intro a ha v hv e
      change a ∈ (q.done.mark u).selected at ha
      rcases (Mask.mem_mark _ _ _).mp ha with rfl | hdone
      · exact (seen v).mpr (Or.inr ⟨e, hv⟩)
      · exact (seen v).mpr (Or.inl (h.processed a hdone v hv e))
    · intro v hv hv'
      change v ∈ (q.done.mark u).selected at hv'
      rcases (todo v).mp hv with hn | hn
      · rcases (Mask.mem_mark _ _ _).mp hv' with rfl | hdone
        · have nd := h.pending_nodup
          rw [he] at nd
          exact (List.nodup_cons.mp nd).1 hn
        · exact h.disjoint v (he.symm ▸ List.mem_cons_of_mem _ hn) hdone
      · rcases (Mask.mem_mark _ _ _).mp hv' with rfl | hdone
        · exact hn.2.2 hus
        · exact hn.2.2 ((h.partition v).mpr (Or.inl hdone))
    · have nd := h.pending_nodup
      rw [he] at nd
      apply QueueState.todo_nodup_scan _ _ _
      · intro v hv
        exact (h.partition v).mpr (Or.inr (he.symm ▸ List.mem_cons_of_mem _ hv))
      · exact (List.nodup_cons.mp nd).2

theorem advance_count {g : ListedGraph n} {allowed : Mask n} {s : Fin n} {q : VisitState n}
    (h : Valid g allowed s q) {u : Fin n} {rest : List (Fin n)} (et : q.queue.todo = u :: rest) :
    (q.advance g allowed).done.selected.card = q.done.selected.card + 1 := by
  have hu : u ∈ q.queue.todo := by rw [et]; exact List.mem_cons_self ..
  simp only [advance, et, mark_selected, card_insert_of_notMem (h.disjoint u hu)]

/-- Each step inspects exactly the entries in its newly processed row. -/
theorem advance_probe_eq {g : ListedGraph n} {allowed : Mask n} {s : Fin n} {q : VisitState n}
    (h : Valid g allowed s q)
    (probes : q.probes = ∑ v ∈ q.done.selected, g.neighbors[v.1].length) :
    (q.advance g allowed).probes = ∑ v ∈ (q.advance g allowed).done.selected,
      g.neighbors[v.1].length := by
  cases he : q.queue.todo with
  | nil => simpa only [advance, he] using probes
  | cons u rest =>
    have hu : u ∈ q.queue.todo := by rw [he]; exact List.mem_cons_self ..
    simp only [advance, he, mark_selected, sum_insert (h.disjoint u hu), probes, Nat.add_comm]

theorem visit_valid {g : ListedGraph n} {allowed : Mask n} {s : Fin n} {q : VisitState n}
    (good : Valid g allowed s q) (fuel : ℕ) : Valid g allowed s (visit g allowed fuel q) := by
  induction fuel generalizing q with
  | zero => exact good
  | succ fuel ih => exact ih (valid_advance good)

theorem visit_exhausted {g : ListedGraph n} {allowed : Mask n} {s : Fin n} {q : VisitState n}
    (good : Valid g allowed s q) (fuel : ℕ)
    (bound : n ≤ q.done.selected.card + fuel) : (visit g allowed fuel q).queue.todo = [] := by
  induction fuel generalizing q with
  | zero =>
    have all : q.done.selected = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by
        simpa only [Nat.add_zero, card_univ, Fintype.card_fin] using bound)
    cases he : q.queue.todo with
    | nil => exact he
    | cons v rest =>
      have hv : v ∈ q.queue.todo := by rw [he]; exact List.mem_cons_self ..
      exact (good.disjoint v hv (all.symm ▸ mem_univ _)).elim
  | succ fuel ih =>
    have next : Valid g allowed s (q.advance g allowed) := valid_advance good
    cases he : q.queue.todo with
    | nil =>
      have trivial : ∀ fuel, (visit g allowed fuel q).queue.todo = [] := by
        intro k
        induction k with
        | zero => exact he
        | succ k ih =>
          change (visit g allowed k (q.advance g allowed)).queue.todo = []
          have e : q.advance g allowed = q := by rw [advance, he]
          rwa [e]
      exact trivial _
    | cons u rest =>
      apply ih next
      rw [advance_count good he]
      omega

theorem visit_probe_eq {g : ListedGraph n} {allowed : Mask n} {s : Fin n} {q : VisitState n}
    (good : Valid g allowed s q) (fuel : ℕ)
    (probes : q.probes = ∑ v ∈ q.done.selected, g.neighbors[v.1].length) :
    (visit g allowed fuel q).probes = ∑ v ∈ (visit g allowed fuel q).done.selected,
      g.neighbors[v.1].length := by
  induction fuel generalizing q with
  | zero => exact probes
  | succ fuel ih => exact ih (valid_advance good) (advance_probe_eq good probes)

end VisitState

/-- An induced component queried by real vertex indices and the input adjacency lists. -/
def listedComponent (g : ListedGraph n) (allowed : Mask n) (s : Fin n) : Mask n :=
  if allowed.has s then (visit g allowed n (VisitState.init s)).queue.seen else Mask.empty n

theorem listedComponent_correct (g : ListedGraph n) (allowed : Mask n) (s : Fin n) :
    (listedComponent g allowed s).selected = component g.toSimpleGraph allowed.selected s := by
  by_cases hs : s ∈ allowed.selected
  · have hs' := (Mask.mem_selected _ _).mp hs
    simp only [listedComponent, hs', ite_true]
    let q := visit g allowed n (VisitState.init s)
    have good : VisitState.Valid g allowed s q :=
      VisitState.visit_valid (VisitState.valid_init g allowed s hs) n
    have done : q.queue.todo = [] :=
      VisitState.visit_exhausted (VisitState.valid_init g allowed s hs) n (by omega)
    ext v
    rw [mem_component]
    constructor
    · exact good.reached v
    · intro hw
      exact hw.stays good.anchor (fun u v _ hv he hu => by
        have h := (good.partition u).mp hu
        simp only [done, List.not_mem_nil, or_false] at h
        exact good.processed u h v hv he)
  · have hs' : allowed.has s = false :=
      Bool.eq_false_iff.mpr fun h => hs ((Mask.mem_selected _ _).mpr h)
    simp only [listedComponent, hs', Bool.false_eq_true, if_false, Mask.empty_selected]
    apply Eq.symm
    exact eq_empty_iff_forall_notMem.mpr fun _ h => hs (mem_component.mp h).1

end TwoMoveBipartite

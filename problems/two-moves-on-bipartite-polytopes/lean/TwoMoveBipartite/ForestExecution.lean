import TwoMoveBipartite.LabelQueue

/-! # Label all induced components with one traversal and one seed scan -/

namespace TwoMoveBipartite

open Finset Relation

variable {n : ℕ}

structure ForestState (n : ℕ) where
  frontier : LabelQueue n
  done : Mask n
  seeds : List (Fin n)

namespace ForestState

def initial (n : ℕ) : ForestState n :=
  ⟨⟨⟨Mask.empty n, []⟩, Labels.empty n⟩, Mask.empty n, List.finRange n⟩

/-- A skipped seed is excluded or has already been assigned a label. -/
def skipSeed (allowed : Mask n) (q : ForestState n) (u : Fin n) : Bool :=
  !allowed.has u || q.frontier.queue.seen.has u

/-- Move the original seed cursor forward only when the current component is exhausted. -/
def seed (allowed : Mask n) (q : ForestState n) : ForestState n :=
  match q.frontier.queue.todo with
  | _ :: _ => q
  | [] =>
    match q.seeds.dropWhile (skipSeed allowed q) with
    | [] => ⟨q.frontier, q.done, []⟩
    | u :: us => ⟨q.frontier.add allowed u u, q.done, us⟩

/-- Process exactly one pending original row, if any. Its owner is already established. -/
def scanRow (g : ListedGraph n) (allowed : Mask n) (q : ForestState n) : ForestState n :=
  match q.frontier.queue.todo with
  | [] => q
  | v :: rest =>
    match q.frontier.label.owner v with
    | none => q
    | some r =>
      let before : LabelQueue n := ⟨⟨q.frontier.queue.seen, rest⟩, q.frontier.label⟩
      ⟨before.scan allowed r g.neighbors[v.1], q.done.mark v, q.seeds⟩

/-- Reachability is stated on original graph vertices for every currently assigned label. -/
structure Valid (g : ListedGraph n) (allowed : Mask n) (q : ForestState n) : Prop where
  coherent : ∀ v, (q.frontier.label.owner v).isSome = true ↔ v ∈ q.frontier.queue.seen.selected
  reached : ∀ v r, q.frontier.label.owner v = some r →
    Within g.toSimpleGraph allowed.selected r v
  partition : ∀ v, v ∈ q.frontier.queue.seen.selected ↔
    v ∈ q.done.selected ∨ v ∈ q.frontier.queue.todo
  disjoint : ∀ v ∈ q.frontier.queue.todo, v ∉ q.done.selected
  pending_nodup : q.frontier.queue.todo.Nodup
  pending_owner : ∀ v ∈ q.frontier.queue.todo, ∀ u ∈ q.frontier.queue.todo,
    q.frontier.label.owner v = q.frontier.label.owner u
  closed : ∀ v ∈ q.done.selected, ∀ u ∈ allowed.selected, g.toSimpleGraph.Adj v u →
    q.frontier.label.owner u = q.frontier.label.owner v
  seeds_cover : ∀ v ∈ allowed.selected, v ∉ q.frontier.queue.seen.selected → v ∈ q.seeds

theorem valid_initial (g : ListedGraph n) (allowed : Mask n) : Valid g allowed (initial n) where
  coherent := by simp [initial]
  reached := by simp [initial]
  partition := by simp [initial]
  disjoint := by simp [initial]
  pending_nodup := by simp [initial]
  pending_owner := by simp [initial]
  closed := by simp [initial]
  seeds_cover := by simp [initial]

private theorem skip_false {allowed : Mask n} {q : ForestState n} {v : Fin n} :
    skipSeed allowed q v = false ↔
      v ∈ allowed.selected ∧ v ∉ q.frontier.queue.seen.selected := by
  rw [Mask.mem_selected, Mask.mem_selected]
  unfold skipSeed
  cases allowed.has v <;> cases q.frontier.queue.seen.has v <;> decide

private theorem mem_dropWhile_of_false {p : Fin n → Bool} {xs : List (Fin n)} {v : Fin n}
    (mem : v ∈ xs) (false_at : p v = false) : v ∈ xs.dropWhile p := by
  induction xs with
  | nil => exact mem
  | cons u us ih =>
    by_cases ptrue : p u = true
    · rw [List.dropWhile_cons_of_pos ptrue]
      apply ih
      rcases List.mem_cons.mp mem with eq | hv
      · exact (Bool.false_ne_true (false_at.symm.trans (eq ▸ ptrue))).elim
      · exact hv
    · rwa [List.dropWhile_cons_of_neg ptrue]

private theorem dropWhile_head_false {p : Fin n → Bool} {xs us : List (Fin n)} {v : Fin n}
    (head : xs.dropWhile p = v :: us) : p v = false := by
  induction xs with
  | nil => contradiction
  | cons u rest ih =>
    by_cases ptrue : p u = true
    · rw [List.dropWhile_cons_of_pos ptrue] at head
      exact ih head
    · rw [List.dropWhile_cons_of_neg ptrue] at head
      have e := (List.cons.inj head).1
      rw [← e]
      exact Bool.eq_false_iff.mpr ptrue

theorem valid_seed {g : ListedGraph n} {allowed : Mask n} {q : ForestState n}
    (h : Valid g allowed q) : Valid g allowed (q.seed allowed) := by
  cases pending : q.frontier.queue.todo with
  | cons u rest => simpa only [seed, pending] using h
  | nil =>
    cases he : q.seeds.dropWhile (skipSeed allowed q) with
    | nil =>
      rw [seed, pending, he]
      refine ⟨h.coherent, h.reached, h.partition, h.disjoint, h.pending_nodup,
        h.pending_owner, h.closed, ?_⟩
      intro v hv hn
      change v ∉ q.frontier.queue.seen.selected at hn
      have ht := mem_dropWhile_of_false (h.seeds_cover v hv hn)
        ((skip_false (q := q)).mpr ⟨hv, hn⟩)
      rw [he] at ht
      exact ht
    | cons v vs =>
      have ⟨hv, hn⟩ := skip_false.mp (dropWhile_head_false he)
      let added := q.frontier.add allowed v v
      have newLabel (u r : Fin n) : added.label.owner u = some r ↔
          q.frontier.label.owner u = some r ∨ u = v ∧ r = v := by
        rw [LabelQueue.owner_add h.coherent]
        simp only [hv, hn, not_false_eq_true, true_and]
      have newSeen (u : Fin n) : u ∈ added.queue.seen.selected ↔
          u ∈ q.frontier.queue.seen.selected ∨ u = v := by
        rw [LabelQueue.project_add, QueueState.mem_seen_add]
        simp only [hv, and_true]
      have newTodo : added.queue.todo = [v] := by
        have h1 := (Mask.mem_selected _ _).mp hv
        have h2 : q.frontier.queue.seen.has v = false := Bool.eq_false_iff.mpr fun e =>
          hn ((Mask.mem_selected _ _).mpr e)
        simp only [added, LabelQueue.project_add, QueueState.add, h1, h2, Bool.not_false,
          Bool.and_self, ite_true, pending]
      rw [seed, pending, he]
      refine ⟨LabelQueue.coherent_add h.coherent, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u r hu
        rcases (newLabel u r).mp hu with e | ⟨rfl, rfl⟩
        · exact h.reached u r e
        · exact Within.refl hv
      · intro u
        rw [newSeen, h.partition, pending, newTodo]
        simp only [List.not_mem_nil, or_false, List.mem_singleton]
      · intro u hu hdone
        rw [newTodo, List.mem_singleton] at hu
        subst u
        exact hn ((h.partition _).mpr (Or.inl hdone))
      · rw [newTodo]
        exact List.nodup_singleton _
      · intro a ha b hb
        rw [newTodo, List.mem_singleton] at ha hb
        rw [ha, hb]
      · intro a ha b hb e
        have seen := (h.partition a).mpr (Or.inl ha)
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((h.coherent a).mpr seen)
        have hb' := (h.closed a ha b hb e).trans hr
        exact ((newLabel b r).mpr (Or.inl hb')).trans ((newLabel a r).mpr (Or.inl hr)).symm
      · intro a ha han
        have hnold : a ∉ q.frontier.queue.seen.selected := fun h => han ((newSeen a).mpr (Or.inl h))
        have heq : a ≠ v := fun e => han ((newSeen a).mpr (Or.inr e))
        have hd := mem_dropWhile_of_false (h.seeds_cover a ha hnold)
          (skip_false.mpr ⟨ha, hnold⟩)
        rw [he, List.mem_cons] at hd
        exact hd.resolve_left heq

theorem valid_scanRow {g : ListedGraph n} {allowed : Mask n} {q : ForestState n}
    (h : Valid g allowed q) : Valid g allowed (q.scanRow g allowed) := by
  cases pending : q.frontier.queue.todo with
  | nil => simpa only [scanRow, pending] using h
  | cons u rest =>
    have hu : u ∈ q.frontier.queue.todo := pending.symm ▸ List.mem_cons_self ..
    have oldSeen : u ∈ q.frontier.queue.seen.selected := (h.partition u).mpr (Or.inr hu)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((h.coherent u).mpr oldSeen)
    let base : LabelQueue n := ⟨⟨q.frontier.queue.seen, rest⟩, q.frontier.label⟩
    let next := base.scan allowed r g.neighbors[u.1]
    have baseGood : ∀ x, (base.label.owner x).isSome = true ↔ x ∈ base.queue.seen.selected :=
      h.coherent
    have seen (v : Fin n) : v ∈ next.queue.seen.selected ↔
        v ∈ q.frontier.queue.seen.selected ∨ g.toSimpleGraph.Adj u v ∧ v ∈ allowed.selected := by
      rw [LabelQueue.project_scan]
      exact QueueState.mem_seen_scan allowed base.queue _ v
    have todo (v : Fin n) : v ∈ next.queue.todo ↔ v ∈ rest ∨
        g.toSimpleGraph.Adj u v ∧ v ∈ allowed.selected ∧ v ∉ q.frontier.queue.seen.selected := by
      rw [LabelQueue.project_scan]
      exact QueueState.mem_todo_scan allowed base.queue _ v
    have ownership (x b : Fin n) : next.label.owner x = some b ↔
        q.frontier.label.owner x = some b ∨ g.toSimpleGraph.Adj u x ∧
          x ∈ allowed.selected ∧ x ∉ q.frontier.queue.seen.selected ∧ b = r :=
      LabelQueue.owner_scan baseGood _ x b
    have pendingLabel {v : Fin n} (hv : v ∈ rest) : q.frontier.label.owner v = some r :=
      (h.pending_owner _ (pending.symm ▸ List.mem_cons_of_mem _ hv) _ hu).trans hr
    have anchor : Within g.toSimpleGraph allowed.selected r u := h.reached u r hr
    have nd := h.pending_nodup
    rw [pending] at nd
    have remaining_next {v : Fin n} (hv : v ∈ next.queue.todo) : next.label.owner v = some r := by
      rcases (todo v).mp hv with hm | hm
      · exact (ownership v r).mpr (Or.inl (pendingLabel hm))
      · exact (ownership v r).mpr (Or.inr ⟨hm.1, hm.2.1, hm.2.2, rfl⟩)
    have old_stays {v b : Fin n} (hv : q.frontier.label.owner v = some b) :
        next.label.owner v = some b := (ownership v b).mpr (Or.inl hv)
    simp only [scanRow, pending, hr]
    change Valid g allowed ⟨next, q.done.mark u, q.seeds⟩
    refine ⟨LabelQueue.coherent_scan baseGood _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v b hv
      rcases (ownership v b).mp hv with he | ⟨edge, allow, _, rfl⟩
      · exact h.reached _ _ he
      · exact anchor.trans (Within.edge anchor.2.1 allow edge)
    · intro v
      change v ∈ next.queue.seen.selected ↔ v ∈ (q.done.mark u).selected ∨ v ∈ next.queue.todo
      rw [seen, todo, Mask.mem_mark, h.partition v, pending, List.mem_cons]
      tauto
    · intro v hv hdone
      change v ∈ (q.done.mark u).selected at hdone
      rcases (todo v).mp hv with hm | hm
      · rcases (Mask.mem_mark _ _ _).mp hdone with rfl | hd
        · exact (List.nodup_cons.mp nd).1 hm
        · exact h.disjoint v (pending.symm ▸ List.mem_cons_of_mem _ hm) hd
      · rcases (Mask.mem_mark _ _ _).mp hdone with rfl | hd
        · exact hm.2.2 oldSeen
        · exact hm.2.2 ((h.partition v).mpr (Or.inl hd))
    · change next.queue.todo.Nodup
      rw [LabelQueue.project_scan]
      apply QueueState.todo_nodup_scan _ _ _
      · intro v hv
        exact (h.partition v).mpr (Or.inr (pending.symm ▸ List.mem_cons_of_mem _ hv))
      · exact (List.nodup_cons.mp nd).2
    · intro v hv w hw
      exact (remaining_next hv).trans (remaining_next hw).symm
    · intro v hv w hw edge
      change v ∈ (q.done.mark u).selected at hv
      rcases (Mask.mem_mark _ _ _).mp hv with equ | hd
      · subst v
        have newRoot := old_stays hr
        have goal : next.label.owner w = some r := by
          by_cases hs : w ∈ q.frontier.queue.seen.selected
          · rcases (h.partition w).mp hs with hd' | other
            · have eq := h.closed w hd' u anchor.2.1 edge.symm
              exact old_stays (eq.symm.trans hr)
            · exact old_stays ((h.pending_owner w other u hu).trans hr)
          · exact (ownership w r).mpr (Or.inr ⟨edge, hw, hs, rfl⟩)
        exact goal.trans newRoot.symm
      · have vs := (h.partition v).mpr (Or.inl hd)
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((h.coherent v).mpr vs)
        have eq := h.closed v hd w hw edge
        exact (old_stays (eq.trans hb)).trans (old_stays hb).symm
    · intro v hv hn
      exact h.seeds_cover v hv (fun he => hn ((seen v).mpr (Or.inl he)))

theorem seed_done (allowed : Mask n) (q : ForestState n) :
    (q.seed allowed).done = q.done := by
  unfold seed
  split <;> try rfl
  split <;> rfl

theorem scanRow_count {g : ListedGraph n} {allowed : Mask n} {q : ForestState n}
    (h : Valid g allowed q) {u : Fin n} {us : List (Fin n)}
    (pending : q.frontier.queue.todo = u :: us) :
    (q.scanRow g allowed).done.selected.card = q.done.selected.card + 1 := by
  have hu : u ∈ q.frontier.queue.todo := pending.symm ▸ List.mem_cons_self ..
  have hn := h.disjoint u hu
  have seen := (h.partition u).mpr (Or.inr hu)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((h.coherent u).mpr seen)
  simp only [scanRow, pending, hr, VisitState.mark_selected, card_insert_of_notMem hn]

def Complete (allowed : Mask n) (q : ForestState n) : Prop :=
  q.frontier.queue.todo = [] ∧ ∀ v ∈ allowed.selected, v ∈ q.frontier.queue.seen.selected

private theorem seed_empty_seeds {allowed : Mask n} {q : ForestState n}
    (h : (q.seed allowed).frontier.queue.todo = []) : (q.seed allowed).seeds = [] := by
  cases old : q.frontier.queue.todo with
  | cons v vs => simp only [seed, old, List.cons_ne_nil] at h
  | nil =>
    cases drop : q.seeds.dropWhile (skipSeed allowed q) with
    | nil => simp only [seed, old, drop]
    | cons v vs =>
      have ⟨hv, notSeen⟩ := skip_false.mp (dropWhile_head_false drop)
      have hv' := (Mask.mem_selected _ _).mp hv
      have hf : q.frontier.queue.seen.has v = false :=
        Bool.eq_false_iff.mpr fun e => notSeen ((Mask.mem_selected _ _).mpr e)
      simp only [seed, old, drop, LabelQueue.project_add, QueueState.add, hv', hf,
        Bool.not_false, Bool.and_self, ite_true, List.cons_ne_nil] at h

theorem seed_complete_of_empty {g : ListedGraph n} {allowed : Mask n} {q : ForestState n}
    (h : Valid g allowed q) (ht : (q.seed allowed).frontier.queue.todo = []) :
    Complete allowed (q.seed allowed) := by
  refine ⟨ht, ?_⟩
  intro v hv
  by_contra hn
  have he := (valid_seed h).seeds_cover v hv hn
  rw [seed_empty_seeds ht] at he
  exact List.not_mem_nil he

def step (g : ListedGraph n) (allowed : Mask n) (q : ForestState n) : ForestState n :=
  (q.seed allowed).scanRow g allowed

theorem step_valid {g : ListedGraph n} {allowed : Mask n} {q : ForestState n}
    (h : Valid g allowed q) : Valid g allowed (q.step g allowed) :=
  valid_scanRow (valid_seed h)

theorem step_complete {g : ListedGraph n} {allowed : Mask n} {q : ForestState n}
    (h : Complete allowed q) : Complete allowed (q.step g allowed) := by
  have drop : q.seeds.dropWhile (skipSeed allowed q) = [] := by
    cases eq : q.seeds.dropWhile (skipSeed allowed q) with
    | nil => rfl
    | cons v vs =>
      have hs := skip_false.mp (dropWhile_head_false eq)
      exact (hs.2 (h.2 v hs.1)).elim
  have e : q.seed allowed = ⟨q.frontier, q.done, []⟩ := by
    rw [seed, h.1, drop]
  rw [step, e, scanRow]
  dsimp only
  rw [h.1]
  exact h

def run (g : ListedGraph n) (allowed : Mask n) : ℕ → ForestState n → ForestState n :=
  Nat.rec id fun _ rec q => rec (q.step g allowed)

theorem run_valid {g : ListedGraph n} {allowed : Mask n} {q : ForestState n}
    (h : Valid g allowed q) (fuel : ℕ) : Valid g allowed (run g allowed fuel q) := by
  induction fuel generalizing q with
  | zero => exact h
  | succ fuel ih => exact ih (step_valid h)

private theorem complete_run {g : ListedGraph n} {allowed : Mask n} {q : ForestState n}
    (h : Complete allowed q) (fuel : ℕ) : Complete allowed (run g allowed fuel q) := by
  induction fuel generalizing q with
  | zero => exact h
  | succ fuel ih => exact ih (step_complete (g := g) h)

theorem run_complete {g : ListedGraph n} {allowed : Mask n} {q : ForestState n}
    (h : Valid g allowed q) (fuel : ℕ) (size : n ≤ q.done.selected.card + fuel) :
    Complete allowed (run g allowed fuel q) := by
  induction fuel generalizing q with
  | zero =>
    have all : q.done.selected = univ := eq_of_subset_of_card_le (subset_univ _) (by
      simpa only [card_univ, Fintype.card_fin, Nat.add_zero] using size)
    refine ⟨?_, fun v _ => (h.partition v).mpr (Or.inl (all.symm ▸ mem_univ _))⟩
    cases et : q.frontier.queue.todo with
    | nil => exact et
    | cons v vs =>
      exact (h.disjoint v (et.symm ▸ List.mem_cons_self ..) (all.symm ▸ mem_univ _)).elim
  | succ fuel ih =>
    let q' := q.seed allowed
    change Complete allowed (run g allowed fuel (q'.scanRow g allowed))
    cases ht : q'.frontier.queue.todo with
    | nil =>
      rw [scanRow, ht]
      exact complete_run (g := g) (seed_complete_of_empty h ht) fuel
    | cons u us =>
      have good : Valid g allowed q' := valid_seed h
      apply ih (valid_scanRow good)
      rw [scanRow_count good ht, seed_done]
      omega

end ForestState

/-- A certified component labeling on the actual finite adjacency lists. -/
def inducedLabels (g : ListedGraph n) (allowed : Mask n) : Labels n :=
  (ForestState.run g allowed n (ForestState.initial n)).frontier.label

theorem inducedLabels_owner_iff (g : ListedGraph n) (allowed : Mask n) (v : Fin n) :
    ((inducedLabels g allowed).owner v).isSome = true ↔ v ∈ allowed.selected := by
  let done := ForestState.run g allowed n (ForestState.initial n)
  have ho := ForestState.valid_initial g allowed
  have sound := ForestState.run_valid ho n
  have full := ForestState.run_complete ho n (by omega)
  change ((done.frontier.label.owner v).isSome = true) ↔ _
  constructor
  · intro hs
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
    exact (sound.reached v r hr).2.1
  · intro hv
    exact (sound.coherent v).mpr (full.2 v hv)

theorem inducedLabels_iff_within (g : ListedGraph n) (allowed : Mask n) {v w : Fin n}
    (hv : v ∈ allowed.selected) (_hw : w ∈ allowed.selected) :
    (inducedLabels g allowed).owner v = (inducedLabels g allowed).owner w ↔
      Within g.toSimpleGraph allowed.selected v w := by
  let done := ForestState.run g allowed n (ForestState.initial n)
  have ho := ForestState.valid_initial g allowed
  have sound := ForestState.run_valid ho n
  have full := ForestState.run_complete ho n (by omega)
  change done.frontier.label.owner v = done.frontier.label.owner w ↔ _
  constructor
  · intro he
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((sound.coherent v).mpr (full.2 v hv))
    exact (sound.reached v r hr).symm.trans (sound.reached w r (he.symm.trans hr))
  · intro path
    exact path.stays (P := fun u => done.frontier.label.owner v = done.frontier.label.owner u)
      rfl fun u x hu hx edge he => by
        have hd := (sound.partition u).mp (full.2 u hu)
        simp only [full.1, List.not_mem_nil, or_false] at hd
        exact he.trans (sound.closed u hd x hx edge).symm

theorem inducedLabels_owner_reaches (g : ListedGraph n) (allowed : Mask n) {v r : Fin n}
    (hr : (inducedLabels g allowed).owner v = some r) :
    Within g.toSimpleGraph allowed.selected r v :=
  (ForestState.run_valid (ForestState.valid_initial g allowed) n).reached v r hr

end TwoMoveBipartite

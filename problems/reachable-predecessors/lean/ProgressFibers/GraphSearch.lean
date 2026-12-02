import ProgressFibers.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

/-!
# Graph realization of the reachable predecessor test

Fibers are reachability in the synchronous product `M × Q`. A query `(s, b_s(q), q)` is a
search in `M × Q × Q` towards `(s, q, q)` with one letter in all coordinates. A successful
search and a prefix reaching `(s, b_s(q))` give an explicit losing lasso `u · w^ω`. One reverse
search from `(s, q, q)` answers all queries `(s, p, q)` at once.

Reachability is computed as a fixed point of a monotone set map on a finite type, reached after
at most `card` iterations. The resulting Boolean test is equivalent to progress consistency.
-/

namespace ProgressFibers

open Set Relation

variable {A Q M : Type*}

section Words

variable {X : Type*}

/-- One labelled edge of the graph of a transition function. -/
def Edge (f : X → A → X) (x y : X) : Prop := ∃ a, f x a = y

/-- Graph reachability is the existence of a word. -/
theorem reflTransGen_edge_iff (f : X → A → X) (x y : X) :
    ReflTransGen (Edge f) x y ↔ ∃ u : List A, u.foldl f x = y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hyz ih =>
      obtain ⟨u, rfl⟩ := ih
      obtain ⟨a, rfl⟩ := hyz
      exact ⟨u ++ [a], by simp⟩
  · rintro ⟨u, rfl⟩
    induction u generalizing x with
    | nil => exact ReflTransGen.refl
    | cons a u ih => exact ReflTransGen.head ⟨a, rfl⟩ (ih (f x a))

end Words

section Product

/-- The synchronous product of the memory structure and the objective automaton. -/
def prodStep (D : DFA A Q) (m : Memory A M) (x : M × Q) (a : A) : M × Q :=
  (m.step x.1 a, D.step x.2 a)

theorem foldl_prodStep (D : DFA A Q) (m : Memory A M) (x : M × Q) (u : List A) :
    u.foldl (prodStep D m) x = (m.eval x.1 u, D.evalFrom x.2 u) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih _

/-- The jointly reachable fiber is ordinary reachability in the product `M × Q`. -/
theorem reachable_iff_product (D : DFA A Q) (m : Memory A M) (s : M) (q : Q) :
    Reachable D m s q ↔ ReflTransGen (Edge (prodStep D m)) (m.start, D.start) (s, q) := by
  rw [reflTransGen_edge_iff]
  simp only [foldl_prodStep, Prod.mk.injEq]
  rfl

/-- The search graph on `M × Q × Q`: one letter moves all coordinates. -/
def tripleStep (D : DFA A Q) (m : Memory A M) (x : M × Q × Q) (a : A) : M × Q × Q :=
  (m.step x.1 a, D.step x.2.1 a, D.step x.2.2 a)

theorem foldl_tripleStep (D : DFA A Q) (m : Memory A M) (x : M × Q × Q) (u : List A) :
    u.foldl (tripleStep D m) x = (m.eval x.1 u, D.evalFrom x.2.1 u, D.evalFrom x.2.2 u) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih _

/-- A search from `(s, p, q)` reaches `(s, q, q)` exactly when a word satisfies condition (2)
with lower state `p`. -/
theorem search_iff (D : DFA A Q) (m : Memory A M) (s : M) (p q : Q) :
    ReflTransGen (Edge (tripleStep D m)) (s, p, q) (s, q, q) ↔
      ∃ w, m.eval s w = s ∧ D.evalFrom p w = q ∧ D.evalFrom q w = q := by
  rw [reflTransGen_edge_iff]
  simp only [foldl_tripleStep, Prod.mk.injEq]

/-- The lasso `u · w^ω` loses when `u` reaches `p`, `w` takes `p` to `q`, fixes `q`, and `q`
is nonaccepting. -/
theorem lasso_not_winning {D : DFA A Q} (hD : Absorbing D) {u w : List A} (hw : w ≠ [])
    {p q : Q} (hu : D.eval u = p) (hpw : D.evalFrom p w = q) (hqw : D.evalFrom q w = q)
    (hq : q ∉ D.accept) :
    prepend u (periodic w hw) ∉ winning D D.start := by
  intro hwin
  have htail := (winning_prepend_iff hD D.start u _).mp hwin
  change periodic w hw ∈ winning D (D.eval u) at htail
  rw [hu] at htail
  obtain ⟨n, hn⟩ := (periodic_winning_iff hD p w hw).mp htail
  cases n with
  | zero =>
    apply hq
    rw [← hpw]
    exact accepts_append hD (u := []) hn w
  | succ n =>
    have hperiod (k : ℕ) : D.evalFrom p (blocks w (k + 1)) = q := by
      induction k with
      | zero => simpa [blocks] using hpw
      | succ k ih => rw [blocks_succ, DFA.evalFrom_of_append, ih, hqw]
    exact hq (hperiod n ▸ hn)

/-- A prefix reaching `(s, p)` in the product and a successful search in `M × Q × Q` from
`(s, p, q)` to `(s, q, q)` give an explicit losing lasso violating progress consistency. -/
theorem search_gives_losing_lasso {D : DFA A Q} {m : Memory A M} (hD : Absorbing D)
    {s : M} {p q : Q} (himp : Improves D p q) (hq : q ∉ D.accept) (u w : List A)
    (hu : u.foldl (prodStep D m) (m.start, D.start) = (s, p))
    (hsearch : w.foldl (tripleStep D m) (s, p, q) = (s, q, q)) :
    ∃ hw : w ≠ [], m.eval (m.eval m.start u) w = m.eval m.start u ∧
      Improves D (D.eval u) (D.eval (u ++ w)) ∧
      prepend u (periodic w hw) ∉ winning D D.start := by
  rw [foldl_prodStep, Prod.mk.injEq] at hu
  rw [foldl_tripleStep, Prod.mk.injEq, Prod.mk.injEq] at hsearch
  obtain ⟨hus, hup⟩ := hu
  obtain ⟨hws, hpw, hqw⟩ := hsearch
  change D.eval u = p at hup
  have hw : w ≠ [] := by
    rintro rfl
    change p = q at hpw
    subst hpw
    exact himp.2 subset_rfl
  have hend : D.eval (u ++ w) = q := by
    rw [DFA.eval, DFA.evalFrom_of_append]
    change D.evalFrom (D.eval u) w = q
    rw [hup, hpw]
  refine ⟨hw, ?_, ?_, lasso_not_winning hD hw hup hpw hqw hq⟩
  · simp only at hus
    rw [hus, hws]
  · rw [hup, hend]
    exact himp

/-- The lasso of `search_gives_losing_lasso` violates progress consistency. -/
theorem search_not_progressConsistent {D : DFA A Q} {m : Memory A M} (hD : Absorbing D)
    {s : M} {p q : Q} (himp : Improves D p q) (hq : q ∉ D.accept) (u w : List A)
    (hu : u.foldl (prodStep D m) (m.start, D.start) = (s, p))
    (hsearch : w.foldl (tripleStep D m) (s, p, q) = (s, q, q)) :
    ¬ ProgressConsistent D m := by
  obtain ⟨hw, hloop, himp', hlose⟩ := search_gives_losing_lasso hD himp hq u w hu hsearch
  exact fun h => hlose (h u w hw hloop himp')

/-- For fixed `(s, q)`, the states that reach `(s, q, q)` in the search graph form one set, and
membership of `(s, p, q)` in it answers the original query for every `p`. -/
theorem reverse_search_batches (D : DFA A Q) (m : Memory A M) (s : M) (q : Q) :
    ∀ p, (s, p, q) ∈ {x | ReflTransGen (Edge (tripleStep D m)) x (s, q, q)} ↔
      ∃ w, m.eval s w = s ∧ D.evalFrom p w = q ∧ D.evalFrom q w = q :=
  fun p => search_iff D m s p q

end Product

section Closure

variable {X : Type*} [DecidableEq X]

/-- One saturation step: add all successors. -/
def saturate (next : X → Finset X) (S : Finset X) : Finset X :=
  S ∪ S.biUnion next

/-- Reachable set from `S`, computed by `card X` saturation steps. -/
def closure [Fintype X] (next : X → Finset X) (S : Finset X) : Finset X :=
  (saturate next)^[Fintype.card X] S

theorem subset_saturate (next : X → Finset X) (S : Finset X) : S ⊆ saturate next S :=
  Finset.subset_union_left

theorem iterate_saturate_mono (next : X → Finset X) (S : Finset X) {i j : ℕ} (hij : i ≤ j) :
    (saturate next)^[i] S ⊆ (saturate next)^[j] S := by
  induction hij with
  | refl => exact subset_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_saturate next _)

theorem iterate_saturate_stable (next : X → Finset X) (S : Finset X) {n : ℕ}
    (hn : (saturate next)^[n] S = (saturate next)^[n + 1] S) (k : ℕ) :
    (saturate next)^[n + k] S = (saturate next)^[n] S := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' (f :=
      saturate next), ← hn]

/-- The saturation sequence becomes stationary within `card X` steps. -/
theorem exists_stationary [Fintype X] (next : X → Finset X) (S : Finset X) :
    ∃ n ≤ Fintype.card X, (saturate next)^[n] S = (saturate next)^[n + 1] S := by
  by_contra! hne
  have hgrow : ∀ n ≤ Fintype.card X + 1, n ≤ ((saturate next)^[n] S).card := by
    intro n hn
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hlt : ((saturate next)^[n] S).card < ((saturate next)^[n + 1] S).card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, hne n (by omega)⟩
        rw [Function.iterate_succ_apply']
        exact subset_saturate next _
      have := ih (by omega)
      omega
  have h1 := hgrow (Fintype.card X + 1) le_rfl
  have h2 := Finset.card_le_univ ((saturate next)^[Fintype.card X + 1] S)
  omega

theorem iterate_subset_closure [Fintype X] (next : X → Finset X) (S : Finset X) (k : ℕ) :
    (saturate next)^[k] S ⊆ closure next S := by
  obtain ⟨n, hn, hstat⟩ := exists_stationary next S
  have hclosure : closure next S = (saturate next)^[n] S := by
    unfold closure
    rw [← Nat.add_sub_of_le hn, iterate_saturate_stable next S hstat]
  rw [hclosure]
  rcases le_or_gt k n with hk | hk
  · exact iterate_saturate_mono next S hk
  · rw [← Nat.add_sub_of_le hk.le, iterate_saturate_stable next S hstat]

/-- Membership in the computed closure is reachability along `next`. -/
theorem mem_closure_iff [Fintype X] (next : X → Finset X) (S : Finset X) (y : X) :
    y ∈ closure next S ↔ ∃ x ∈ S, ReflTransGen (fun a b => b ∈ next a) x y := by
  constructor
  · intro hy
    unfold closure at hy
    generalize Fintype.card X = n at hy
    induction n generalizing y with
    | zero => exact ⟨y, hy, ReflTransGen.refl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact ih y hy
      · obtain ⟨z, hz, hyz⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨x, hx, hxz⟩ := ih z hz
        exact ⟨x, hx, hxz.tail hyz⟩
  · rintro ⟨x, hx, hxy⟩
    suffices ∃ k, y ∈ (saturate next)^[k] S by
      obtain ⟨k, hk⟩ := this
      exact iterate_subset_closure next S k hk
    induction hxy with
    | refl => exact ⟨0, hx⟩
    | tail _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hk, hbc⟩)

end Closure

/-- Strict inclusion read off a Boolean decision procedure for residual inclusion. -/
theorem improves_iff_le {D : DFA A Q} {le : Q → Q → Bool}
    (hle : ∀ p q, le p q = true ↔ winning D p ⊆ winning D q) (p q : Q) :
    (le p q = true ∧ le q p = false) ↔ Improves D p q := by
  rw [Improves, ← hle, ← hle, Bool.not_eq_true]

section Procedure

variable [Fintype A] [Fintype Q] [Fintype M] [DecidableEq Q] [DecidableEq M]

/-- Successors in the graph of a transition function. -/
def successors {X : Type*} [DecidableEq X] (f : X → A → X) (x : X) : Finset X :=
  Finset.univ.image (f x)

/-- Predecessors in the graph of a transition function. -/
def predecessors {X : Type*} [Fintype X] (f : X → A → X) [DecidableEq X] (y : X) : Finset X :=
  Finset.univ.filter fun x => ∃ a, f x a = y

/-- The jointly reachable pairs `(s, q)`, computed by forward saturation in `M × Q`. -/
def fiberSet (D : DFA A Q) (m : Memory A M) : Finset (M × Q) :=
  closure (successors (prodStep D m)) {(m.start, D.start)}

theorem mem_fiberSet_iff (D : DFA A Q) (m : Memory A M) (s : M) (q : Q) :
    (s, q) ∈ fiberSet D m ↔ Reachable D m s q := by
  rw [fiberSet, mem_closure_iff, reachable_iff_product]
  simp only [Finset.mem_singleton, exists_eq_left]
  have : (fun a b => b ∈ successors (prodStep D m) a) = Edge (prodStep D m) := by
    funext a b
    simp [successors, Edge]
  rw [this]

/-- All triples that reach `(s, q, q)`, computed by one reverse saturation in `M × Q × Q`. -/
def searchSet (D : DFA A Q) (m : Memory A M) (s : M) (q : Q) : Finset (M × Q × Q) :=
  closure (predecessors (tripleStep D m)) {(s, q, q)}

theorem mem_searchSet_iff (D : DFA A Q) (m : Memory A M) (s : M) (p q : Q) :
    (s, p, q) ∈ searchSet D m s q ↔
      ∃ w, m.eval s w = s ∧ D.evalFrom p w = q ∧ D.evalFrom q w = q := by
  rw [searchSet, mem_closure_iff, ← search_iff]
  simp only [Finset.mem_singleton, exists_eq_left]
  have : (fun a b => b ∈ predecessors (tripleStep D m) a) =
      Function.swap (Edge (tripleStep D m)) := by
    funext a b
    simp [predecessors, Edge, Function.swap]
  rw [this, reflTransGen_swap]

/-- The reachable predecessor test of Theorem 2, given a decision procedure `le` for residual
inclusion: for every jointly reachable nonaccepting `(s, q)` and every reachable predecessor
`p` of `q` in the fiber, the triple `(s, p, q)` is outside the reverse search set of
`(s, q, q)`. -/
def predecessorTest (D : DFA A Q) (m : Memory A M) [DecidablePred (· ∈ D.accept)]
    (le : Q → Q → Bool) : Bool :=
  decide (∀ x ∈ fiberSet D m, x.2 ∉ D.accept →
    ∀ y ∈ fiberSet D m, y.1 = x.1 → (le y.2 x.2 = true ∧ le x.2 y.2 = false) →
      (∀ z ∈ fiberSet D m, z.1 = x.1 → (le z.2 x.2 = true ∧ le x.2 z.2 = false) →
        le z.2 y.2 = true) →
      (x.1, y.2, x.2) ∉ searchSet D m x.1 x.2)

/-- The computed test returns `true` exactly when progress consistency holds. -/
theorem predecessorTest_iff {D : DFA A Q} {m : Memory A M} [DecidablePred (· ∈ D.accept)]
    (hD : Absorbing D) (hsep : ResidualSeparated D) {le : Q → Q → Bool}
    (hle : ∀ p q, le p q = true ↔ winning D p ⊆ winning D q)
    (hmax : ∀ s r q, Reachable D m s r → Improves D r q →
      ∃ p, ReachablePredecessor D m s p q) :
    predecessorTest D m le = true ↔ ProgressConsistent D m := by
  rw [progressConsistent_iff_reachable_predecessor_test hD hsep hmax, predecessorTest,
    decide_eq_true_iff]
  constructor
  · intro h s p q hpred hq hqa hw
    have hx : (s, q) ∈ fiberSet D m := (mem_fiberSet_iff D m s q).mpr hq
    have hy : (s, p) ∈ fiberSet D m := (mem_fiberSet_iff D m s p).mpr hpred.1
    refine h (s, q) hx hqa (s, p) hy rfl ((improves_iff_le hle p q).mpr hpred.2.1) ?_
      ((mem_searchSet_iff D m s p q).mpr hw)
    rintro ⟨s', z⟩ hz (hs : s' = s) hzq
    subst s'
    exact (hle z p).mpr (hpred.2.2 z ((mem_fiberSet_iff D m s z).mp hz)
      ((improves_iff_le hle z q).mp hzq))
  · rintro h ⟨s, q⟩ hx hqa ⟨s', p⟩ hy (hs : s' = s) hpq hgreat hsearch
    subst s'
    simp only at hpq hgreat hsearch hqa
    have hq := (mem_fiberSet_iff D m s q).mp hx
    have hp := (mem_fiberSet_iff D m s p).mp hy
    refine h s p q ⟨hp, (improves_iff_le hle p q).mp hpq, ?_⟩ hq hqa
      ((mem_searchSet_iff D m s p q).mp hsearch)
    intro z hz hzq
    exact (hle z p).mp (hgreat (s, z) ((mem_fiberSet_iff D m s z).mpr hz) rfl
      ((improves_iff_le hle z q).mpr hzq))

/-- The batched test of Lemma 1: one reverse search from each reachable nonaccepting
`(s, q, q)` answers all queries `(s, p, q)` with `p` reachable at `s` and `p ≺ q`. -/
def batchedLassoTest (D : DFA A Q) (m : Memory A M) [DecidablePred (· ∈ D.accept)]
    (le : Q → Q → Bool) : Bool :=
  decide (∀ x ∈ fiberSet D m, x.2 ∉ D.accept →
    ∀ y ∈ fiberSet D m, y.1 = x.1 → (le y.2 x.2 = true ∧ le x.2 y.2 = false) →
      (x.1, y.2, x.2) ∉ searchSet D m x.1 x.2)

/-- The batched test returns `true` exactly when progress consistency holds; no greatest lower
element is needed. -/
theorem batchedLassoTest_iff {D : DFA A Q} {m : Memory A M} [DecidablePred (· ∈ D.accept)]
    (hD : Absorbing D) (hsep : ResidualSeparated D) {le : Q → Q → Bool}
    (hle : ∀ p q, le p q = true ↔ winning D p ⊆ winning D q) :
    batchedLassoTest D m le = true ↔ ProgressConsistent D m := by
  rw [progressConsistent_iff_no_badPair hD hsep, batchedLassoTest, decide_eq_true_iff]
  constructor
  · rintro h s p q ⟨hp, hpq, hqa, hw⟩
    have hq : Reachable D m s q := by
      obtain ⟨u, hu, hpu⟩ := hp
      obtain ⟨w, hws, hpw, _⟩ := hw
      refine ⟨u ++ w, ?_, ?_⟩
      · rw [Memory.eval_append, hu, hws]
      · rw [DFA.eval, DFA.evalFrom_of_append]
        change D.evalFrom (D.eval u) w = q
        rw [hpu, hpw]
    exact h (s, q) ((mem_fiberSet_iff D m s q).mpr hq) hqa (s, p)
      ((mem_fiberSet_iff D m s p).mpr hp) rfl ((improves_iff_le hle p q).mpr hpq)
      ((mem_searchSet_iff D m s p q).mpr hw)
  · rintro h ⟨s, q⟩ _ hqa ⟨s', p⟩ hy (hs : s' = s) hpq hsearch
    subst s'
    simp only at hpq hsearch hqa
    exact h s p q ⟨(mem_fiberSet_iff D m s p).mp hy, (improves_iff_le hle p q).mp hpq, hqa,
      (mem_searchSet_iff D m s p q).mp hsearch⟩

end Procedure

end ProgressFibers

import BCMPK5.K2.Basic

/-!
# Paths of configurations and plays built from an infinite sequence of segments

A configuration is a position together with a memory state of a strategy with memory `S` of Eve.
`SPath S c p c'` says that the finite sequence of edges `p` leads from `c` to `c'`, every edge
starting at the current position, Eve's edges being the ones chosen by `S`, and the memory being
updated by `S` along every edge.

`exists_loop_play`: if from every configuration satisfying an invariant there is a nonempty
segment to a configuration satisfying the invariant again, then after any prefix there is a play
consistent with `S` that is the prefix followed by infinitely many segments. Every edge after
some time satisfies what all segments satisfy, and what every segment contains occurs infinitely
often. (Adam's choices are the segments; the play is built step by step by a machine that holds
the rest of the current segment.)
-/

set_option autoImplicit false

namespace BCMPK2

open BCMP

variable {D Q Λ M : Type} {A : Arena D Q Λ} (S : MemStrategy A .eve M)

/-- The edge `e` may be taken in the configuration `c`: it starts at the position of `c`, and if
that position is Eve's, it is the edge chosen by `S` with the memory of `c`. -/
def Step (c : Pos D Q × M) (e : A.Edge) : Prop :=
  e.src = c.1 ∧ ∀ ho : A.owner c.1 = .eve, e = S.choose c.2 c.1 ho

/-- The configuration after the edge `e`. -/
def nextCfg (c : Pos D Q × M) (e : A.Edge) : Pos D Q × M := (e.target, S.update c.2 e)

/-- A finite path of configurations consistent with `S`. -/
inductive SPath : Pos D Q × M → List A.Edge → Pos D Q × M → Prop
  | nil (c : Pos D Q × M) : SPath c [] c
  | cons {c : Pos D Q × M} {e : A.Edge} {p : List A.Edge} {c' : Pos D Q × M} :
      Step S c e → SPath (nextCfg S c e) p c' → SPath c (e :: p) c'

variable {S}

theorem SPath.append {c c' c'' : Pos D Q × M} {p q : List A.Edge} (h : SPath S c p c')
    (h' : SPath S c' q c'') : SPath S c (p ++ q) c'' := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact SPath.cons hs (ih h')

theorem SPath.single {c : Pos D Q × M} {e : A.Edge} (h : Step S c e) :
    SPath S c [e] (nextCfg S c e) :=
  SPath.cons h (SPath.nil _)

theorem SPath.cons_inv {c c' : Pos D Q × M} {e : A.Edge} {p : List A.Edge}
    (h : SPath S c (e :: p) c') : Step S c e ∧ SPath S (nextCfg S c e) p c' := by
  cases h with
  | cons hs hp => exact ⟨hs, hp⟩

theorem SPath.nil_inv {c c' : Pos D Q × M} (h : SPath S c [] c') : c' = c := by
  cases h
  rfl

/-- Along a path the node grows by the directions of the edges. -/
theorem SPath.node {c c' : Pos D Q × M} {p : List A.Edge} (h : SPath S c p c') :
    c'.1.1 = c.1.1 ++ p.map (·.dir) := by
  induction h with
  | nil => simp
  | cons hs _ ih =>
    rw [ih]
    simp [nextCfg, Arena.Edge.target, hs.1]

/-- The configuration after a finite sequence of edges read from the initial position. -/
def cfgOf (h : List A.Edge) : Pos D Q × M := (A.endPos h, S.memory h)

theorem cfgOf_append (h : List A.Edge) (e : A.Edge) :
    cfgOf (S := S) (h ++ [e]) = nextCfg S (cfgOf (S := S) h) e := by
  simp [cfgOf, nextCfg, Arena.endPos, MemStrategy.memory]

/-! ## The machine -/

/-- A state of the machine: the edge emitted now, the rest of the current segment, the
configuration at the end of the segment, and whether the segment is one of the loop. -/
structure LoopSt (A : Arena D Q Λ) (M : Type) (Inv : Pos D Q × M → Prop) where
  /-- The edge emitted now. -/
  head : A.Edge
  /-- The rest of the current segment. -/
  rest : List A.Edge
  /-- The configuration at the end of the current segment. -/
  nxt : {c : Pos D Q × M // Inv c}
  /-- The current segment is a segment of the loop (not the prefix). -/
  fresh : Bool

variable {Inv : Pos D Q × M → Prop}

/-- One step of the machine: emit the next edge of the segment, or start a new segment. -/
def loopStep (sg : {c : Pos D Q × M // Inv c} → LoopSt A M Inv) : LoopSt A M Inv → LoopSt A M Inv
  | ⟨_, y :: r, n, f⟩ => ⟨y, r, n, f⟩
  | ⟨_, [], n, _⟩ => sg n

theorem loopStep_nil (sg : {c : Pos D Q × M // Inv c} → LoopSt A M Inv) (x : LoopSt A M Inv)
    (h : x.rest = []) : loopStep sg x = sg x.nxt := by
  obtain ⟨_, r, _, _⟩ := x
  simp only at h
  subst h
  rfl

theorem loopStep_cons (sg : {c : Pos D Q × M // Inv c} → LoopSt A M Inv) (x : LoopSt A M Inv)
    {y : A.Edge} {r : List A.Edge} (h : x.rest = y :: r) :
    loopStep sg x = ⟨y, r, x.nxt, x.fresh⟩ := by
  obtain ⟨_, r, _, _⟩ := x
  simp only at h
  subst h
  rfl

theorem exists_loop_play (Good Mark1 Mark2 : A.Edge → Prop) (pre : List A.Edge)
    (c0 : Pos D Q × M) (hpre : SPath S (A.init, S.init) pre c0) (h0 : Inv c0)
    (seg : ∀ c, Inv c → ∃ (e : A.Edge) (p : List A.Edge) (c' : Pos D Q × M),
      SPath S c (e :: p) c' ∧ Inv c' ∧ (∀ x ∈ e :: p, Good x) ∧ (∃ x ∈ e :: p, Mark1 x) ∧
        (∃ x ∈ e :: p, Mark2 x)) :
    ∃ π : ℕ → A.Edge, A.IsPlay π ∧ S.toStrategy.Consistent π ∧ (∃ N, ∀ n, N ≤ n → Good (π n)) ∧
      (∀ N, ∃ n, N ≤ n ∧ Mark1 (π n)) ∧ (∀ N, ∃ n, N ≤ n ∧ Mark2 (π n)) := by
  classical
  choose e p c' hP hI hG hM1 hM2 using seg
  let sg : {c : Pos D Q × M // Inv c} → LoopSt A M Inv := fun c =>
    ⟨e c.1 c.2, p c.1 c.2, ⟨c' c.1 c.2, hI c.1 c.2⟩, true⟩
  let st0 : LoopSt A M Inv := match pre with
    | [] => sg ⟨c0, h0⟩
    | x :: r => ⟨x, r, ⟨c0, h0⟩, false⟩
  let st : ℕ → LoopSt A M Inv := fun n => (loopStep sg)^[n] st0
  have st_succ : ∀ n, st (n + 1) = loopStep sg (st n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  let π : ℕ → A.Edge := fun n => (st n).head
  -- the invariant of the machine
  have hJ : ∀ n, SPath S (cfgOf (S := S) (A.hist π n)) ((st n).head :: (st n).rest) (st n).nxt.1 ∧
      ((st n).fresh = true → ∀ y ∈ (st n).head :: (st n).rest, Good y) := by
    intro n
    induction n with
    | zero =>
      have hc : cfgOf (S := S) (A.hist π 0) = (A.init, S.init) := rfl
      rw [hc]
      change SPath S _ (st0.head :: st0.rest) st0.nxt.1 ∧ (st0.fresh = true → _)
      cases pre with
      | nil =>
        cases hpre
        exact ⟨hP _ _, fun _ => hG _ _⟩
      | cons x r => exact ⟨hpre, fun h => absurd h (by simp)⟩
    | succ n ih =>
      obtain ⟨hpath, hgood⟩ := ih
      rw [hist_succ, cfgOf_append]
      obtain ⟨hs, hrest⟩ := hpath.cons_inv
      rw [st_succ]
      rcases hr : (st n).rest with _ | ⟨y, r⟩
      · rw [loopStep_nil sg _ hr]
        rw [hr] at hrest
        have hc := hrest.nil_inv
        refine ⟨?_, fun _ => hG _ _⟩
        change SPath S (nextCfg S _ (st n).head) _ _
        rw [← hc]
        exact hP _ _
      · rw [loopStep_cons sg _ hr]
        rw [hr] at hrest hgood
        exact ⟨hrest, fun hf y' hy' => hgood hf y' (List.mem_cons_of_mem _ hy')⟩
  have hstep : ∀ n, Step S (cfgOf (S := S) (A.hist π n)) (π n) := fun n =>
    (hJ n).1.cons_inv.1
  -- the play and its consistency
  have hplay : A.IsPlay π := by
    refine ⟨(hstep 0).1, fun n => ?_⟩
    rw [(hstep (n + 1)).1]
    exact endPos_hist_succ A π n
  have hcons : S.toStrategy.Consistent π := fun n ho => (hstep n).2 ho
  -- a new segment starts after every time
  have hrefill : ∀ L n, (st n).rest.length = L → ∃ k, n < k ∧ ∃ c, st k = sg c := by
    intro L
    induction L with
    | zero =>
      intro n hn
      refine ⟨n + 1, Nat.lt_succ_self n, (st n).nxt, ?_⟩
      rw [st_succ, loopStep_nil sg _ (List.length_eq_zero_iff.mp hn)]
    | succ L ih =>
      intro n hn
      have hlen : (st (n + 1)).rest.length = L := by
        rcases hr : (st n).rest with _ | ⟨y, r⟩
        · rw [hr] at hn
          simp at hn
        · rw [st_succ, loopStep_cons sg _ hr]
          rw [hr] at hn
          simpa using hn
      obtain ⟨k, hk, hc⟩ := ih (n + 1) hlen
      exact ⟨k, by omega, hc⟩
  -- every edge of the current segment is emitted
  have hemit : ∀ L n, (st n).rest.length = L → ∀ y ∈ (st n).head :: (st n).rest,
      ∃ k, n ≤ k ∧ π k = y := by
    intro L
    induction L with
    | zero =>
      intro n hn y hy
      rw [List.length_eq_zero_iff.mp hn] at hy
      exact ⟨n, le_rfl, (List.mem_singleton.mp hy).symm⟩
    | succ L ih =>
      intro n hn y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨n, le_rfl, rfl⟩
      · have hst : (st (n + 1)).head :: (st (n + 1)).rest = (st n).rest := by
          rcases hr : (st n).rest with _ | ⟨y, r⟩
          · rw [hr] at hn
            simp at hn
          · rw [st_succ, loopStep_cons sg _ hr]
        have hlen : (st (n + 1)).rest.length = L := by
          have := congrArg List.length hst
          simp only [List.length_cons] at this
          omega
        obtain ⟨k, hk, hπk⟩ := ih (n + 1) hlen y (hst ▸ hy)
        exact ⟨k, by omega, hπk⟩
  have hmark : ∀ (P : A.Edge → Prop), (∀ c, ∃ x ∈ (sg c).head :: (sg c).rest, P x) →
      ∀ N, ∃ n, N ≤ n ∧ P (π n) := by
    intro P hP' N
    obtain ⟨k, hk, c, hc⟩ := hrefill _ N rfl
    obtain ⟨x, hx, hPx⟩ := hP' c
    rw [← hc] at hx
    obtain ⟨n, hn, hπn⟩ := hemit _ k rfl x hx
    exact ⟨n, by omega, hπn ▸ hPx⟩
  refine ⟨π, hplay, hcons, ?_, hmark Mark1 fun c => hM1 _ _, hmark Mark2 fun c => hM2 _ _⟩
  -- eventually every segment is a segment of the loop
  obtain ⟨N, -, c, hc⟩ := hrefill _ 0 rfl
  have hfresh : ∀ k, (st (N + k)).fresh = true := by
    intro k
    induction k with
    | zero => rw [Nat.add_zero, hc]
    | succ k ih =>
      rw [← Nat.add_assoc, st_succ]
      rcases hr : (st (N + k)).rest with _ | ⟨y, r⟩
      · rw [loopStep_nil sg _ hr]
      · rw [loopStep_cons sg _ hr]
        exact ih
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (hJ (N + k)).2 (hfresh k) _ List.mem_cons_self

end BCMPK2

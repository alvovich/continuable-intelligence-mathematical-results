import BCMPK4.K2.Edges
import BCMPK4.K2.Loop

/-!
# Eve cannot win `G_s` with `s` memory states

Lemma 42 (arXiv:2611.10136v1, p. 30): "Eve cannot win the game `G_s` using `s` memory states."

The proof is an induction on the level `t ≤ s` inside `G_s` itself. A configuration is a position
with a memory state of Eve's strategy `S`. For a configuration `c` at a position `(w, q̂)`,
`Rset S (2t) c u` is the set of memory states with which `S` can reach `(u, q̂)` from `c` along
directions in `C_t = {c_1, …, c_{2t}}` (indices below `2t`). `LowerL S t` says that from every
reachable configuration at a position `q̂` some node `u` has `|Rset S (2t) c u| ≥ t + 1`.

* `lowerL_zero`: the case `t = 0`.
* `claim43`: from a configuration at `q_t` below `c`, some node `w1` has the property that below
  every proper extension `u` of `w1` in `C_t` some memory state of `Rset S (2t) c u` makes Eve
  answer a request of level `t` at `u` with priority 3. Otherwise Adam forces infinitely many
  priorities 2 and no priority 3, which loses for Eve.
* `final_play`: if moreover `|Rset S (2t) c u| ≤ t` for all `u`, then by `LowerL S (t-1)` Adam can
  always reach such a memory state along `C_{t-1}`, request level `t`, receive priority 3 with
  direction `c_1`, and return to `q̂`. Then `c_{2t-1}` is the highest direction seen infinitely
  often, which is odd, together with infinitely many priorities 3: Eve loses.
-/

set_option autoImplicit false

namespace BCMPK2

open BCMP

/-- Configurations of `G_s` for the memory set `M`. -/
abbrev GCfg (s : ℕ) (M : Type) : Type := Pos (Fin (2 * s)) (GsState s) × M

variable {s : ℕ}

/-- The direction `c_{2i-1}` of a request of level `i` (index `2 * i.val`). -/
def dReq (i : Fin s) : Fin (2 * s) := ⟨2 * i.val, by have := i.isLt; omega⟩

/-- The direction `c_1`. -/
def dZero (hs : 0 < s) : Fin (2 * s) := ⟨0, Nat.mul_pos Nat.two_pos hs⟩

/-- Adam's request of level `i` at the node `u`. -/
def reqEdge (hs : 0 < s) (u : List (Fin (2 * s))) (i : Fin s) : (Gs s hs).arena.Edge :=
  ⟨(u, .hat), 0, dReq i, .p i, ⟨i, rfl, rfl, rfl⟩⟩

/-- Adam's move from `(u, q_i)` in direction `d` to the state `q̂`. -/
def qEdge (hs : 0 < s) (u : List (Fin (2 * s))) (i : Fin s) (d : Fin (2 * s))
    (hd : d.val < 2 * (i.val + 1)) : (Gs s hs).arena.Edge :=
  ⟨(u, .q i), 0, d, .hat, ⟨rfl, hd, Or.inr rfl⟩⟩

/-- Adam's move from `(u, q_i)` in direction `d` staying in `q_i`. -/
def qEdgeStay (hs : 0 < s) (u : List (Fin (2 * s))) (i : Fin s) (d : Fin (2 * s))
    (hd : d.val < 2 * (i.val + 1)) : (Gs s hs).arena.Edge :=
  ⟨(u, .q i), 0, d, .q i, ⟨rfl, hd, Or.inl rfl⟩⟩

variable {hs : 0 < s} {M : Type}

section Defs

variable (S : MemStrategy (Gs s hs).arena .eve M)

/-- `S` leads from `c` to `c'` along directions with index below `b`. -/
def Reach (b : ℕ) (c c' : GCfg s M) : Prop :=
  ∃ p : List (Gs s hs).arena.Edge, SPath S c p c' ∧ ∀ e ∈ p, e.dir.val < b

/-- The memory states with which `S` reaches `(u, q̂)` from `c` along directions below `b`. -/
def Rset (b : ℕ) (c : GCfg s M) (u : List (Fin (2 * s))) : Set M :=
  {m | Reach S b c ((u, .hat), m)}

/-- The configuration `c` is reached by `S` from the initial configuration. -/
def ReachInit (c : GCfg s M) : Prop :=
  ∃ p : List (Gs s hs).arena.Edge, SPath S ((Gs s hs).arena.init, S.init) p c

/-- The statement `L(t)` of the induction. -/
def LowerL (t : ℕ) : Prop :=
  ∀ c : GCfg s M, ReachInit S c → c.1.2 = .hat → ∃ u, t + 1 ≤ (Rset S (2 * t) c u).ncard

end Defs

/-- With memory `m` at `(u, q̂)`, Eve answers Adam's request of level `i` with priority 3. -/
def Allows3 (S : MemStrategy (Gs s hs).arena .eve M) (i : Fin s) (u : List (Fin (2 * s)))
    (m : M) : Prop :=
  (S.choose (S.update m (reqEdge hs u i)) (u ++ [dReq i], .p i) rfl).label = 2

section Steps

variable (S : MemStrategy (Gs s hs).arena .eve M)

theorem owner_ne_eve (x : Pos (Fin (2 * s)) (GsState s)) (h : x.2 = .hat ∨ ∃ i, x.2 = .q i) :
    (Gs s hs).arena.owner x ≠ .eve := by
  obtain ⟨w, st⟩ := x
  rcases h with h | ⟨i, h⟩
  · simp only at h
    subst h
    exact fun h => nomatch h
  · simp only at h
    subst h
    exact fun h => nomatch h

theorem step_adam {c : GCfg s M} {e : (Gs s hs).arena.Edge} (he : e.src = c.1)
    (h : c.1.2 = .hat ∨ ∃ i, c.1.2 = .q i) : Step S c e :=
  ⟨he, fun ho => absurd ho (owner_ne_eve c.1 h)⟩

theorem step_eve (m : M) (v : Pos (Fin (2 * s)) (GsState s)) (hv : (Gs s hs).arena.owner v = .eve) :
    Step S (v, m) (S.choose m v hv) :=
  ⟨S.choose_src m v hv, fun _ => rfl⟩

theorem Reach.refl (b : ℕ) (c : GCfg s M) : Reach S b c c :=
  ⟨[], SPath.nil c, by simp⟩

variable {S}

theorem Reach.of_path {b : ℕ} {c c' : GCfg s M} {p : List (Gs s hs).arena.Edge}
    (hp : SPath S c p c') (hd : ∀ e ∈ p, e.dir.val < b) : Reach S b c c' :=
  ⟨p, hp, hd⟩

theorem Reach.trans {b : ℕ} {c c' c'' : GCfg s M} (h : Reach S b c c') (h' : Reach S b c' c'') :
    Reach S b c c'' := by
  obtain ⟨p, hp, hpd⟩ := h
  obtain ⟨q, hq, hqd⟩ := h'
  exact ⟨p ++ q, hp.append hq, fun e he => (List.mem_append.mp he).elim (hpd e) (hqd e)⟩

theorem Reach.mono {b b' : ℕ} {c c' : GCfg s M} (hb : b ≤ b') (h : Reach S b c c') :
    Reach S b' c c' := by
  obtain ⟨p, hp, hpd⟩ := h
  exact ⟨p, hp, fun e he => lt_of_lt_of_le (hpd e he) hb⟩

theorem ReachInit.trans {c c' : GCfg s M} {p : List (Gs s hs).arena.Edge} (h : ReachInit S c)
    (h' : SPath S c p c') : ReachInit S c' := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q ++ p, hq.append h'⟩

theorem ReachInit.reach {b : ℕ} {c c' : GCfg s M} (h : ReachInit S c) (h' : Reach S b c c') :
    ReachInit S c' := by
  obtain ⟨p, hp, -⟩ := h'
  exact h.trans hp

variable (S)

/-- Adam walks from `(u, q_i)` along a nonempty word `v` over `C_i`, ending in `(u v, q̂)`. -/
theorem walk (i : Fin s) : ∀ (v : List (Fin (2 * s))), v ≠ [] →
    (∀ d ∈ v, d.val < 2 * (i.val + 1)) → ∀ (u : List (Fin (2 * s))) (m : M),
    ∃ (p : List (Gs s hs).arena.Edge) (m' : M), SPath S ((u, .q i), m) p ((u ++ v, .hat), m') ∧
      ∀ e ∈ p, e.dir.val < 2 * (i.val + 1) ∧ e.label = 0
  | [], h, _, _, _ => absurd rfl h
  | [d], _, hd, u, m => by
    have hd' := hd d List.mem_cons_self
    refine ⟨[qEdge hs u i d hd'], _,
      SPath.single (step_adam S rfl (Or.inr ⟨i, rfl⟩)), fun e he => ?_⟩
    rw [List.mem_singleton] at he
    subst he
    exact ⟨hd', rfl⟩
  | d :: d' :: v, _, hd, u, m => by
    have hd' := hd d List.mem_cons_self
    obtain ⟨p, m', hp, hpe⟩ := walk i (d' :: v) (List.cons_ne_nil _ _)
      (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (u ++ [d])
      (S.update m (qEdgeStay hs u i d hd'))
    have hu : u ++ [d] ++ d' :: v = u ++ d :: d' :: v := by simp
    rw [hu] at hp
    refine ⟨qEdgeStay hs u i d hd' :: p, m', SPath.cons (step_adam S rfl (Or.inr ⟨i, rfl⟩)) hp,
      fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hd', rfl⟩
    · exact hpe e he

theorem lowerL_zero [Finite M] : LowerL S 0 := by
  rintro ⟨⟨w, st⟩, m⟩ - hst
  simp only at hst
  subst hst
  refine ⟨w, ?_⟩
  have hmem : m ∈ Rset S (2 * 0) ((w, .hat), m) w := Reach.refl S _ _
  have := (Set.ncard_pos (Set.toFinite _)).mpr ⟨m, hmem⟩
  omega

end Steps

theorem fin3_le_one : ∀ l : Fin 3, l ≠ 2 → l ≤ 1 := by decide

/-- Claim 43′: from a configuration at `q_i` reached within `C_i` from `c`, some node `w1` makes
Eve answer priority 3 below every proper extension of `w1` in `C_i`, for some memory state of
`Rset`. -/
theorem claim43 (S : MemStrategy (Gs s hs).arena .eve M)
    (hwin : (Gs s hs).toGame.IsWinning S.toStrategy) (i : Fin s) (cb c0 : GCfg s M)
    (hc0 : ReachInit S c0) (hb0 : Reach S (2 * (i.val + 1)) cb c0) (hq0 : c0.1.2 = .q i) :
    ∃ (w1 : List (Fin (2 * s))) (m1 : M), Reach S (2 * (i.val + 1)) c0 ((w1, .q i), m1) ∧
      ∀ v : List (Fin (2 * s)), v ≠ [] → (∀ d ∈ v, d.val < 2 * (i.val + 1)) →
        ∃ m' ∈ Rset S (2 * (i.val + 1)) cb (w1 ++ v), Allows3 S i (w1 ++ v) m' := by
  by_contra hneg
  push Not at hneg
  obtain ⟨pre, hpre⟩ := hc0
  let Inv : GCfg s M → Prop := fun x => Reach S (2 * (i.val + 1)) c0 x ∧ x.1.2 = .q i
  have seg : ∀ x, Inv x → ∃ (e : (Gs s hs).arena.Edge) (p : List (Gs s hs).arena.Edge)
      (x' : GCfg s M), SPath S x (e :: p) x' ∧ Inv x' ∧ (∀ y ∈ e :: p, y.label ≠ 2) ∧
        (∃ y ∈ e :: p, y.label = 1) ∧ (∃ y ∈ e :: p, y.label = 1) := by
    rintro ⟨⟨xw, xs⟩, mx⟩ ⟨hx, hxq⟩
    simp only at hxq
    subst hxq
    obtain ⟨v, hv, hvd, hnot⟩ := hneg xw mx hx
    obtain ⟨pw, m', hpw, hpwe⟩ := walk S i v hv hvd xw mx
    have hm' : m' ∈ Rset S (2 * (i.val + 1)) cb (xw ++ v) :=
      hb0.trans (hx.trans (Reach.of_path hpw fun e he => (hpwe e he).1))
    have hA := hnot m' hm'
    let er := reqEdge hs (xw ++ v) i
    let a := S.choose (S.update m' er) (xw ++ v ++ [dReq i], .p i) rfl
    have hser : Step S ((xw ++ v, .hat), m') er := step_adam S rfl (Or.inl rfl)
    have hsa : Step S (nextCfg S ((xw ++ v, .hat), m') er) a := step_eve S _ _ _
    have hasrc : a.src.2 = .p i := congrArg Prod.snd (S.choose_src _ _ _)
    obtain ⟨hat, hal⟩ := edge_p a hasrc
    have hal1 : a.label = 1 ∧ a.dir.val = 2 * i.val + 1 := hal.resolve_right fun h => hA h.1
    have hseg := hpw.append (SPath.cons hser (SPath.single hsa))
    obtain ⟨e, p, hL⟩ := List.exists_cons_of_ne_nil
      (show pw ++ [er, a] ≠ [] from List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    rw [hL] at hseg
    have hdirs : ∀ y ∈ pw ++ [er, a], y.dir.val < 2 * (i.val + 1) := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact (hpwe y hy).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · change 2 * i.val < _
          omega
        · omega
    refine ⟨e, p, _, hseg, ⟨hx.trans (Reach.of_path hseg (hL ▸ hdirs)), hat⟩, ?_, ?_, ?_⟩
    · intro y hy
      rw [← hL] at hy
      rcases List.mem_append.mp hy with hy | hy
      · rw [(hpwe y hy).2]
        decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact (by decide : (0 : Fin 3) ≠ 2)
        · rw [hal1.1]
          decide
    · exact ⟨a, hL ▸ List.mem_append_right _ (by simp), hal1.1⟩
    · exact ⟨a, hL ▸ List.mem_append_right _ (by simp), hal1.1⟩
  obtain ⟨π, hplay, hcons, ⟨N, hN⟩, hM, -⟩ :=
    exists_loop_play (Inv := Inv) (fun y => y.label ≠ 2) (fun y => y.label = 1)
      (fun y => y.label = 1) pre c0 hpre ⟨Reach.refl S _ _, hq0⟩ seg
  obtain ⟨k, hk, hkW⟩ := hwin π hplay hcons
  have h1 : IsMaxInfOften (fun n => (π n).label) 1 :=
    isMaxInfOften_of_eventually_le N (fun n hn => fin3_le_one _ (hN n hn))
      ((infOften_iff_forall_exists _ _).mpr hM)
  rw [IsMaxInfOften.unique hk h1] at hkW
  exact hkW

variable [Finite M]

/-- The final play of the step `L(t-1) → L(t)` (`t = i.val + 1`). -/
theorem final_play (S : MemStrategy (Gs s hs).arena .eve M)
    (hwin : (Gs s hs).toGame.IsWinning S.toStrategy) (i : Fin s) (ih : LowerL S i.val)
    (cb : GCfg s M) (hcb : ReachInit S cb)
    (hcon : ∀ u, (Rset S (2 * (i.val + 1)) cb u).ncard ≤ i.val + 1)
    (w1 : List (Fin (2 * s)))
    (hP : ∀ v : List (Fin (2 * s)), v ≠ [] → (∀ d ∈ v, d.val < 2 * (i.val + 1)) →
      ∃ m' ∈ Rset S (2 * (i.val + 1)) cb (w1 ++ v), Allows3 S i (w1 ++ v) m')
    (x0 : GCfg s M) (hx0 : ReachInit S x0) (hx0h : x0.1.2 = .hat)
    (hx0r : Reach S (2 * (i.val + 1)) cb x0) (hx0w : x0.1.1 = w1 ++ [dZero hs]) : False := by
  obtain ⟨pre, hpre⟩ := hx0
  let Inv : GCfg s M → Prop := fun x => x.1.2 = .hat ∧ Reach S (2 * (i.val + 1)) cb x ∧
    ∃ v' : List (Fin (2 * s)), x.1.1 = w1 ++ dZero hs :: v' ∧ ∀ d ∈ v', d.val < 2 * (i.val + 1)
  have seg : ∀ x, Inv x → ∃ (e : (Gs s hs).arena.Edge) (p : List (Gs s hs).arena.Edge)
      (x' : GCfg s M), SPath S x (e :: p) x' ∧ Inv x' ∧
        (∀ y ∈ e :: p, y.dir.val ≤ 2 * i.val) ∧ (∃ y ∈ e :: p, y.dir.val = 2 * i.val) ∧
        (∃ y ∈ e :: p, y.label = 2) := by
    rintro x ⟨hxh, hxr, v', hxw, hv'⟩
    have hix : ReachInit S x := hcb.reach hxr
    obtain ⟨y, hy⟩ := ih x hix hxh
    have hsub : Rset S (2 * i.val) x y ⊆ Rset S (2 * (i.val + 1)) cb y := fun m hm =>
      hxr.trans (Reach.mono (by omega) hm)
    have heq : Rset S (2 * i.val) x y = Rset S (2 * (i.val + 1)) cb y :=
      Set.eq_of_subset_of_ncard_le hsub (by have := hcon y; omega) (Set.toFinite _)
    have hpos : 0 < (Rset S (2 * i.val) x y).ncard := by omega
    obtain ⟨m0, q0, hq0, hq0d⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    have hynode : y = x.1.1 ++ q0.map (·.dir) := hq0.node
    let v := dZero hs :: (v' ++ q0.map (·.dir))
    have hyv : y = w1 ++ v := by rw [hynode, hxw]; simp [v]
    have hvd : ∀ d ∈ v, d.val < 2 * (i.val + 1) := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · change 0 < 2 * (i.val + 1)
        omega
      rcases List.mem_append.mp hd with hd | hd
      · exact hv' d hd
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
        have := hq0d e he
        omega
    obtain ⟨m', hm', hA⟩ := hP v (List.cons_ne_nil _ _) hvd
    rw [← hyv] at hm' hA
    rw [← heq] at hm'
    obtain ⟨q, hq, hqd⟩ := hm'
    let er := reqEdge hs y i
    let a := S.choose (S.update m' er) (y ++ [dReq i], .p i) rfl
    have hser : Step S ((y, .hat), m') er := step_adam S rfl (Or.inl rfl)
    have hsa : Step S (nextCfg S ((y, .hat), m') er) a := step_eve S _ _ _
    have hasrc : a.src.2 = .p i := congrArg Prod.snd (S.choose_src _ _ _)
    obtain ⟨hat, hal⟩ := edge_p a hasrc
    have hal2 : a.label = 2 ∧ a.dir.val = 0 := hal.resolve_left fun h => by
      have : a.label = 2 := hA
      rw [h.1] at this
      exact absurd this (by decide)
    let c2 := nextCfg S (nextCfg S ((y, .hat), m') er) a
    have hq2 : c2.1.2 = .q i := hat
    let eA := qEdge hs c2.1.1 i (dZero hs) (by simp [dZero])
    have hseA : Step S c2 eA := step_adam S (Prod.ext rfl hq2.symm) (Or.inr ⟨i, hq2⟩)
    have hseg := hq.append (SPath.cons hser (SPath.cons hsa (SPath.single hseA)))
    have hdirs : ∀ z ∈ q ++ [er, a, eA], z.dir.val ≤ 2 * i.val := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact le_of_lt (hqd z hz)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact le_rfl
        · omega
        · exact Nat.zero_le _
    obtain ⟨e, p, hL⟩ := List.exists_cons_of_ne_nil
      (show q ++ [er, a, eA] ≠ [] from List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    have hxnode := hseg.node
    rw [hL] at hseg
    refine ⟨e, p, _, hseg, ⟨rfl, hxr.trans (Reach.of_path hseg fun z hz => ?_),
      v' ++ (q ++ [er, a, eA]).map (·.dir), ?_, ?_⟩, hL ▸ hdirs, ?_, ?_⟩
    · have := hdirs z (hL ▸ hz)
      omega
    · rw [hxnode, hxw]
      simp
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hv' d hd
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd
        have := hdirs z hz
        omega
    · exact ⟨er, hL ▸ List.mem_append_right _ (by simp), rfl⟩
    · exact ⟨a, hL ▸ List.mem_append_right _ (by simp), hal2.1⟩
  obtain ⟨π, hplay, hcons, ⟨N, hN⟩, hM1, hM2⟩ :=
    exists_loop_play (Inv := Inv) (fun y => y.dir.val ≤ 2 * i.val) (fun y => y.dir.val = 2 * i.val)
      (fun y => y.label = 2) pre x0 hpre
      ⟨hx0h, hx0r, [], by rw [hx0w], fun d hd => absurd hd List.not_mem_nil⟩ seg
  obtain ⟨k, hk, hkW⟩ := hwin π hplay hcons
  have h2 : IsMaxInfOften (fun n => (π n).label) 2 :=
    isMaxInfOften_of_eventually_le 0 (fun n _ => Fin.le_last _)
      ((infOften_iff_forall_exists _ _).mpr hM2)
  rw [IsMaxInfOften.unique hk h2] at hkW
  change (Gs s hs).arena.branch π ∈ GsW3 s at hkW
  rw [branch_eq] at hkW
  obtain ⟨j, hj, heven⟩ := hkW
  have hj0 : IsMaxInfOften (fun n => (π n).dir) (dReq i) := by
    refine isMaxInfOften_of_eventually_le N (fun n hn => ?_) ((infOften_iff_forall_exists _ _).mpr
      fun K => ?_)
    · rw [Fin.le_def]
      exact hN n hn
    · obtain ⟨n, hn, hdn⟩ := hM1 K
      exact ⟨n, hn, Fin.ext hdn⟩
  rw [IsMaxInfOften.unique hj hj0] at heven
  change Even (2 * i.val + 1) at heven
  exact Nat.not_even_two_mul_add_one _ heven

/-- The induction step `L(t-1) → L(t)` for `t = i.val + 1 ≤ s`. -/
theorem lowerL_succ (S : MemStrategy (Gs s hs).arena .eve M)
    (hwin : (Gs s hs).toGame.IsWinning S.toStrategy) (i : Fin s) (ih : LowerL S i.val) :
    LowerL S (i.val + 1) := by
  rintro ⟨⟨w, st⟩, m⟩ hc hst
  simp only at hst
  subst hst
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ u, (Rset S (2 * (i.val + 1)) ((w, .hat), m) u).ncard ≤ i.val + 1 := fun u => by
    have := hcon u
    omega
  let cb : GCfg s M := ((w, .hat), m)
  let er := reqEdge hs w i
  let a0 := S.choose (S.update m er) (w ++ [dReq i], .p i) rfl
  have hser : Step S cb er := step_adam S rfl (Or.inl rfl)
  have hsa : Step S (nextCfg S cb er) a0 := step_eve S _ _ _
  have hasrc : a0.src.2 = .p i := congrArg Prod.snd (S.choose_src _ _ _)
  obtain ⟨hat, hal⟩ := edge_p a0 hasrc
  have hpath0 := SPath.cons hser (SPath.single hsa)
  let c0 := nextCfg S (nextCfg S cb er) a0
  have hb0 : Reach S (2 * (i.val + 1)) cb c0 := Reach.of_path hpath0 fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · change 2 * i.val < _
      omega
    · rcases hal with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hc0 : ReachInit S c0 := hc.trans hpath0
  obtain ⟨w1, m1, hr1, hP⟩ := claim43 S hwin i cb c0 hc0 hb0 hat
  obtain ⟨p1, m1', hp1, hp1e⟩ := walk S i [dZero hs] (List.cons_ne_nil _ _)
    (fun d hd => by rw [List.mem_singleton.mp hd]; simp [dZero]) w1 m1
  exact final_play S hwin i ih cb hc hcon' w1 hP ((w1 ++ [dZero hs], .hat), m1')
    ((hc0.reach hr1).trans hp1) rfl
    (hb0.trans (hr1.trans (Reach.of_path hp1 fun e he => (hp1e e he).1))) rfl

theorem lowerL_all (S : MemStrategy (Gs s hs).arena .eve M)
    (hwin : (Gs s hs).toGame.IsWinning S.toStrategy) : ∀ t, t ≤ s → LowerL S t
  | 0, _ => lowerL_zero S
  | t + 1, ht => lowerL_succ S hwin ⟨t, by omega⟩ (lowerL_all S hwin t (by omega))

/-- Lemma 42 (p. 30): "Eve cannot win the game `G_s` using `s` memory states", for every memory
set with at most `s` elements. -/
theorem lower (s : ℕ) (hs : 0 < s) (M : Type) [Fintype M] (hM : Fintype.card M ≤ s) :
    ¬ WinsWithMemory (Gs s hs).toGame .eve M := by
  rintro ⟨S, hS⟩
  obtain ⟨u, hu⟩ := lowerL_all S hS s le_rfl ((([] : List (Fin (2 * s))), .hat), S.init)
    ⟨[], SPath.nil _⟩ rfl
  have h1 := Set.ncard_le_card (Rset (hs := hs) S (2 * s) (([], .hat), S.init) u)
  rw [Nat.card_eq_fintype_card] at h1
  omega

end BCMPK2

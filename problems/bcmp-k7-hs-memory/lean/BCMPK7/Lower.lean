import BCMPK7.Edges

/-!
# Eve cannot win `H_s` with `s` memory states

The proof is an induction on the level `k : Fin s` inside `H_s` itself (paper level `k + 1`). A
configuration is a position with a memory state of Eve's strategy `S`. For a configuration `c`,
`Rset S b c v` is the set of memory states with which `S` reaches the position `v` from `c` along
directions with index below `b`. `LowerL S k` says: from every reachable configuration at `q_k`,
some Adam position `(u, q_i)` with `i ≤ k` is reached within `{c_1, …, c_{2k+2}}` with at least
`k + 2` memory states.

* `claim43` (Lemma 12 of the note): from a reachable configuration `c` at `q_k`, some node `w1`
  (reached at `q_k`) has the property that at every Adam position `(w1 v, q_i)`, `v` nonempty over
  `{c_1, …, c_{2k+2}}`, `i ≤ k`, some memory state of `Rset` makes Eve answer a request of level
  `k` with priority 3. Otherwise Adam forces infinitely many priorities 2 and no priority 3.
* `claim44` (Lemma 13 of the note): if moreover every such `Rset` has at most `k + 1` elements,
  then from every configuration at `q_k` reached from `c` Adam reaches an Adam position
  `(x v, q_i)` with every memory state of `Rset` there, along letters at most `c_{2k+1}`: for
  `k = 0` the set has one element; for `k ≥ 1` Adam switches to `q_{k-1}` by `c_1` and uses
  `LowerL S (k - 1)`, whose set is contained in the one of level `k` and therefore equal to it.
* `final_play` (Lemma 14 of the note): Adam alternates Lemma 13 with a request of level `k`,
  which Eve answers with priority 3 and `c_1`. The highest direction seen infinitely often is
  `c_{2k+1}`, which is odd, with infinitely many priorities 3: Eve loses.

The level-`k` subgame is played inside `H_s`, so no strategy is transferred between games.
-/

set_option autoImplicit false

namespace BCMPK7

open BCMP BCMPK2

/-- Configurations of `H_s` for the memory set `M`. -/
abbrev HCfg (s : ℕ) (M : Type) : Type := Pos (Fin (2 * s)) (HState s) × M

variable {s : ℕ} {hs : 0 < s} {M : Type}

section Defs

variable (S : MemStrategy (Hs s hs).arena .eve M)

/-- `S` leads from `c` to `c'` along directions with index below `b`. -/
def Reach (b : ℕ) (c c' : HCfg s M) : Prop :=
  ∃ p : List (Hs s hs).arena.Edge, SPath S c p c' ∧ ∀ e ∈ p, e.dir.val < b

/-- The memory states with which `S` reaches the position `v` from `c` along directions below
`b`. -/
def Rset (b : ℕ) (c : HCfg s M) (v : Pos (Fin (2 * s)) (HState s)) : Set M :=
  {m | Reach S b c (v, m)}

/-- The configuration `c` is reached by `S` from the initial configuration. -/
def ReachInit (c : HCfg s M) : Prop :=
  ∃ p : List (Hs s hs).arena.Edge, SPath S ((Hs s hs).arena.init, S.init) p c

/-- The statement `L(k)` of the induction. -/
def LowerL (k : Fin s) : Prop :=
  ∀ c : HCfg s M, ReachInit S c → c.1.2 = .q k →
    ∃ (u : List (Fin (2 * s))) (i : Fin s), i ≤ k ∧
      k.val + 2 ≤ (Rset S (2 * (k.val + 1)) c (u, .q i)).ncard

/-- With memory `m` at `(u, q_i)`, Eve answers Adam's request of level `k` with priority 3. -/
def Allows3 (k : Fin s) (u : List (Fin (2 * s))) (i : Fin s) (m : M) : Prop :=
  (S.choose (S.update m (reqEdge u i k)) (u ++ [dReq k], .p) rfl).label = 2

end Defs

section Steps

variable (S : MemStrategy (Hs s hs).arena .eve M)

theorem step_q {c : HCfg s M} {e : (Hs s hs).arena.Edge} (he : e.src = c.1) {i : Fin s}
    (h : c.1.2 = .q i) : Step S c e := by
  refine ⟨he, fun ho => ?_⟩
  obtain ⟨⟨w, st⟩, m⟩ := c
  simp only at h
  subst h
  exact nomatch ho

theorem step_eve (m : M) (v : Pos (Fin (2 * s)) (HState s))
    (hv : (Hs s hs).arena.owner v = .eve) : Step S (v, m) (S.choose m v hv) :=
  ⟨S.choose_src m v hv, fun _ => rfl⟩

theorem Reach.refl (b : ℕ) (c : HCfg s M) : Reach S b c c :=
  ⟨[], SPath.nil c, by simp⟩

variable {S}

theorem Reach.of_path {b : ℕ} {c c' : HCfg s M} {p : List (Hs s hs).arena.Edge}
    (hp : SPath S c p c') (hd : ∀ e ∈ p, e.dir.val < b) : Reach S b c c' :=
  ⟨p, hp, hd⟩

theorem Reach.trans {b : ℕ} {c c' c'' : HCfg s M} (h : Reach S b c c') (h' : Reach S b c' c'') :
    Reach S b c c'' := by
  obtain ⟨p, hp, hpd⟩ := h
  obtain ⟨q, hq, hqd⟩ := h'
  exact ⟨p ++ q, hp.append hq, fun e he => (List.mem_append.mp he).elim (hpd e) (hqd e)⟩

theorem Reach.mono {b b' : ℕ} {c c' : HCfg s M} (hb : b ≤ b') (h : Reach S b c c') :
    Reach S b' c c' := by
  obtain ⟨p, hp, hpd⟩ := h
  exact ⟨p, hp, fun e he => lt_of_lt_of_le (hpd e he) hb⟩

theorem ReachInit.trans {c c' : HCfg s M} {p : List (Hs s hs).arena.Edge} (h : ReachInit S c)
    (h' : SPath S c p c') : ReachInit S c' := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q ++ p, hq.append h'⟩

theorem ReachInit.reach {b : ℕ} {c c' : HCfg s M} (h : ReachInit S c) (h' : Reach S b c c') :
    ReachInit S c' := by
  obtain ⟨p, hp, -⟩ := h'
  exact h.trans hp

variable (S)

/-- Adam walks from `(u, q_k)` along a nonempty word `v` over `{c_1, …, c_{2k+2}}` to `(u v, q_i)`,
`i ≤ k`: fillers, and a switch at the last letter when `i < k`. -/
theorem walk (k i : Fin s) (hik : i ≤ k) : ∀ (v : List (Fin (2 * s))), v ≠ [] →
    (∀ d ∈ v, d.val < 2 * (k.val + 1)) → ∀ (u : List (Fin (2 * s))) (m : M),
    ∃ (p : List (Hs s hs).arena.Edge) (m' : M), SPath S ((u, .q k), m) p ((u ++ v, .q i), m') ∧
      ∀ e ∈ p, e.dir.val < 2 * (k.val + 1) ∧ e.label = 0
  | [], h, _, _, _ => absurd rfl h
  | [d], _, hd, u, m => by
    have hd' := hd d List.mem_cons_self
    refine ⟨[qEdge u k i hik d hd'], _, SPath.single (step_q S rfl rfl), fun e he => ?_⟩
    rw [List.mem_singleton] at he
    subst he
    exact ⟨hd', rfl⟩
  | d :: d' :: v, _, hd, u, m => by
    have hd' := hd d List.mem_cons_self
    obtain ⟨p, m', hp, hpe⟩ := walk k i hik (d' :: v) (List.cons_ne_nil _ _)
      (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (u ++ [d])
      (S.update m (qEdge u k k le_rfl d hd'))
    have hu : u ++ [d] ++ d' :: v = u ++ d :: d' :: v := by simp
    rw [hu] at hp
    refine ⟨qEdge u k k le_rfl d hd' :: p, m', SPath.cons (step_q S rfl rfl) hp, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hd', rfl⟩
    · exact hpe e he

end Steps

theorem fin3_le_one : ∀ l : Fin 3, l ≠ 2 → l ≤ 1 := by decide

/-- Eve's answer to a request of level `k` made from `(u, q_i)` with memory `m`. -/
theorem answer_spec (S : MemStrategy (Hs s hs).arena .eve M) (k i : Fin s)
    (u : List (Fin (2 * s))) (m : M) :
    let a := S.choose (S.update m (reqEdge u i k)) (u ++ [dReq k], .p) rfl
    Step S (nextCfg S ((u, .q i), m) (reqEdge u i k)) a ∧ a.tgt = .q k ∧
      ((a.label = 1 ∧ a.dir.val = 2 * k.val + 1) ∨ (a.label = 2 ∧ a.dir.val = 0)) := by
  intro a
  have hsrc : a.src = (u ++ [dReq k], .p) := S.choose_src _ _ _
  refine ⟨step_eve S _ _ _, edge_p_level a (by rw [hsrc]) (by rw [hsrc]; exact getLast_req u k)⟩

/-- Lemma 12 of the note, at level `k`. -/
theorem claim43 (S : MemStrategy (Hs s hs).arena .eve M)
    (hwin : (Hs s hs).toGame.IsWinning S.toStrategy) (k : Fin s) (cb : HCfg s M)
    (hcb : ReachInit S cb) (hq : cb.1.2 = .q k) :
    ∃ (w1 : List (Fin (2 * s))) (m1 : M), Reach S (2 * (k.val + 1)) cb ((w1, .q k), m1) ∧
      ∀ v : List (Fin (2 * s)), v ≠ [] → (∀ d ∈ v, d.val < 2 * (k.val + 1)) →
        ∀ i : Fin s, i ≤ k →
          ∃ m' ∈ Rset S (2 * (k.val + 1)) cb (w1 ++ v, .q i), Allows3 S k (w1 ++ v) i m' := by
  by_contra hneg
  push Not at hneg
  obtain ⟨pre, hpre⟩ := hcb
  let Inv : HCfg s M → Prop := fun x => Reach S (2 * (k.val + 1)) cb x ∧ x.1.2 = .q k
  have seg : ∀ x, Inv x → ∃ (e : (Hs s hs).arena.Edge) (p : List (Hs s hs).arena.Edge)
      (x' : HCfg s M), SPath S x (e :: p) x' ∧ Inv x' ∧ (∀ y ∈ e :: p, y.label ≠ 2) ∧
        (∃ y ∈ e :: p, y.label = 1) ∧ (∃ y ∈ e :: p, y.label = 1) := by
    rintro ⟨⟨xw, xs⟩, mx⟩ ⟨hx, hxq⟩
    simp only at hxq
    subst hxq
    obtain ⟨v, hv, hvd, i, hik, hnot⟩ := hneg xw mx hx
    obtain ⟨pw, m', hpw, hpwe⟩ := walk S k i hik v hv hvd xw mx
    have hm' : m' ∈ Rset S (2 * (k.val + 1)) cb (xw ++ v, .q i) :=
      hx.trans (Reach.of_path hpw fun e he => (hpwe e he).1)
    have hA := hnot m' hm'
    let er := reqEdge (hs := hs) (xw ++ v) i k
    obtain ⟨hsa, hat, hal⟩ := answer_spec S k i (xw ++ v) m'
    set a := S.choose (S.update m' er) (xw ++ v ++ [dReq k], .p) rfl with ha
    have hser : Step S ((xw ++ v, .q i), m') er := step_q S rfl rfl
    have hal1 : a.label = 1 ∧ a.dir.val = 2 * k.val + 1 := hal.resolve_right fun h => hA h.1
    have hseg := hpw.append (SPath.cons hser (SPath.single hsa))
    obtain ⟨e, p, hL⟩ := List.exists_cons_of_ne_nil
      (show pw ++ [er, a] ≠ [] from List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    rw [hL] at hseg
    have hdirs : ∀ y ∈ pw ++ [er, a], y.dir.val < 2 * (k.val + 1) := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact (hpwe y hy).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · change 2 * k.val < _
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
      (fun y => y.label = 1) pre cb hpre ⟨Reach.refl S _ _, hq⟩ seg
  obtain ⟨l, hl, hlW⟩ := hwin π hplay hcons
  have h1 : IsMaxInfOften (fun n => (π n).label) 1 :=
    isMaxInfOften_of_eventually_le N (fun n hn => fin3_le_one _ (hN n hn))
      ((infOften_iff_forall_exists _ _).mpr hM)
  rw [IsMaxInfOften.unique hl h1] at hlW
  exact hlW

variable [Finite M]

/-- Lemma 13 of the note, at level `k`, given `L(k - 1)` when `k ≥ 1`. -/
theorem claim44 (S : MemStrategy (Hs s hs).arena .eve M) (k : Fin s)
    (ih : ∀ k' : Fin s, k'.val + 1 = k.val → LowerL S k') (cb : HCfg s M) (hcb : ReachInit S cb)
    (hcon : ∀ (u : List (Fin (2 * s))) (i : Fin s), i ≤ k →
      (Rset S (2 * (k.val + 1)) cb (u, .q i)).ncard ≤ k.val + 1)
    (x : HCfg s M) (hxr : Reach S (2 * (k.val + 1)) cb x) (hxq : x.1.2 = .q k) :
    ∃ (v : List (Fin (2 * s))) (i : Fin s), i ≤ k ∧ (∀ d ∈ v, d.val ≤ 2 * k.val) ∧
      ∀ m ∈ Rset S (2 * (k.val + 1)) cb (x.1.1 ++ v, .q i),
        ∃ p : List (Hs s hs).arena.Edge, SPath S x p ((x.1.1 ++ v, .q i), m) ∧
          ∀ e ∈ p, e.dir.val ≤ 2 * k.val := by
  obtain ⟨⟨xw, xs⟩, mx⟩ := x
  simp only at hxq
  subst hxq
  rcases Nat.eq_zero_or_pos k.val with hk0 | hk0
  · -- level 1: the set at `x` has at most one element, `mx` among them
    refine ⟨[], k, le_rfl, by simp, fun m hm => ⟨[], ?_, by simp⟩⟩
    have hmx : mx ∈ Rset S (2 * (k.val + 1)) cb (xw ++ [], .q k) := by
      rw [List.append_nil]
      exact hxr
    have h1 : (Rset S (2 * (k.val + 1)) cb (xw ++ [], .q k)).ncard ≤ 1 := by
      have := hcon (xw ++ []) k le_rfl
      omega
    have := (Set.ncard_le_one_iff (Set.toFinite _)).mp h1 hm hmx
    rw [this, List.append_nil]
    exact SPath.nil _
  · -- level `k + 1 ≥ 2`: switch to `q_{k-1}` and use `L(k - 1)`
    let k' : Fin s := ⟨k.val - 1, by omega⟩
    have hk'k : k' ≤ k := by rw [Fin.le_def]; exact Nat.sub_le _ _
    let sw := qEdge (hs := hs) xw k k' hk'k (dZero hs) (by simp [dZero])
    have hsw : Step S ((xw, .q k), mx) sw := step_q S rfl rfl
    let x' := nextCfg S ((xw, .q k), mx) sw
    have hx'r : Reach S (2 * (k.val + 1)) cb x' :=
      hxr.trans (Reach.of_path (SPath.single hsw) fun e he => by
        rw [List.mem_singleton.mp he]
        change 0 < _
        omega)
    obtain ⟨u, i, hik', hu⟩ := ih k' (by simp [k']; omega) x' (hcb.reach hx'r) rfl
    have hb : 2 * (k'.val + 1) = 2 * k.val := by simp [k']; omega
    rw [hb] at hu
    have hsub : Rset S (2 * k.val) x' (u, .q i) ⊆ Rset S (2 * (k.val + 1)) cb (u, .q i) :=
      fun m hm => hx'r.trans (Reach.mono (by omega) hm)
    have hik : i ≤ k := hik'.trans hk'k
    have heq : Rset S (2 * k.val) x' (u, .q i) = Rset S (2 * (k.val + 1)) cb (u, .q i) :=
      Set.eq_of_subset_of_ncard_le hsub (by have := hcon u i hik; simp [k'] at hu; omega)
        (Set.toFinite _)
    have hpos : 0 < (Rset S (2 * k.val) x' (u, .q i)).ncard := by omega
    obtain ⟨m0, q0, hq0, hq0d⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    have hunode : u = xw ++ dZero hs :: q0.map (·.dir) := by
      have h := hq0.node
      dsimp only at h
      rw [h]
      simp [x', nextCfg, Arena.Edge.target, sw, qEdge]
    refine ⟨dZero hs :: q0.map (·.dir), i, hik, fun d hd => ?_, fun m hm => ?_⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.zero_le _
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
        have := hq0d e he
        omega
    · have hu' : ((xw, HState.q k), mx).1.1 ++ dZero hs :: q0.map (·.dir) = u := hunode.symm
      rw [hu'] at hm ⊢
      rw [← heq] at hm
      obtain ⟨p, hp, hpd⟩ := hm
      refine ⟨sw :: p, SPath.cons hsw hp, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact Nat.zero_le _
      · have := hpd e he
        omega

/-- The final play of the step `L(k - 1) → L(k)`. -/
theorem final_play (S : MemStrategy (Hs s hs).arena .eve M)
    (hwin : (Hs s hs).toGame.IsWinning S.toStrategy) (k : Fin s)
    (ih : ∀ k' : Fin s, k'.val + 1 = k.val → LowerL S k') (cb : HCfg s M) (hcb : ReachInit S cb)
    (hcon : ∀ (u : List (Fin (2 * s))) (i : Fin s), i ≤ k →
      (Rset S (2 * (k.val + 1)) cb (u, .q i)).ncard ≤ k.val + 1)
    (w1 : List (Fin (2 * s)))
    (hP : ∀ v : List (Fin (2 * s)), v ≠ [] → (∀ d ∈ v, d.val < 2 * (k.val + 1)) →
      ∀ i : Fin s, i ≤ k →
        ∃ m' ∈ Rset S (2 * (k.val + 1)) cb (w1 ++ v, .q i), Allows3 S k (w1 ++ v) i m')
    (x0 : HCfg s M) (hx0 : ReachInit S x0) (hx0q : x0.1.2 = .q k)
    (hx0r : Reach S (2 * (k.val + 1)) cb x0) (hx0w : x0.1.1 = w1 ++ [dZero hs]) : False := by
  obtain ⟨pre, hpre⟩ := hx0
  let Inv : HCfg s M → Prop := fun x => x.1.2 = .q k ∧ Reach S (2 * (k.val + 1)) cb x ∧
    ∃ v' : List (Fin (2 * s)), x.1.1 = w1 ++ dZero hs :: v' ∧ ∀ d ∈ v', d.val < 2 * (k.val + 1)
  have seg : ∀ x, Inv x → ∃ (e : (Hs s hs).arena.Edge) (p : List (Hs s hs).arena.Edge)
      (x' : HCfg s M), SPath S x (e :: p) x' ∧ Inv x' ∧
        (∀ y ∈ e :: p, y.dir.val ≤ 2 * k.val) ∧ (∃ y ∈ e :: p, y.dir.val = 2 * k.val) ∧
        (∃ y ∈ e :: p, y.label = 2) := by
    rintro x ⟨hxq, hxr, v', hxw, hv'⟩
    obtain ⟨v, i, hik, hvd, hpaths⟩ := claim44 S k ih cb hcb hcon x hxr hxq
    have hV : x.1.1 ++ v = w1 ++ dZero hs :: (v' ++ v) := by rw [hxw]; simp
    have hVd : ∀ d ∈ dZero hs :: (v' ++ v), d.val < 2 * (k.val + 1) := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · change 0 < _
        omega
      rcases List.mem_append.mp hd with hd | hd
      · exact hv' d hd
      · have := hvd d hd
        omega
    obtain ⟨m', hm', hA⟩ := hP _ (List.cons_ne_nil _ _) hVd i hik
    rw [← hV] at hm' hA
    obtain ⟨q, hq, hqd⟩ := hpaths m' hm'
    let y := x.1.1 ++ v
    let er := reqEdge (hs := hs) y i k
    obtain ⟨hsa, hat, hal⟩ := answer_spec S k i y m'
    set a := S.choose (S.update m' er) (y ++ [dReq k], .p) rfl with ha
    have hser : Step S ((y, .q i), m') er := step_q S rfl rfl
    have hal2 : a.label = 2 ∧ a.dir.val = 0 := hal.resolve_left fun h => by
      have : a.label = 2 := hA
      rw [h.1] at this
      exact absurd this (by decide)
    have hseg := hq.append (SPath.cons hser (SPath.single hsa))
    have hdirs : ∀ z ∈ q ++ [er, a], z.dir.val ≤ 2 * k.val := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hqd z hz
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact le_rfl
        · rw [hal2.2]
          exact Nat.zero_le _
    obtain ⟨e, p, hL⟩ := List.exists_cons_of_ne_nil
      (show q ++ [er, a] ≠ [] from List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    have hxnode := hseg.node
    rw [hL] at hseg
    refine ⟨e, p, _, hseg, ⟨hat, hxr.trans (Reach.of_path hseg fun z hz => ?_),
      v' ++ (q ++ [er, a]).map (·.dir), ?_, ?_⟩, hL ▸ hdirs, ?_, ?_⟩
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
    exists_loop_play (Inv := Inv) (fun y => y.dir.val ≤ 2 * k.val) (fun y => y.dir.val = 2 * k.val)
      (fun y => y.label = 2) pre x0 hpre
      ⟨hx0q, hx0r, [], by rw [hx0w], fun d hd => absurd hd List.not_mem_nil⟩ seg
  obtain ⟨l, hl, hlW⟩ := hwin π hplay hcons
  have h2 : IsMaxInfOften (fun n => (π n).label) 2 :=
    isMaxInfOften_of_eventually_le 0 (fun n _ => Fin.le_last _)
      ((infOften_iff_forall_exists _ _).mpr hM2)
  rw [IsMaxInfOften.unique hl h2] at hlW
  change (Hs s hs).arena.branch π ∈ GsW3 s at hlW
  rw [branch_eq] at hlW
  obtain ⟨j, hj, heven⟩ := hlW
  have hj0 : IsMaxInfOften (fun n => (π n).dir) (dReq k) := by
    refine isMaxInfOften_of_eventually_le N (fun n hn => ?_) ((infOften_iff_forall_exists _ _).mpr
      fun K => ?_)
    · rw [Fin.le_def]
      exact hN n hn
    · obtain ⟨n, hn, hdn⟩ := hM1 K
      exact ⟨n, hn, Fin.ext hdn⟩
  rw [IsMaxInfOften.unique hj hj0] at heven
  change Even (2 * k.val + 1) at heven
  exact Nat.not_even_two_mul_add_one _ heven

/-- The induction step `L(k - 1) → L(k)`. -/
theorem lowerL_step (S : MemStrategy (Hs s hs).arena .eve M)
    (hwin : (Hs s hs).toGame.IsWinning S.toStrategy) (k : Fin s)
    (ih : ∀ k' : Fin s, k'.val + 1 = k.val → LowerL S k') : LowerL S k := by
  intro cb hcb hq
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ (u : List (Fin (2 * s))) (i : Fin s), i ≤ k →
      (Rset S (2 * (k.val + 1)) cb (u, .q i)).ncard ≤ k.val + 1 := fun u i hi => by
    have := hcon u i hi
    omega
  obtain ⟨w1, m1, hr1, hP⟩ := claim43 S hwin k cb hcb hq
  let f := qEdge (hs := hs) w1 k k le_rfl (dZero hs) (by simp [dZero])
  have hf : Step S ((w1, .q k), m1) f := step_q S rfl rfl
  have hfr : Reach S (2 * (k.val + 1)) ((w1, .q k), m1) (nextCfg S ((w1, .q k), m1) f) :=
    Reach.of_path (SPath.single hf) fun e he => by
      rw [List.mem_singleton.mp he]
      change 0 < _
      omega
  exact final_play S hwin k ih cb hcb hcon' w1 hP _ ((hcb.reach hr1).reach hfr) rfl
    (hr1.trans hfr) rfl

theorem lowerL_all (S : MemStrategy (Hs s hs).arena .eve M)
    (hwin : (Hs s hs).toGame.IsWinning S.toStrategy) : ∀ (n : ℕ) (k : Fin s), k.val = n → LowerL S k
  | 0, k, hk => lowerL_step S hwin k fun k' hk' => absurd hk' (by omega)
  | n + 1, k, hk => lowerL_step S hwin k fun k' hk' => lowerL_all S hwin n k' (by omega)

end BCMPK7

namespace BCMPK7

open BCMP BCMPK2

/-- Eve cannot win `H_s` with a memory set of at most `s` elements. -/
theorem lower (s : ℕ) (hs : 0 < s) (M : Type) [Fintype M] (hM : Fintype.card M ≤ s) :
    ¬ WinsWithMemory (Hs s hs).toGame .eve M := by
  rintro ⟨S, hS⟩
  let k : Fin s := ⟨s - 1, by omega⟩
  obtain ⟨u, i, -, hu⟩ := lowerL_all S hS k.val k rfl
    ((([] : List (Fin (2 * s))), .q k), S.init) ⟨[], SPath.nil _⟩ rfl
  have h1 := Set.ncard_le_card (Rset (hs := hs) S (2 * (k.val + 1))
    ((([] : List (Fin (2 * s))), .q k), S.init) (u, .q i))
  rw [Nat.card_eq_fintype_card] at h1
  have hk : k.val = s - 1 := rfl
  omega

end BCMPK7

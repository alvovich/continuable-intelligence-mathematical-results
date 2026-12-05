import BCMPK4.K2.Plays

/-!
# Theorem 9 of the note: transfer of strategies with memory through reachable positions

Two prioritized games `G`, `G'` on the same tree `D^*` with the same number of priorities and the
same sets `W`, a state map `φ : Q → Q'` and a recovery `ψ : Pos D Q' → Q`. If on every position
reachable in `G` the owners agree, every edge of `G` is an edge of `G'` after `φ` (with `ψ`
recovering its target), and every edge of `G'` at the image position comes from an edge of `G`
(recovered by `ψ`), then for every player and every memory type `M` the player wins `G` with
memory `M` iff the player wins `G'` with memory `M` (`winsWithMemory_transfer`).

Both directions are instances of one simulation lemma (`winsWithMemory_of_sim`, Lemma 8 of the
note): a strategy with memory on the target arena is pulled back to the source arena by composing
its update with the edge map `f` and its choice with the edge map `g`; off the simulated positions
the choice is an arbitrary legal edge. Plays consistent with the pulled back strategy stay on
simulated positions, so those values are never consulted.
-/

set_option autoImplicit false

namespace BCMPK4

open BCMP

section Generic

variable {D Q Q' Λ : Type}

/-- The positions reachable from the initial position along edges of the arena. -/
inductive Reach (A : Arena D Q Λ) : Pos D Q → Prop
  /-- The initial position is reachable. -/
  | init : Reach A A.init
  /-- The target of an edge from a reachable position is reachable. -/
  | step {x : Pos D Q} {l : Λ} {d : D} {t : Q} :
      Reach A x → A.edge x l d t → Reach A (x.1 ++ [d], t)

theorem Reach.target {A : Arena D Q Λ} {e : A.Edge} (h : Reach A e.src) : Reach A e.target :=
  Reach.step h e.legal

/-- Edges are determined by source, label, direction and target. -/
theorem edge_ext {A : Arena D Q Λ} {e₁ e₂ : A.Edge} (hs : e₁.src = e₂.src)
    (hl : e₁.label = e₂.label) (hd : e₁.dir = e₂.dir) (ht : e₁.tgt = e₂.tgt) : e₁ = e₂ := by
  obtain ⟨s₁, l₁, d₁, t₁, h₁⟩ := e₁
  obtain ⟨s₂, l₂, d₂, t₂, h₂⟩ := e₂
  dsimp only at hs hl hd ht
  subst hs hl hd ht
  rfl

/-- Some legal edge from a position (every position has one, `Arena.total`). -/
noncomputable def anyEdge (A : Arena D Q Λ) (v : Pos D Q) : A.Edge :=
  ⟨v, (A.total v).choose, (A.total v).choose_spec.choose,
    (A.total v).choose_spec.choose_spec.choose, (A.total v).choose_spec.choose_spec.choose_spec⟩

@[simp] theorem anyEdge_src (A : Arena D Q Λ) (v : Pos D Q) : (anyEdge A v).src = v := rfl

/-- The pull-back of a strategy with memory on `A'` to `A` along a simulation: the update reads
the image `f e` of each edge, the choice at a simulated position `v` is `g` of the choice at
`pm v`, and an arbitrary legal edge elsewhere. -/
noncomputable def pullback {A : Arena D Q Λ} {A' : Arena D Q' Λ} {pl : Player} {M : Type}
    (P : Pos D Q → Prop) (pm : Pos D Q → Pos D Q')
    (f : A.Edge → A'.Edge) (g : A'.Edge → A.Edge)
    (hown : ∀ v, P v → A'.owner (pm v) = A.owner v)
    (hg : ∀ v, P v → ∀ e' : A'.Edge, e'.src = pm v → (g e').src = v ∧ f (g e') = e')
    (S' : MemStrategy A' pl M) : MemStrategy A pl M := by
  classical
  exact
    { init := S'.init
      update := fun m e => S'.update m (f e)
      choose := fun m v hv =>
        if hP : P v then g (S'.choose m (pm v) ((hown v hP).trans hv)) else anyEdge A v
      choose_src := fun m v hv => by
        by_cases hP : P v
        · rw [dif_pos hP]
          exact (hg v hP _ (S'.choose_src _ _ _)).1
        · rw [dif_neg hP]
          rfl }

theorem pullback_choose {A : Arena D Q Λ} {A' : Arena D Q' Λ} {pl : Player} {M : Type}
    (P : Pos D Q → Prop) (pm : Pos D Q → Pos D Q')
    (f : A.Edge → A'.Edge) (g : A'.Edge → A.Edge)
    (hown : ∀ v, P v → A'.owner (pm v) = A.owner v)
    (hg : ∀ v, P v → ∀ e' : A'.Edge, e'.src = pm v → (g e').src = v ∧ f (g e') = e')
    (S' : MemStrategy A' pl M) (m : M) (v : Pos D Q) (hv : A.owner v = pl) (hP : P v) :
    (pullback P pm f g hown hg S').choose m v hv =
      g (S'.choose m (pm v) ((hown v hP).trans hv)) := by
  unfold pullback
  exact dif_pos hP

/-- **Lemma 8 of the note (simulation lemma).** A strategy with memory `M` winning `G'` gives one
winning `G`, when the positions of `G` satisfying `P` (closed under edges, containing the initial
position) are simulated in `G'` through `pm`, `f`, `g`, and a play of `G` on `P` whose image is won
in `G'` is won in `G`. -/
theorem winsWithMemory_of_sim {G : Game D Q Λ} {G' : Game D Q' Λ} {pl : Player} {M : Type}
    (P : Pos D Q → Prop) (pm : Pos D Q → Pos D Q')
    (f : G.arena.Edge → G'.arena.Edge) (g : G'.arena.Edge → G.arena.Edge)
    (hinit : P G.arena.init) (hpm : pm G.arena.init = G'.arena.init)
    (hstep : ∀ e : G.arena.Edge, P e.src → P e.target)
    (hfsrc : ∀ e : G.arena.Edge, (f e).src = pm e.src)
    (hftgt : ∀ e : G.arena.Edge, P e.src → (f e).target = pm e.target)
    (hown : ∀ v, P v → G'.arena.owner (pm v) = G.arena.owner v)
    (hg : ∀ v, P v → ∀ e' : G'.arena.Edge, e'.src = pm v → (g e').src = v ∧ f (g e') = e')
    (hwin : ∀ π : ℕ → G.arena.Edge, (∀ n, P (π n).src) →
      G'.WonBy pl (fun n => f (π n)) → G.WonBy pl π) :
    WinsWithMemory G' pl M → WinsWithMemory G pl M := by
  rintro ⟨S', hS'⟩
  refine ⟨pullback P pm f g hown hg S', fun π hπ hc => ?_⟩
  have hP : ∀ n, P (π n).src := by
    intro n
    induction n with
    | zero => rw [hπ.1]; exact hinit
    | succ n ih => rw [hπ.2 n]; exact hstep _ ih
  have hπ' : G'.arena.IsPlay (fun n => f (π n)) := by
    refine ⟨?_, fun n => ?_⟩
    · rw [hfsrc, hπ.1, hpm]
    · rw [hfsrc, hπ.2 n, hftgt _ (hP n)]
  have hmem : ∀ n, (pullback P pm f g hown hg S').memory (G.arena.hist π n) =
      S'.memory (G'.arena.hist (fun n => f (π n)) n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [MemStrategy.memory_hist_succ G.arena _ π n,
        MemStrategy.memory_hist_succ G'.arena S' _ n, ih]
      rfl
  have hc' : S'.toStrategy.Consistent (fun n => f (π n)) := by
    intro n ho'
    have he' := hπ'.src_eq_endPos n
    have hsrc' : pm (π n).src = G'.arena.endPos (G'.arena.hist (fun n => f (π n)) n) := by
      rw [← he']
      exact (hfsrc _).symm
    have ho : G.arena.owner (π n).src = pl := by
      rw [← hown _ (hP n), hsrc']
      exact ho'
    have h1 := MemStrategy.eq_choose_of_consistent G.arena hπ hc n ho
    have h3 : f (π n) = S'.choose ((pullback P pm f g hown hg S').memory (G.arena.hist π n))
        (pm (π n).src) ((hown _ (hP n)).trans ho) := by
      conv_lhs => rw [h1]
      rw [pullback_choose P pm f g hown hg S' _ _ ho (hP n)]
      exact (hg _ (hP n) _ (S'.choose_src _ _ _)).2
    change f (π n) = S'.choose (S'.memory (G'.arena.hist (fun n => f (π n)) n))
      (G'.arena.endPos (G'.arena.hist (fun n => f (π n)) n)) ho'
    rw [h3, hmem n]
    exact S'.choose_congr G'.arena _ hsrc' _ _
  exact hwin π hP (hS' _ hπ' hc')

end Generic

section Prioritized

variable {D Q Q' : Type} {k : ℕ}

/-- Two infinite edge sequences with the same labels and directions, in games with the same sets
`W` and the same initial node, are won by Eve together. -/
theorem eveWins_congr (G : PrioritizedGame D Q k) (G' : PrioritizedGame D Q' k)
    (hW : G.W = G'.W) (hnode : G'.arena.init.1 = G.arena.init.1)
    (π : ℕ → G.arena.Edge) (π' : ℕ → G'.arena.Edge)
    (hl : ∀ n, (π' n).label = (π n).label) (hd : ∀ n, (π' n).dir = (π n).dir) :
    G'.eveWins π' ↔ G.eveWins π := by
  have hlab : (fun n => (π' n).label) = (fun n => (π n).label) := funext hl
  have hbr : G'.arena.branch π' = G.arena.branch π := by
    funext n
    simp only [Arena.branch, hnode, hd]
  simp only [PrioritizedGame.eveWins, hlab, hbr, hW]

theorem wonBy_congr (G : PrioritizedGame D Q k) (G' : PrioritizedGame D Q' k)
    (hW : G.W = G'.W) (hnode : G'.arena.init.1 = G.arena.init.1)
    (π : ℕ → G.arena.Edge) (π' : ℕ → G'.arena.Edge)
    (hl : ∀ n, (π' n).label = (π n).label) (hd : ∀ n, (π' n).dir = (π n).dir) (pl : Player) :
    G'.toGame.WonBy pl π' ↔ G.toGame.WonBy pl π := by
  cases pl
  · exact not_congr (eveWins_congr G G' hW hnode π π' hl hd)
  · exact eveWins_congr G G' hW hnode π π' hl hd

/-- The data and hypotheses of Theorem 9 of the note. -/
structure Transfer (G : PrioritizedGame D Q k) (G' : PrioritizedGame D Q' k) where
  /-- The state map. -/
  phi : Q → Q'
  /-- The recovery of a state of `G` from a position of `G'`. -/
  psi : Pos D Q' → Q
  hW : G.W = G'.W
  hinit : G'.arena.init = (G.arena.init.1, phi G.arena.init.2)
  hinitψ : psi G'.arena.init = G.arena.init.2
  hown : ∀ x, Reach G.arena x → G'.arena.owner (x.1, phi x.2) = G.arena.owner x
  hfwd : ∀ x l d t, Reach G.arena x → G.arena.edge x l d t →
    G'.arena.edge (x.1, phi x.2) l d (phi t) ∧ psi (x.1 ++ [d], phi t) = t
  hbwd : ∀ x l d t', Reach G.arena x → G'.arena.edge (x.1, phi x.2) l d t' →
    G.arena.edge x l d (psi (x.1 ++ [d], t')) ∧ phi (psi (x.1 ++ [d], t')) = t'

namespace Transfer

variable {G : PrioritizedGame D Q k} {G' : PrioritizedGame D Q' k} (T : Transfer G G')

/-- Positions of `G` to positions of `G'`. -/
def pmF (x : Pos D Q) : Pos D Q' := (x.1, T.phi x.2)

/-- Positions of `G'` to positions of `G`. -/
def pmB (v : Pos D Q') : Pos D Q := (v.1, T.psi v)

theorem psi_pmF {x : Pos D Q} (h : Reach G.arena x) : T.psi (T.pmF x) = x.2 := by
  induction h with
  | init =>
    have := T.hinitψ
    rw [T.hinit] at this
    exact this
  | step hx he _ => exact (T.hfwd _ _ _ _ hx he).2

theorem pmB_pmF {x : Pos D Q} (h : Reach G.arena x) : T.pmB (T.pmF x) = x := by
  obtain ⟨w, q⟩ := x
  simp only [pmB, T.psi_pmF h]
  rfl

/-- The positions of `G'` simulated by reachable positions of `G`. -/
def Good (v : Pos D Q') : Prop := Reach G.arena (T.pmB v) ∧ T.pmF (T.pmB v) = v

theorem bwd_legal (e' : G'.arena.Edge) (h : T.Good e'.src) :
    G.arena.edge (T.pmB e'.src) e'.label e'.dir (T.psi (e'.src.1 ++ [e'.dir], e'.tgt)) := by
  refine (T.hbwd (T.pmB e'.src) e'.label e'.dir e'.tgt h.1 ?_).1
  change G'.arena.edge (T.pmF (T.pmB e'.src)) e'.label e'.dir e'.tgt
  rw [h.2]
  exact e'.legal

open Classical in
/-- Edges of `G` to edges of `G'`. -/
noncomputable def fwd (e : G.arena.Edge) : G'.arena.Edge :=
  if h : Reach G.arena e.src then
    ⟨T.pmF e.src, e.label, e.dir, T.phi e.tgt, (T.hfwd _ _ _ _ h e.legal).1⟩
  else anyEdge _ (T.pmF e.src)

open Classical in
/-- Edges of `G'` to edges of `G`. -/
noncomputable def bwd (e' : G'.arena.Edge) : G.arena.Edge :=
  if h : T.Good e'.src then
    ⟨T.pmB e'.src, e'.label, e'.dir, T.psi (e'.src.1 ++ [e'.dir], e'.tgt), T.bwd_legal e' h⟩
  else anyEdge _ (T.pmB e'.src)

theorem fwd_src (e : G.arena.Edge) : (T.fwd e).src = T.pmF e.src := by
  unfold fwd
  split <;> rfl

theorem fwd_of_reach (e : G.arena.Edge) (h : Reach G.arena e.src) :
    T.fwd e = ⟨T.pmF e.src, e.label, e.dir, T.phi e.tgt, (T.hfwd _ _ _ _ h e.legal).1⟩ := by
  unfold fwd
  exact dif_pos h

theorem bwd_src (e' : G'.arena.Edge) : (T.bwd e').src = T.pmB e'.src := by
  unfold bwd
  split <;> rfl

theorem bwd_of_good (e' : G'.arena.Edge) (h : T.Good e'.src) :
    T.bwd e' =
      ⟨T.pmB e'.src, e'.label, e'.dir, T.psi (e'.src.1 ++ [e'.dir], e'.tgt), T.bwd_legal e' h⟩ := by
  unfold bwd
  exact dif_pos h

theorem pmB_init : T.pmB G'.arena.init = G.arena.init := by
  change (G'.arena.init.1, T.psi G'.arena.init) = _
  rw [T.hinitψ, T.hinit]

theorem good_init : T.Good G'.arena.init := by
  have hB := T.pmB_init
  refine ⟨hB ▸ Reach.init, ?_⟩
  rw [hB, T.hinit]
  rfl

theorem good_target (e' : G'.arena.Edge) (h : T.Good e'.src) : T.Good e'.target := by
  have hb := T.hbwd (T.pmB e'.src) e'.label e'.dir e'.tgt h.1 (by
    change G'.arena.edge (T.pmF (T.pmB e'.src)) e'.label e'.dir e'.tgt
    rw [h.2]
    exact e'.legal)
  refine ⟨Reach.step h.1 hb.1, ?_⟩
  simp only [pmF, pmB, Arena.Edge.target] at hb ⊢
  rw [hb.2]

theorem fwd_target (e : G.arena.Edge) (h : Reach G.arena e.src) :
    (T.fwd e).target = T.pmF e.target := by
  rw [T.fwd_of_reach e h]
  rfl

theorem bwd_target (e' : G'.arena.Edge) (h : T.Good e'.src) :
    (T.bwd e').target = T.pmB e'.target := by
  rw [T.bwd_of_good e' h]
  rfl

theorem fwd_label (e : G.arena.Edge) (h : Reach G.arena e.src) : (T.fwd e).label = e.label := by
  rw [T.fwd_of_reach e h]

theorem fwd_dir (e : G.arena.Edge) (h : Reach G.arena e.src) : (T.fwd e).dir = e.dir := by
  rw [T.fwd_of_reach e h]

theorem bwd_label (e' : G'.arena.Edge) (h : T.Good e'.src) : (T.bwd e').label = e'.label := by
  rw [T.bwd_of_good e' h]

theorem bwd_dir (e' : G'.arena.Edge) (h : T.Good e'.src) : (T.bwd e').dir = e'.dir := by
  rw [T.bwd_of_good e' h]

theorem bwd_tgt (e' : G'.arena.Edge) (h : T.Good e'.src) :
    (T.bwd e').tgt = T.psi (e'.src.1 ++ [e'.dir], e'.tgt) := by
  rw [T.bwd_of_good e' h]

theorem phi_bwd_tgt (e' : G'.arena.Edge) (h : T.Good e'.src) :
    T.phi (T.bwd e').tgt = e'.tgt := by
  rw [T.bwd_tgt e' h]
  exact (T.hbwd (T.pmB e'.src) e'.label e'.dir e'.tgt h.1 (by
    change G'.arena.edge (T.pmF (T.pmB e'.src)) e'.label e'.dir e'.tgt
    rw [h.2]
    exact e'.legal)).2

theorem owner_pmB (v : Pos D Q') (hv : T.Good v) : G.arena.owner (T.pmB v) = G'.arena.owner v := by
  have := T.hown (T.pmB v) hv.1
  change G'.arena.owner (T.pmF (T.pmB v)) = _ at this
  rw [hv.2] at this
  exact this.symm

/-- The inverse condition of the simulation `G → G'`. -/
theorem fwd_bwd (v : Pos D Q) (hv : Reach G.arena v) (e' : G'.arena.Edge) (he' : e'.src = T.pmF v) :
    (T.bwd e').src = v ∧ T.fwd (T.bwd e') = e' := by
  have hgood : T.Good e'.src := by
    rw [he']
    refine ⟨?_, ?_⟩
    · rw [T.pmB_pmF hv]; exact hv
    · rw [T.pmB_pmF hv]
  have hsrc : (T.bwd e').src = v := by rw [T.bwd_src, he', T.pmB_pmF hv]
  refine ⟨hsrc, ?_⟩
  have hr : Reach G.arena (T.bwd e').src := hsrc ▸ hv
  apply edge_ext
  · rw [T.fwd_src, T.bwd_src]
    exact hgood.2
  · rw [T.fwd_label _ hr, T.bwd_label _ hgood]
  · rw [T.fwd_dir _ hr, T.bwd_dir _ hgood]
  · rw [T.fwd_of_reach _ hr]
    exact T.phi_bwd_tgt e' hgood

/-- The inverse condition of the simulation `G' → G`. -/
theorem bwd_fwd (v : Pos D Q') (hv : T.Good v) (e : G.arena.Edge) (he : e.src = T.pmB v) :
    (T.fwd e).src = v ∧ T.bwd (T.fwd e) = e := by
  have hr : Reach G.arena e.src := he ▸ hv.1
  have hsrc : (T.fwd e).src = v := by rw [T.fwd_src, he, hv.2]
  refine ⟨hsrc, ?_⟩
  have hgood : T.Good (T.fwd e).src := hsrc ▸ hv
  apply edge_ext
  · rw [T.bwd_src, T.fwd_src, T.pmB_pmF hr]
  · rw [T.bwd_label _ hgood, T.fwd_label _ hr]
  · rw [T.bwd_dir _ hgood, T.fwd_dir _ hr]
  · rw [T.bwd_tgt _ hgood, T.fwd_of_reach e hr]
    exact (T.hfwd _ _ _ _ hr e.legal).2

theorem wonBy_fwd (pl : Player) (π : ℕ → G.arena.Edge) (hP : ∀ n, Reach G.arena (π n).src)
    (hw : G'.toGame.WonBy pl (fun n => T.fwd (π n))) : G.toGame.WonBy pl π :=
  (wonBy_congr G G' T.hW (by rw [T.hinit]) π (fun n => T.fwd (π n))
    (fun n => T.fwd_label _ (hP n)) (fun n => T.fwd_dir _ (hP n)) pl).mp hw

theorem wonBy_bwd (pl : Player) (π : ℕ → G'.arena.Edge) (hP : ∀ n, T.Good (π n).src)
    (hw : G.toGame.WonBy pl (fun n => T.bwd (π n))) : G'.toGame.WonBy pl π :=
  (wonBy_congr G' G T.hW.symm (by rw [T.hinit]) π (fun n => T.bwd (π n))
    (fun n => T.bwd_label _ (hP n)) (fun n => T.bwd_dir _ (hP n)) pl).mp hw

/-- Direction `G' → G`. -/
theorem wins_of_wins' (T : Transfer G G') (pl : Player) (M : Type) :
    WinsWithMemory G'.toGame pl M → WinsWithMemory G.toGame pl M :=
  winsWithMemory_of_sim (G := G.toGame) (G' := G'.toGame) (Reach G.arena) T.pmF T.fwd T.bwd
    Reach.init T.hinit.symm (fun _ h => Reach.target h) T.fwd_src T.fwd_target T.hown T.fwd_bwd
    (T.wonBy_fwd pl)

/-- Direction `G → G'`. -/
theorem wins'_of_wins (T : Transfer G G') (pl : Player) (M : Type) :
    WinsWithMemory G.toGame pl M → WinsWithMemory G'.toGame pl M :=
  winsWithMemory_of_sim (G := G'.toGame) (G' := G.toGame) T.Good T.pmB T.bwd T.fwd
    T.good_init T.pmB_init T.good_target T.bwd_src T.bwd_target T.owner_pmB T.bwd_fwd
    (T.wonBy_bwd pl)

end Transfer

/-- **Theorem 9 of the note.** Under the hypotheses of `Transfer` (stated on reachable positions
of `G`), for both players and every memory type `M`:
`WinsWithMemory G pl M ↔ WinsWithMemory G' pl M`. -/
theorem winsWithMemory_transfer {G : PrioritizedGame D Q k} {G' : PrioritizedGame D Q' k}
    (hW : G.W = G'.W) (φ : Q → Q') (ψ : Pos D Q' → Q)
    (hinit : G'.arena.init = (G.arena.init.1, φ G.arena.init.2))
    (hinitψ : ψ G'.arena.init = G.arena.init.2)
    (hown : ∀ x, Reach G.arena x → G'.arena.owner (x.1, φ x.2) = G.arena.owner x)
    (hfwd : ∀ x l d t, Reach G.arena x → G.arena.edge x l d t →
      G'.arena.edge (x.1, φ x.2) l d (φ t) ∧ ψ (x.1 ++ [d], φ t) = t)
    (hbwd : ∀ x l d t', Reach G.arena x → G'.arena.edge (x.1, φ x.2) l d t' →
      G.arena.edge x l d (ψ (x.1 ++ [d], t')) ∧ φ (ψ (x.1 ++ [d], t')) = t')
    (pl : Player) (M : Type) :
    WinsWithMemory G.toGame pl M ↔ WinsWithMemory G'.toGame pl M :=
  let T : Transfer G G' := ⟨φ, ψ, hW, hinit, hinitψ, hown, hfwd, hbwd⟩
  ⟨T.wins'_of_wins pl M, T.wins_of_wins' pl M⟩

end Prioritized

end BCMPK4

import BCMPK4.K5.BinPlays

/-!
# Proposition 10 of the accompanying note on the binary simulation: strategies with memory
move between `G` and `bin G` with the same memory type

* (⇒) `liftS S`: a strategy of `G` with memory `M` gives one of the binary game with memory `M`.
  The memory is updated only at the last binary edge of a block, by the edge of `G` the block
  encodes; at a position of the player inside a block, the choice is the next bit of the code of
  the direction chosen by `S` (`candEdge`).
* (⇐) `dropS S'`: a strategy of the binary game with memory `M` gives one of `G` with memory `M`.
  The update by an edge `e` of `G` is the composition of the updates of `S'` along the `b` binary
  edges of the block of `e` (`blockFold`); the choice at `v` follows `S'` through the block from
  `(encL v.1, v.2)` (`runCfg`) and reads the edge of `G` from its last binary edge.
* Plays consistent with the strategies correspond (`lift_consistent`, `drop_consistent`), so the
  player wins `G` with memory `M` iff the player wins the binary game with memory `M`
  (`winsWithMemory_bin_iff`).
-/

set_option autoImplicit false

namespace BCMPK5

open BCMP

/-- A play is consistent with a strategy with memory if it takes `σ(m_n, v_n)` at every step from
a position of the player. -/
theorem consistent_of_eq_choose {D Q Λ : Type} {A : Arena D Q Λ} {pl : Player} {M : Type}
    {S : MemStrategy A pl M} {π : ℕ → A.Edge} (hπ : A.IsPlay π)
    (h : ∀ n (ho : A.owner (π n).src = pl), π n = S.choose (S.memory (A.hist π n)) (π n).src ho) :
    S.toStrategy.Consistent π := by
  intro n ho
  have he := hπ.src_eq_endPos n
  rw [h n (by rw [he]; exact ho)]
  exact MemStrategy.choose_congr A S _ he _ _

/-- An edge of an arena from a position `v`, to fall back on. -/
noncomputable def fallbackEdge {D Q Λ : Type} (A : Arena D Q Λ) (v : Pos D Q) : A.Edge :=
  ⟨v, (A.total v).choose, (A.total v).choose_spec.choose,
    (A.total v).choose_spec.choose_spec.choose,
    (A.total v).choose_spec.choose_spec.choose_spec⟩

section Memory

variable {D Q : Type} {k b : ℕ} {G : PrioritizedGame D Q k} {K : BlockCode D b} {hk : 0 < k}
  {pl : Player} {M : Type}

variable (G K hk) in
/-- The memory of `S'` after the first `r` binary edges of the block of `e`, from `m`. -/
noncomputable def blockFold (S' : MemStrategy (binArena G K hk) pl M) (m : M) (e : G.arena.Edge) :
    ℕ → M
  | 0 => m
  | r + 1 => if h : r < b then S'.update (blockFold S' m e r) (binEdge G K hk e ⟨r, h⟩)
      else blockFold S' m e r

/-- Along `encPlay π`, the memory inside block `n` is `blockFold` from the memory at its start. -/
theorem memory_encPlay_block (S' : MemStrategy (binArena G K hk) pl M) (π : ℕ → G.arena.Edge)
    (n : ℕ) : ∀ r, r ≤ b →
      S'.memory ((binArena G K hk).hist (encPlay G K hk π) (b * n + r)) =
        blockFold G K hk S' (S'.memory ((binArena G K hk).hist (encPlay G K hk π) (b * n)))
          (π n) r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    rw [← Nat.add_assoc, MemStrategy.memory_hist_succ, ih (by omega)]
    have he := encPlay_block (K := K) (hk := hk) π n ⟨r, by omega⟩
    simp only at he
    rw [he]
    simp only [blockFold, dif_pos (show r < b by omega)]

/-! ## (⇐) From the binary game to `G` -/

variable (G K hk) in
/-- The choice of `S'` at `x` when the player owns `x`. -/
noncomputable def pick (S' : MemStrategy (binArena G K hk) pl M) (m : M) (x : Pos Bool Q) :
    (binArena G K hk).Edge := by
  classical
  exact if h : (binArena G K hk).owner x = pl then S'.choose m x h
    else fallbackEdge (binArena G K hk) x

theorem pick_src (S' : MemStrategy (binArena G K hk) pl M) (m : M) (x : Pos Bool Q) :
    (pick G K hk S' m x).src = x := by
  unfold pick
  split
  · exact S'.choose_src _ _ _
  · rfl

theorem pick_of_owner (S' : MemStrategy (binArena G K hk) pl M) (m : M) (x : Pos Bool Q)
    (h : (binArena G K hk).owner x = pl) : pick G K hk S' m x = S'.choose m x h := by
  unfold pick
  rw [dif_pos h]

variable (G K hk) in
/-- Following `S'` for `r` binary steps from memory `m` and position `x`. -/
noncomputable def runCfg (S' : MemStrategy (binArena G K hk) pl M) (m : M) (x : Pos Bool Q) :
    ℕ → M × Pos Bool Q
  | 0 => (m, x)
  | r + 1 =>
    (S'.update (runCfg S' m x r).1 (pick G K hk S' (runCfg S' m x r).1 (runCfg S' m x r).2),
      (pick G K hk S' (runCfg S' m x r).1 (runCfg S' m x r).2).target)

variable (G K hk) in
/-- The choice of `dropS S'` at `v`: follow `S'` through the block from `(encL v.1, v.2)` and read
the edge of `G` from the last binary edge. -/
noncomputable def dropChoose (S' : MemStrategy (binArena G K hk) pl M) (m : M) (v : Pos D Q) :
    G.arena.Edge := by
  classical
  exact
    if (toG G K hk (pick G K hk S' (runCfg G K hk S' m (K.encL v.1, v.2) (b - 1)).1
        (runCfg G K hk S' m (K.encL v.1, v.2) (b - 1)).2)).src = v then
      toG G K hk (pick G K hk S' (runCfg G K hk S' m (K.encL v.1, v.2) (b - 1)).1
        (runCfg G K hk S' m (K.encL v.1, v.2) (b - 1)).2)
    else fallbackG G v

theorem dropChoose_src (S' : MemStrategy (binArena G K hk) pl M) (m : M) (v : Pos D Q) :
    (dropChoose G K hk S' m v).src = v := by
  unfold dropChoose
  split
  · assumption
  · rfl

variable (G K hk) in
/-- (⇐) The strategy of `G` with memory `M` given by a strategy of the binary game with memory
`M`. -/
noncomputable def dropS (S' : MemStrategy (binArena G K hk) pl M) : MemStrategy G.arena pl M where
  init := S'.init
  update m e := blockFold G K hk S' m e b
  choose m v _ := dropChoose G K hk S' m v
  choose_src m v _ := dropChoose_src S' m v

theorem memory_drop (S' : MemStrategy (binArena G K hk) pl M) (π : ℕ → G.arena.Edge) :
    ∀ n, S'.memory ((binArena G K hk).hist (encPlay G K hk π) (b * n)) =
      (dropS G K hk S').memory (G.arena.hist π n)
  | 0 => by rw [Nat.mul_zero]; rfl
  | n + 1 => by
    rw [Nat.mul_succ, memory_encPlay_block S' π n b le_rfl, memory_drop S' π n,
      MemStrategy.memory_hist_succ]
    rfl

/-- (⇐) If `π` is consistent with `dropS S'`, then `encPlay π` is consistent with `S'`. -/
theorem drop_consistent (S' : MemStrategy (binArena G K hk) pl M) {π : ℕ → G.arena.Edge}
    (hπ : G.arena.IsPlay π) (hc : (dropS G K hk S').toStrategy.Consistent π) :
    S'.toStrategy.Consistent (encPlay G K hk π) := by
  apply consistent_of_eq_choose (encPlay_isPlay hπ)
  refine forall_block K.pos fun n r => ?_
  intro ho
  have heq := encPlay_block (K := K) (hk := hk) π n r
  have ho' : G.arena.owner (K.decU (binEdge G K hk (π n) r).src.1,
      (binEdge G K hk (π n) r).src.2) = pl := by
    rw [← heq]
    exact ho
  rw [MemStrategy.choose_congr _ S' _ (congrArg Arena.Edge.src heq) ho ho']
  conv_lhs => rw [heq]
  rw [memory_encPlay_block S' π n r r.isLt.le, memory_drop S' π n]
  set m := (dropS G K hk S').memory (G.arena.hist π n) with hm
  have hoG : G.arena.owner (π n).src = pl := by
    rw [decU_binEdge] at ho'
    exact ho'
  have hpn := MemStrategy.eq_choose_of_consistent G.arena hπ hc n hoG
  rw [← hm] at hpn
  -- the run of `S'` through the block
  let x0 : Pos Bool Q := (K.encL (π n).src.1, (π n).src.2)
  let f : ℕ → (binArena G K hk).Edge := fun r =>
    pick G K hk S' (runCfg G K hk S' m x0 r).1 (runCfg G K hk S' m x0 r).2
  have hf : ∀ r, f r = pick G K hk S' (runCfg G K hk S' m x0 r).1 (runCfg G K hk S' m x0 r).2 :=
    fun _ => rfl
  have hblk := block f (π n).src.1 (π n).src.2 (by rw [hf, pick_src]; rfl)
    (fun r _ => by rw [hf, pick_src, hf]; rfl)
  have hpn' : π n = toG G K hk (f (b - 1)) := by
    rw [hpn]
    change dropChoose G K hk S' m (π n).src = _
    unfold dropChoose
    exact if_pos hblk.1
  have hfr : ∀ r : Fin b, f r = binEdge G K hk (π n) r := by
    intro r
    rw [hblk.2 r, ← hpn']
  have hrun : ∀ r (hr : r < b), (runCfg G K hk S' m x0 r).1 = blockFold G K hk S' m (π n) r ∧
      (runCfg G K hk S' m x0 r).2 = (binEdge G K hk (π n) ⟨r, hr⟩).src := by
    intro r
    induction r with
    | zero => intro hr; exact ⟨rfl, (binEdge_src_zero _).symm⟩
    | succ r ih =>
      intro hr
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hfr' := hfr ⟨r, by omega⟩
      simp only at hfr'
      have hstep : runCfg G K hk S' m x0 (r + 1) =
          (S'.update (runCfg G K hk S' m x0 r).1 (f r), (f r).target) := rfl
      rw [hstep, hfr', ih1]
      refine ⟨?_, binEdge_target_inter _ _ hr⟩
      simp only [blockFold, dif_pos (show r < b by omega)]
  obtain ⟨hr1, hr2⟩ := hrun r r.isLt
  have hown : G.arena.owner (K.decU (runCfg G K hk S' m x0 r).2.1,
      (runCfg G K hk S' m x0 r).2.2) = pl := by
    rw [hr2]
    exact ho'
  refine (hfr r).symm.trans ?_
  rw [hf, pick_of_owner S' _ _ hown, MemStrategy.choose_congr _ S' _ hr2 hown ho', hr1]

/-! ## (⇒) From `G` to the binary game -/

variable (K hk) in
/-- The label of the binary edge that follows the edge `e` of `G` from `x`. -/
noncomputable def candLab (x : Pos Bool Q) (e : G.arena.Edge) : Fin k :=
  if (K.partOf x.1).length + 1 < b then ⟨0, hk⟩ else e.label

variable (K) in
/-- The bit of the binary edge that follows the edge `e` of `G` from `x`. -/
noncomputable def candBit (x : Pos Bool Q) (e : G.arena.Edge) : Bool :=
  (K.codeL e.dir).getD (K.partOf x.1).length false

variable (K) in
/-- The target state of the binary edge that follows the edge `e` of `G` from `x`. -/
noncomputable def candTgt (x : Pos Bool Q) (e : G.arena.Edge) : Q :=
  if (K.partOf x.1).length + 1 < b then x.2 else e.tgt

variable (G K hk) in
/-- The binary edge that follows the edge `e` of `G` from `x`: the next bit of the code of its
direction, label `0` and the same state inside the block, the label and the target of `e` at the
end of the block. -/
noncomputable def candEdge (x : Pos Bool Q) (e : G.arena.Edge) : (binArena G K hk).Edge := by
  classical
  exact if hm : BinMain G K hk x (candLab K hk x e) (candBit K x e) (candTgt K x e) then
    ⟨x, candLab K hk x e, candBit K x e, candTgt K x e, Or.inl hm⟩
  else fallbackEdge (binArena G K hk) x

theorem candEdge_src (x : Pos Bool Q) (e : G.arena.Edge) : (candEdge G K hk x e).src = x := by
  unfold candEdge
  split <;> rfl

theorem candEdge_of (x : Pos Bool Q) (e : G.arena.Edge)
    (hm : BinMain G K hk x (candLab K hk x e) (candBit K x e) (candTgt K x e)) :
    (candEdge G K hk x e).label = candLab K hk x e ∧ (candEdge G K hk x e).dir = candBit K x e ∧
      (candEdge G K hk x e).tgt = candTgt K x e := by
  unfold candEdge
  rw [dif_pos hm]
  exact ⟨rfl, rfl, rfl⟩

variable (G K hk) in
/-- The memory update of `liftS S`: the update of `S` by the edge of `G` at the last binary edge
of a block, the identity otherwise. -/
noncomputable def liftUpdate (S : MemStrategy G.arena pl M) (m : M) (e' : (binArena G K hk).Edge) :
    M := by
  classical
  exact if IsLast G K hk e' then S.update m (toG G K hk e') else m

variable (G K hk) in
/-- (⇒) The strategy of the binary game with memory `M` given by a strategy of `G` with memory
`M`. -/
noncomputable def liftS (S : MemStrategy G.arena pl M) : MemStrategy (binArena G K hk) pl M where
  init := S.init
  update := liftUpdate G K hk S
  choose m x h := candEdge G K hk x (S.choose m (K.decU x.1, x.2) h)
  choose_src _ x _ := candEdge_src x _

theorem blockFold_lift (S : MemStrategy G.arena pl M) (m : M) (e : G.arena.Edge) :
    ∀ r, r ≤ b → blockFold G K hk (liftS G K hk S) m e r = if r = b then S.update m e else m := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [if_neg (Nat.ne_of_lt K.pos)]
    rfl
  | succ r ih =>
    intro hr
    simp only [blockFold, dif_pos (show r < b by omega)]
    rw [ih (by omega), if_neg (by omega)]
    change liftUpdate G K hk S m (binEdge G K hk e ⟨r, by omega⟩) = _
    unfold liftUpdate
    by_cases hrb : r + 1 = b
    · rw [if_pos (isLast_binEdge e ⟨r, by omega⟩ hrb), toG_binEdge_last e ⟨r, by omega⟩ hrb,
        if_pos hrb]
    · rw [if_neg (not_isLast_binEdge e ⟨r, by omega⟩ (by simp only; omega)), if_neg hrb]

theorem memory_lift (S : MemStrategy G.arena pl M) (π : ℕ → G.arena.Edge) :
    ∀ n, (liftS G K hk S).memory ((binArena G K hk).hist (encPlay G K hk π) (b * n)) =
      S.memory (G.arena.hist π n)
  | 0 => by rw [Nat.mul_zero]; rfl
  | n + 1 => by
    rw [Nat.mul_succ, memory_encPlay_block _ π n b le_rfl, memory_lift S π n,
      blockFold_lift S _ _ b le_rfl, if_pos rfl, MemStrategy.memory_hist_succ]

/-- The binary edge that follows `e` from a position of the block of `E` is proper while the bits
of `E` read so far agree with the code of the direction of `e`. -/
theorem cand_main (E e : G.arena.Edge) (r : Fin b) (hsrc : e.src = E.src)
    (htake : (K.codeL E.dir).take r = (K.codeL e.dir).take r) :
    BinMain G K hk (binEdge G K hk E r).src (candLab K hk (binEdge G K hk E r).src e)
      (candBit K (binEdge G K hk E r).src e) (candTgt K (binEdge G K hk E r).src e) := by
  have hlen := K.length_take_codeL E.dir r.isLt.le
  rw [candLab, candBit, candTgt, partOf_binEdge, hlen]
  change BinMain G K hk (K.encL E.src.1 ++ (K.codeL E.dir).take r, E.src.2) _ _ _
  rw [binMain_iff (by rw [hlen]; exact r.isLt), hlen]
  refine ⟨e.dir, ?_, e.label, e.tgt, ?_, ?_⟩
  · rw [htake, K.getD_codeL, K.take_succ_codeL]
    exact List.take_prefix _ _
  · have := e.legal
    rw [hsrc] at this
    exact this
  · split_ifs <;> exact ⟨rfl, rfl⟩

/-- (⇒) If `encPlay π` is consistent with `liftS S`, then `π` is consistent with `S`. -/
theorem lift_consistent (S : MemStrategy G.arena pl M) {π : ℕ → G.arena.Edge}
    (hπ : G.arena.IsPlay π) (hc : (liftS G K hk S).toStrategy.Consistent (encPlay G K hk π)) :
    S.toStrategy.Consistent π := by
  apply consistent_of_eq_choose hπ
  intro n ho
  have hπ' := encPlay_isPlay (K := K) (hk := hk) hπ
  set m := S.memory (G.arena.hist π n) with hm
  set e := S.choose m (π n).src ho with he
  have hesrc : e.src = (π n).src := S.choose_src _ _ _
  have hoB : ∀ r : Fin b, (binArena G K hk).owner (binEdge G K hk (π n) r).src = pl := by
    intro r
    change G.arena.owner (K.decU (binEdge G K hk (π n) r).src.1,
      (binEdge G K hk (π n) r).src.2) = pl
    rw [decU_binEdge]
    exact ho
  have hstep : ∀ r : Fin b,
      binEdge G K hk (π n) r = candEdge G K hk (binEdge G K hk (π n) r).src e := by
    intro r
    have ho_t : (binArena G K hk).owner (encPlay G K hk π (b * n + r)).src = pl := by
      rw [encPlay_block]
      exact hoB r
    have h1 := MemStrategy.eq_choose_of_consistent _ hπ' hc (b * n + r) ho_t
    have h2 := MemStrategy.choose_congr _ (liftS G K hk S)
      ((liftS G K hk S).memory ((binArena G K hk).hist (encPlay G K hk π) (b * n + r)))
      (congrArg Arena.Edge.src (encPlay_block π n r)) ho_t (hoB r)
    have h3 := h1.trans h2
    rw [encPlay_block, memory_encPlay_block _ π n r r.isLt.le, memory_lift S π n,
      blockFold_lift S _ _ r r.isLt.le, if_neg (Nat.ne_of_lt r.isLt)] at h3
    refine h3.trans ?_
    change candEdge G K hk _ (S.choose m (K.decU (binEdge G K hk (π n) r).src.1,
      (binEdge G K hk (π n) r).src.2) (hoB r)) = _
    have hv : (K.decU (binEdge G K hk (π n) r).src.1, (binEdge G K hk (π n) r).src.2) =
        (π n).src := Prod.ext (decU_binEdge _ _) rfl
    congr 1
    exact MemStrategy.choose_congr _ S m hv _ _
  have htake : ∀ r, r ≤ b → (K.codeL (π n).dir).take r = (K.codeL e.dir).take r := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have ih' := ih (by omega)
      have hfields := candEdge_of _ _ (cand_main (hk := hk) (π n) e ⟨r, by omega⟩ hesrc ih')
      have hd := congrArg Arena.Edge.dir (hstep ⟨r, by omega⟩)
      rw [hfields.2.1, candBit, partOf_binEdge, K.length_take_codeL _ (by omega)] at hd
      have g := K.getD_codeL e.dir ⟨r, by omega⟩
      have t1 := K.take_succ_codeL (π n).dir ⟨r, by omega⟩
      have t2 := K.take_succ_codeL e.dir ⟨r, by omega⟩
      simp only at g t1 t2
      rw [g] at hd
      rw [← t1, ← t2, ih']
      congr 2
  have hcode : K.codeL (π n).dir = K.codeL e.dir := by
    have := htake b le_rfl
    rwa [List.take_of_length_le (K.length_codeL _).le,
      List.take_of_length_le (K.length_codeL _).le] at this
  have hdir : (π n).dir = e.dir := K.codeL_inj hcode
  have := K.pos
  have hrl : b - 1 < b := by omega
  have hfields := candEdge_of _ _ (cand_main (hk := hk) (π n) e ⟨b - 1, hrl⟩ hesrc
    (by rw [hcode]))
  have hlast := hstep ⟨b - 1, hrl⟩
  have hl := congrArg Arena.Edge.label hlast
  have ht := congrArg Arena.Edge.tgt hlast
  have hn : ¬ (b - 1 + 1 < b) := by omega
  rw [hfields.1, candLab, partOf_binEdge, K.length_take_codeL (π n).dir (r := b - 1) (by omega)]
    at hl
  rw [hfields.2.2, candTgt, partOf_binEdge, K.length_take_codeL (π n).dir (r := b - 1) (by omega)]
    at ht
  simp only [binEdge, if_neg hn] at hl ht
  exact edge_ext hesrc.symm hl hdir ht

/-- **Proposition 10 (3) of the accompanying note on the binary simulation.** For both players
and every memory type, the player wins `G` with memory `M` iff the player wins the binary game
with memory `M`. -/
theorem winsWithMemory_bin_iff (pl : Player) (M : Type) :
    WinsWithMemory G.toGame pl M ↔ WinsWithMemory (binGame G K hk).toGame pl M := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨liftS G K hk S, fun π' hπ' hc => ?_⟩
    obtain ⟨π, hπ, rfl⟩ := exists_play_of_binPlay hπ'
    exact (wonBy_encPlay π pl).mpr (hS π hπ (lift_consistent S hπ hc))
  · rintro ⟨S', hS'⟩
    refine ⟨dropS G K hk S', fun π hπ hc => ?_⟩
    exact (wonBy_encPlay π pl).mp (hS' _ (encPlay_isPlay hπ) (drop_consistent S' hπ hc))

end Memory

end BCMPK5

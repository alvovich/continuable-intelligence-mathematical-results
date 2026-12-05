import BCMPK7.K5.Code
import BCMPK7.K2.Plays

/-!
# The binary arena `bin G` and the block lemma

For a prioritized game `G` on `D^* × Q` with `k ≥ 1` priorities and a block code `K` of `D` by
words of length `b`, the arena `binArena G K hk` on `2^* × Q` (Section 5.3, p. 28):

* a position `(w, q)` with `w = encL u ++ P`, `|P| < b`, stands for the position `(u, q)` of `G`
  in the middle of a block whose first `|P|` bits are `P`; its owner is the owner of `(u, q)`;
* an intermediate binary edge (offset `|P| + 1 < b`) has label `0` (priority 1), keeps the state
  `q`, and is allowed only if `P ++ [bit]` is a prefix of the code of a direction `d` with an
  edge of `G` from `(u, q)`;
* the last binary edge of a block (offset `|P| + 1 = b`) completes the code of `d`, carries the
  label of an edge `(u, q) —l→ (u ++ [d], p)` of `G` and enters `p`;
* a position with no such edge (not reached by any play) has one dummy edge with label `0`.

The block lemma: a sequence of `b` binary edges, each starting where the previous one ends, from
the start `(encL u, q)` of a block, is the block `binEdge e` of the edge `e` of `G` read from its
last binary edge.
-/

set_option autoImplicit false

namespace BCMPK5

open BCMP

theorem edge_ext {D Q Λ : Type} {A : Arena D Q Λ} {e e' : A.Edge} (h1 : e.src = e'.src)
    (h2 : e.label = e'.label) (h3 : e.dir = e'.dir) (h4 : e.tgt = e'.tgt) : e = e' := by
  obtain ⟨s, l, d, t, h⟩ := e
  obtain ⟨s', l', d', t', h'⟩ := e'
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem prefix_concat_getElem {P L : List Bool} (h : P <+: L) (hl : P.length < L.length) :
    P ++ [L[P.length]] <+: L := by
  have hP : L.take P.length = P := (List.prefix_iff_eq_take.mp h).symm
  have := List.take_prefix (P.length + 1) L
  rwa [List.take_succ_eq_append_getElem hl, hP] at this

section Arena

variable {D Q : Type} {k b : ℕ} (G : PrioritizedGame D Q k) (K : BlockCode D b) (hk : 0 < k)

/-- The proper binary edges from `x`: with `x.1 = encL u ++ P` (`u = decU x.1`,
`P = partOf x.1`), the bit extends `P` to a prefix of the code of a direction `d` available at
`(u, x.2)`; inside a block the label is `0` and the state is kept, the last bit carries the label
and the target state of an edge of `G` in direction `d`. -/
def BinMain (x : Pos Bool Q) (l : Fin k) (bit : Bool) (p : Q) : Prop :=
  K.encL (K.decU x.1) ++ K.partOf x.1 = x.1 ∧
    ∃ d, K.partOf x.1 ++ [bit] <+: K.codeL d ∧ ∃ l0 p0, G.arena.edge (K.decU x.1, x.2) l0 d p0 ∧
      if (K.partOf x.1).length + 1 < b then l = ⟨0, hk⟩ ∧ p = x.2 else l = l0 ∧ p = p0

/-- The binary arena: the proper edges, and a dummy edge with label `0` at positions without a
proper edge. The owner of `x` is the owner of the decoded position `(decU x.1, x.2)`; the initial
position is the code of the initial position of `G`. -/
noncomputable def binArena : Arena Bool Q (Fin k) where
  edge x l bit p := BinMain G K hk x l bit p ∨
    ((¬ ∃ l' bit' p', BinMain G K hk x l' bit' p') ∧ l = ⟨0, hk⟩ ∧ bit = false ∧ p = x.2)
  owner x := G.arena.owner (K.decU x.1, x.2)
  init := (K.encL G.arena.init.1, G.arena.init.2)
  total x := by
    by_cases h : ∃ l bit p, BinMain G K hk x l bit p
    · obtain ⟨l, bit, p, h⟩ := h
      exact ⟨l, bit, p, Or.inl h⟩
    · exact ⟨⟨0, hk⟩, false, x.2, Or.inr ⟨h, rfl, rfl, rfl⟩⟩

/-- The binary game: the binary arena, and the winning sets pulled back along the decoding of
branches. -/
noncomputable def binGame : PrioritizedGame Bool Q k where
  arena := binArena G K hk
  W i := decB K.c K.d0 ⁻¹' G.W i

/-- Positions reached by plays of the binary arena: `x.1 = encL u ++ P` with `P` a proper prefix
of the code of a direction available at `(u, x.2)`. -/
def Inv (x : Pos Bool Q) : Prop :=
  ∃ u P d, x.1 = K.encL u ++ P ∧ P.length < b ∧ P <+: K.codeL d ∧
    ∃ l p, G.arena.edge (u, x.2) l d p

/-- An edge of `G` to fall back on at a position `v`. -/
noncomputable def fallbackG (v : Pos D Q) : G.arena.Edge :=
  ⟨v, (G.arena.total v).choose, (G.arena.total v).choose_spec.choose,
    (G.arena.total v).choose_spec.choose_spec.choose,
    (G.arena.total v).choose_spec.choose_spec.choose_spec⟩

theorem fallbackG_src (v : Pos D Q) : (fallbackG G v).src = v := rfl

variable {G K hk}

theorem binMain_iff {u : List D} {P : List Bool} (hP : P.length < b) {q : Q} {l : Fin k}
    {bit : Bool} {p : Q} :
    BinMain G K hk (K.encL u ++ P, q) l bit p ↔
      ∃ d, P ++ [bit] <+: K.codeL d ∧ ∃ l0 p0, G.arena.edge (u, q) l0 d p0 ∧
        if P.length + 1 < b then l = ⟨0, hk⟩ ∧ p = q else l = l0 ∧ p = p0 := by
  simp only [BinMain, K.decU_encL_append u P hP, K.partOf_encL_append u P hP, true_and]

theorem inv_start (u : List D) (q : Q) : Inv G K (K.encL u, q) := by
  obtain ⟨l, d, p, h⟩ := G.arena.total (u, q)
  exact ⟨u, [], d, (List.append_nil _).symm, K.pos, List.nil_prefix, l, p, h⟩

theorem exists_main {x : Pos Bool Q} (hx : Inv G K x) : ∃ l bit p, BinMain G K hk x l bit p := by
  obtain ⟨w, q⟩ := x
  obtain ⟨u, P, d, hw, hP, hpre, l, p, he⟩ := hx
  simp only at hw
  subst hw
  have hlen : P.length < (K.codeL d).length := by rw [K.length_codeL]; exact hP
  refine ⟨if P.length + 1 < b then ⟨0, hk⟩ else l, (K.codeL d)[P.length],
    if P.length + 1 < b then q else p, ?_⟩
  rw [binMain_iff hP]
  refine ⟨d, prefix_concat_getElem hpre hlen, l, p, he, ?_⟩
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- At a reached position every edge is proper. -/
theorem legal_main {x : Pos Bool Q} (hx : Inv G K x) {l : Fin k} {bit : Bool} {p : Q}
    (h : (binArena G K hk).edge x l bit p) : BinMain G K hk x l bit p :=
  h.resolve_right fun h' => h'.1 (exists_main hx)

theorem step_inter {u : List D} {P : List Bool} {q : Q} {l : Fin k} {bit : Bool} {p : Q}
    (hP : P.length + 1 < b) (h : BinMain G K hk (K.encL u ++ P, q) l bit p) :
    l = ⟨0, hk⟩ ∧ p = q ∧ Inv G K (K.encL u ++ (P ++ [bit]), q) := by
  obtain ⟨d, hpre, l0, p0, he, hif⟩ := (binMain_iff (by omega)).mp h
  rw [if_pos hP] at hif
  exact ⟨hif.1, hif.2, u, P ++ [bit], d, rfl, by simp; omega, hpre, l0, p0, he⟩

theorem binEdge_main (e : G.arena.Edge) (r : Fin b) :
    BinMain G K hk (K.encL e.src.1 ++ (K.codeL e.dir).take r, e.src.2)
      (if (r : ℕ) + 1 < b then ⟨0, hk⟩ else e.label) (K.c e.dir r)
      (if (r : ℕ) + 1 < b then e.src.2 else e.tgt) := by
  have hlen := K.length_take_codeL e.dir r.isLt.le
  rw [binMain_iff (by rw [hlen]; exact r.isLt)]
  refine ⟨e.dir, ?_, e.label, e.tgt, e.legal, ?_⟩
  · rw [K.take_succ_codeL]
    exact List.take_prefix _ _
  · rw [hlen]
    split_ifs <;> exact ⟨rfl, rfl⟩

variable (G K hk) in
/-- Binary edge number `r` of the block of an edge `e` of `G`. -/
noncomputable def binEdge (e : G.arena.Edge) (r : Fin b) : (binArena G K hk).Edge where
  src := (K.encL e.src.1 ++ (K.codeL e.dir).take r, e.src.2)
  label := if (r : ℕ) + 1 < b then ⟨0, hk⟩ else e.label
  dir := K.c e.dir r
  tgt := if (r : ℕ) + 1 < b then e.src.2 else e.tgt
  legal := Or.inl (binEdge_main e r)

theorem binEdge_src_zero (e : G.arena.Edge) :
    (binEdge G K hk e ⟨0, K.pos⟩).src = (K.encL e.src.1, e.src.2) := by
  simp [binEdge]

theorem binEdge_target_inter (e : G.arena.Edge) (r : Fin b) (hr : (r : ℕ) + 1 < b) :
    (binEdge G K hk e r).target = (binEdge G K hk e ⟨r + 1, hr⟩).src := by
  simp only [Arena.Edge.target, binEdge, if_pos hr, List.append_assoc, K.take_succ_codeL]

theorem binEdge_target_last (e : G.arena.Edge) (r : Fin b) (hr : (r : ℕ) + 1 = b) :
    (binEdge G K hk e r).target = (K.encL e.target.1, e.target.2) := by
  simp only [Arena.Edge.target, binEdge, List.append_assoc, K.take_succ_codeL, hr,
    Nat.lt_irrefl, if_false]
  rw [List.take_of_length_le (K.length_codeL _).le, K.encL_append_single]

theorem decU_binEdge (e : G.arena.Edge) (r : Fin b) :
    K.decU (binEdge G K hk e r).src.1 = e.src.1 :=
  K.decU_encL_append _ _ (by rw [K.length_take_codeL _ r.isLt.le]; exact r.isLt)

theorem partOf_binEdge (e : G.arena.Edge) (r : Fin b) :
    K.partOf (binEdge G K hk e r).src.1 = (K.codeL e.dir).take r :=
  K.partOf_encL_append _ _ (by rw [K.length_take_codeL _ r.isLt.le]; exact r.isLt)

/-! ## The last edge of a block and the edge of `G` it determines -/

variable (G K hk) in
/-- A proper binary edge that completes a block. -/
def IsLast (e' : (binArena G K hk).Edge) : Prop :=
  BinMain G K hk e'.src e'.label e'.dir e'.tgt ∧ (K.partOf e'.src.1).length + 1 = b

theorem isLast_spec {e' : (binArena G K hk).Edge} (h : IsLast G K hk e') :
    ∃ d, K.partOf e'.src.1 ++ [e'.dir] = K.codeL d ∧
      G.arena.edge (K.decU e'.src.1, e'.src.2) e'.label d e'.tgt := by
  obtain ⟨⟨-, d, hpre, l0, p0, he, hif⟩, hlast⟩ := h
  rw [if_neg (by omega)] at hif
  refine ⟨d, hpre.eq_of_length (by simp [K.length_codeL]; omega), ?_⟩
  rw [hif.1, hif.2]
  exact he

variable (G K hk) in
/-- The edge of `G` read from a binary edge: for the last edge of a block, the edge of `G` whose
code the block completes; otherwise an edge of `G` at the decoded position. -/
noncomputable def toG (e' : (binArena G K hk).Edge) : G.arena.Edge := by
  classical
  exact if h : IsLast G K hk e' then
    ⟨(K.decU e'.src.1, e'.src.2), e'.label, (isLast_spec h).choose, e'.tgt,
      (isLast_spec h).choose_spec.2⟩
  else fallbackG G (K.decU e'.src.1, e'.src.2)

theorem toG_src (e' : (binArena G K hk).Edge) :
    (toG G K hk e').src = (K.decU e'.src.1, e'.src.2) := by
  unfold toG
  split <;> rfl

theorem toG_of_isLast {e' : (binArena G K hk).Edge} (h : IsLast G K hk e') :
    (toG G K hk e').label = e'.label ∧ (toG G K hk e').tgt = e'.tgt ∧
      K.codeL (toG G K hk e').dir = K.partOf e'.src.1 ++ [e'.dir] := by
  unfold toG
  rw [dif_pos h]
  exact ⟨rfl, rfl, (isLast_spec h).choose_spec.1.symm⟩

theorem isLast_binEdge (e : G.arena.Edge) (r : Fin b) (hr : (r : ℕ) + 1 = b) :
    IsLast G K hk (binEdge G K hk e r) := by
  refine ⟨binEdge_main e r, ?_⟩
  rw [partOf_binEdge, K.length_take_codeL _ r.isLt.le, hr]

theorem not_isLast_binEdge (e : G.arena.Edge) (r : Fin b) (hr : (r : ℕ) + 1 < b) :
    ¬ IsLast G K hk (binEdge G K hk e r) := by
  intro h
  have := h.2
  rw [partOf_binEdge, K.length_take_codeL _ r.isLt.le] at this
  omega

/-- The last binary edge of the block of `e` gives back `e`. -/
theorem toG_binEdge_last (e : G.arena.Edge) (r : Fin b) (hr : (r : ℕ) + 1 = b) :
    toG G K hk (binEdge G K hk e r) = e := by
  obtain ⟨h1, h2, h3⟩ := toG_of_isLast (isLast_binEdge (hk := hk) e r hr)
  have hn : ¬ ((r : ℕ) + 1 < b) := by omega
  apply edge_ext
  · rw [toG_src, decU_binEdge]
    rfl
  · rw [h1]
    simp [binEdge, hn]
  · apply K.codeL_inj
    rw [h3, partOf_binEdge]
    change (K.codeL e.dir).take r ++ [K.c e.dir r] = K.codeL e.dir
    rw [K.take_succ_codeL, hr, List.take_of_length_le (K.length_codeL _).le]
  · rw [h2]
    simp [binEdge, hn]

/-! ## The block lemma -/

/-- **Block lemma.** `b` binary edges `f 0, …, f (b-1)`, each starting where the previous one
ends, from the start `(encL u, q)` of a block, are the block of the edge `toG (f (b - 1))` of
`G`, and that edge starts at `(u, q)`. -/
theorem block (f : ℕ → (binArena G K hk).Edge) (u : List D) (q : Q)
    (h0 : (f 0).src = (K.encL u, q))
    (hs : ∀ r, r + 1 < b → (f (r + 1)).src = (f r).target) :
    (toG G K hk (f (b - 1))).src = (u, q) ∧
      ∀ r : Fin b, f r = binEdge G K hk (toG G K hk (f (b - 1))) r := by
  set bits : List Bool := List.ofFn (fun j : Fin b => (f j).dir) with hbits
  have hlenb : bits.length = b := List.length_ofFn
  have hbit : ∀ (r : ℕ) (hr : r < bits.length), bits[r] = (f r).dir := by
    intro r hr
    simp [hbits]
  have claim : ∀ r, r < b →
      (f r).src = (K.encL u ++ bits.take r, q) ∧ Inv G K (K.encL u ++ bits.take r, q) := by
    intro r
    induction r with
    | zero =>
      intro _
      simpa [h0] using inv_start (G := G) (K := K) u q
    | succ r ih =>
      intro hr
      obtain ⟨hsrc, hinv⟩ := ih (by omega)
      have hlen : (bits.take r).length = r := by rw [List.length_take, hlenb]; omega
      have hl := (f r).legal
      rw [hsrc] at hl
      obtain ⟨-, htgt, hinv'⟩ := step_inter (by rw [hlen]; exact hr) (legal_main hinv hl)
      have htake : bits.take r ++ [(f r).dir] = bits.take (r + 1) := by
        rw [List.take_succ_eq_append_getElem (by omega), hbit]
      rw [htake] at hinv'
      refine ⟨?_, hinv'⟩
      rw [hs r hr]
      simp only [Arena.Edge.target, hsrc, htgt, List.append_assoc, htake]
  have inter : ∀ r, r + 1 < b → (f r).label = ⟨0, hk⟩ ∧ (f r).tgt = q := by
    intro r hr
    obtain ⟨hsrc, hinv⟩ := claim r (by omega)
    have hlen : (bits.take r).length = r := by rw [List.length_take, hlenb]; omega
    have hl := (f r).legal
    rw [hsrc] at hl
    obtain ⟨h1, h2, -⟩ := step_inter (by rw [hlen]; exact hr) (legal_main hinv hl)
    exact ⟨h1, h2⟩
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel K.pos
  obtain ⟨hsrcL, hinvL⟩ := claim (b - 1) (by omega)
  have hlenL : (bits.take (b - 1)).length = b - 1 := by rw [List.length_take, hlenb]; omega
  have hlL := (f (b - 1)).legal
  rw [hsrcL] at hlL
  have hmL := legal_main hinvL hlL
  have hpartL : K.partOf (f (b - 1)).src.1 = bits.take (b - 1) := by
    rw [hsrcL]
    exact K.partOf_encL_append _ _ (by rw [hlenL]; omega)
  have hlast : IsLast G K hk (f (b - 1)) := by
    refine ⟨?_, ?_⟩
    · rw [hsrcL]
      exact hmL
    · rw [hpartL, hlenL, hb1]
  obtain ⟨hlab, htg, hcode⟩ := toG_of_isLast hlast
  have hcodeE : K.codeL (toG G K hk (f (b - 1))).dir = bits := by
    rw [hcode, hpartL, ← hbit (b - 1) (by omega),
      ← List.take_succ_eq_append_getElem (by omega), hb1, List.take_of_length_le hlenb.le]
  have hsrcE : (toG G K hk (f (b - 1))).src = (u, q) := by
    rw [toG_src, hsrcL]
    simp only
    rw [K.decU_encL_append _ _ (by rw [hlenL]; omega)]
  refine ⟨hsrcE, fun r => ?_⟩
  obtain ⟨hsrc, -⟩ := claim r r.isLt
  apply edge_ext
  · rw [hsrc]
    simp only [binEdge, hsrcE, hcodeE]
  · by_cases hr : (r : ℕ) + 1 < b
    · simp only [binEdge, if_pos hr]
      exact (inter r hr).1
    · simp only [binEdge, if_neg hr]
      rw [hlab]
      have : (r : ℕ) = b - 1 := by omega
      rw [this]
  · simp only [binEdge]
    rw [← K.getD_codeL, hcodeE, List.getD_eq_getElem _ _ (by rw [hlenb]; exact r.isLt), hbit]
  · by_cases hr : (r : ℕ) + 1 < b
    · simp only [binEdge, if_pos hr, hsrcE]
      exact (inter r hr).2
    · simp only [binEdge, if_neg hr]
      rw [htg]
      have : (r : ℕ) = b - 1 := by omega
      rw [this]

end Arena

end BCMPK5

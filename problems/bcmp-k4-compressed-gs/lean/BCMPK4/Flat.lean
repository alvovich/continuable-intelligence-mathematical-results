import BCMPK4.Transfer
import BCMPK4.Sanity
import BCMPK4.K2.Main

/-!
# Lemmas 10 and 11 and Theorem 12 of the note: `G_s` and `G♭_s` meet the hypotheses of
Theorem 9, hence `FlatMemory`

* Lemma 10 (`reach_p`): in `G_s` a reachable position with state `p_i` sits at a node whose last
  letter is `c_{2i−1}` (the index `2 * i.val`): `p_i` is entered only from `q̂`, by that direction.
* Lemma 11: the state map `flatOf` (`p_i ↦ p`, identity otherwise) and the recovery `gsOf` (`p` at a
  node `w` is read as `p_{lvl w}`, the level written in the last letter of `w`) satisfy the
  hypotheses of `winsWithMemory_transfer` for `G := G_s`, `G' := G♭_s`.
* Theorem 12 (`gs_flat_transfer`, `flatMemory`): `FlatMemory`, from the theorem `m(G_s) = s + 1`
  (`BCMPK2.main`, Theorem 4 of the note) and Theorem 9.
-/

set_option autoImplicit false

namespace BCMPK4

open BCMP

variable {s : ℕ}

/-- The level written in the last letter `c_{j+1}` of a node: `j / 2` (so the letter `c_{2i−1}`,
the index `2 * i.val`, gives `i`); `0` at the root. -/
def lvl (s : ℕ) (hs : 0 < s) (w : Node (Fin (2 * s))) : Fin s :=
  match w.getLast? with
  | some d => ⟨d.val / 2, by have := d.isLt; omega⟩
  | none => ⟨0, hs⟩

/-- The state map of `G_s` onto `G♭_s`: `p_i ↦ p`, identity otherwise. -/
def flatOf (s : ℕ) : BCMPK2.GsState s → FlatState s
  | .hat => .hat
  | .q i => .q i
  | .p _ => .p

/-- The recovery of the state of `G_s` from a position of `G♭_s`: `p` at the node `w` is
`p_{lvl w}`. -/
def gsOf (s : ℕ) (hs : 0 < s) : Pos (Fin (2 * s)) (FlatState s) → BCMPK2.GsState s
  | (_, .hat) => .hat
  | (w, .p) => .p (lvl s hs w)
  | (_, .q i) => .q i

theorem lvl_of_last (hs : 0 < s) {w : Node (Fin (2 * s))} {i : Fin s}
    (h : w.getLast?.map Fin.val = some (2 * i.val)) : lvl s hs w = i := by
  unfold lvl
  cases hw : w.getLast? with
  | none => rw [hw] at h; simp at h
  | some d =>
    rw [hw] at h
    simp only [Option.map_some, Option.some.injEq] at h
    ext
    simp only
    omega

theorem last_snoc (w : Node (Fin (2 * s))) (d : Fin (2 * s)) :
    (w ++ [d]).getLast?.map Fin.val = some d.val := by
  simp

/-- **Lemma 10 of the note.** In `G_s`, a reachable position with state `p_i` sits at a node whose
last letter is `c_{2i−1}`. -/
theorem reach_p (hs : 0 < s) {x : Pos (Fin (2 * s)) (BCMPK2.GsState s)}
    (h : Reach (BCMPK2.Gs s hs).arena x) :
    ∀ i : Fin s, x.2 = .p i → x.1.getLast?.map Fin.val = some (2 * i.val) := by
  induction h with
  | init => intro i hi; cases hi
  | @step x l d t hx he _ =>
    intro i hi
    obtain ⟨w, q⟩ := x
    change t = .p i at hi
    subst hi
    cases q with
    | hat =>
      obtain ⟨j, -, hd, hj⟩ := (he : BCMPK2.GsEdge s (w, .hat) l d (.p i))
      cases hj
      rw [last_snoc, hd]
    | q j =>
      obtain ⟨-, -, hj | hj⟩ := (he : BCMPK2.GsEdge s (w, .q j) l d (.p i)) <;> cases hj
    | p j =>
      obtain ⟨hj, -⟩ := (he : BCMPK2.GsEdge s (w, .p j) l d (.p i))
      cases hj

/-- **Lemma 11 (2) of the note**, owners. -/
theorem flat_own (hs : 0 < s) (x : Pos (Fin (2 * s)) (BCMPK2.GsState s)) :
    (Gflat s hs).arena.owner (x.1, flatOf s x.2) = (BCMPK2.Gs s hs).arena.owner x := by
  obtain ⟨w, q⟩ := x
  cases q <;> rfl

/-- **Lemma 11 (3) of the note**, edges of `G_s` are edges of `G♭_s`. -/
theorem flat_fwd (hs : 0 < s) (x : Pos (Fin (2 * s)) (BCMPK2.GsState s)) (l : Fin 3)
    (d : Fin (2 * s)) (t : BCMPK2.GsState s) (hx : Reach (BCMPK2.Gs s hs).arena x)
    (he : (BCMPK2.Gs s hs).arena.edge x l d t) :
    (Gflat s hs).arena.edge (x.1, flatOf s x.2) l d (flatOf s t) ∧
      gsOf s hs (x.1 ++ [d], flatOf s t) = t := by
  obtain ⟨w, q⟩ := x
  cases q with
  | hat =>
    obtain ⟨i, hl, hd, rfl⟩ := (he : BCMPK2.GsEdge s (w, .hat) l d t)
    refine ⟨⟨i, hl, hd, rfl⟩, ?_⟩
    change BCMPK2.GsState.p (lvl s hs (w ++ [d])) = .p i
    rw [lvl_of_last hs (by rw [last_snoc, hd])]
  | q i =>
    obtain ⟨hl, hd, rfl | rfl⟩ := (he : BCMPK2.GsEdge s (w, .q i) l d t)
    · exact ⟨⟨hl, hd, Or.inl rfl⟩, rfl⟩
    · exact ⟨⟨hl, hd, Or.inr rfl⟩, rfl⟩
  | p i =>
    obtain ⟨rfl, hlab⟩ := (he : BCMPK2.GsEdge s (w, .p i) l d t)
    exact ⟨Or.inl ⟨i, reach_p hs hx i rfl, rfl, hlab⟩, rfl⟩

/-- **Lemma 11 (4) of the note**, edges of `G♭_s` at reachable images come from edges of `G_s`. -/
theorem flat_bwd (hs : 0 < s) (x : Pos (Fin (2 * s)) (BCMPK2.GsState s)) (l : Fin 3)
    (d : Fin (2 * s)) (t' : FlatState s) (hx : Reach (BCMPK2.Gs s hs).arena x)
    (he : (Gflat s hs).arena.edge (x.1, flatOf s x.2) l d t') :
    (BCMPK2.Gs s hs).arena.edge x l d (gsOf s hs (x.1 ++ [d], t')) ∧
      flatOf s (gsOf s hs (x.1 ++ [d], t')) = t' := by
  obtain ⟨w, q⟩ := x
  cases q with
  | hat =>
    obtain ⟨i, hl, hd, rfl⟩ := (he : FlatEdge s (w, .hat) l d t')
    have hlv : lvl s hs (w ++ [d]) = i := lvl_of_last hs (by rw [last_snoc, hd])
    change BCMPK2.GsEdge s (w, .hat) l d (.p (lvl s hs (w ++ [d]))) ∧ FlatState.p = FlatState.p
    rw [hlv]
    exact ⟨⟨i, hl, hd, rfl⟩, rfl⟩
  | q i =>
    obtain ⟨hl, hd, rfl | rfl⟩ := (he : FlatEdge s (w, .q i) l d t')
    · exact ⟨⟨hl, hd, Or.inl rfl⟩, rfl⟩
    · exact ⟨⟨hl, hd, Or.inr rfl⟩, rfl⟩
  | p i =>
    have hlast := reach_p hs hx i rfl
    rcases (he : FlatEdge s (w, .p) l d t') with ⟨j, hj, rfl, hlab⟩ | ⟨hno, -⟩
    · have hij : j = i := by
        rw [hlast] at hj
        simp only [Option.some.injEq] at hj
        ext
        omega
      subst hij
      exact ⟨⟨rfl, hlab⟩, rfl⟩
    · exact absurd hlast (hno i)

/-- **Theorem 12 (1) of the note.** Theorem 9 for `G_s` and `G♭_s`: for both players and every
memory type, winning `G_s` with memory `M` is winning `G♭_s` with memory `M`. -/
theorem gs_flat_transfer (hs : 0 < s) (pl : Player) (M : Type) :
    WinsWithMemory (BCMPK2.Gs s hs).toGame pl M ↔ WinsWithMemory (Gflat s hs).toGame pl M :=
  winsWithMemory_transfer (G := BCMPK2.Gs s hs) (G' := Gflat s hs) rfl (flatOf s) (gsOf s hs) rfl
    rfl (fun x _ => flat_own hs x)
    (flat_fwd hs) (flat_bwd hs) pl M

/-- **Theorem 12 (2) of the note.** `m(G♭_s) = s + 1` with `s + 2` states, for every `s ≥ 1`. -/
theorem flatMemory : FlatMemory := by
  intro s hs
  obtain ⟨hB, hup, hlow⟩ := BCMPK2.main s hs
  exact ⟨card_flatState s, hB, (gs_flat_transfer hs .eve _).mp hup,
    fun M _ hM hw => hlow M hM ((gs_flat_transfer hs .eve M).mpr hw)⟩

end BCMPK4

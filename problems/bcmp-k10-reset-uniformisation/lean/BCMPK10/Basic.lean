import BCMPK10.Statement

/-!
# Histories, σ-histories and profiles

Infrastructure for the proof, for an arbitrary arena with labels `Λ` and an arbitrary player.

* Plays and histories: `hist_succ`, `endPos_hist_succ`, `src_eq_endPos`, `hist_isHistory`,
  `endPos_node` (the node of the end of a history is the initial node followed by its directions),
  `branch_congr`.
* σ-histories of a player `pl` (`IsSigmaHistory`): the empty one, prefixes, one-edge extensions.
* Finiteness: with finite directions, states and labels, the histories of a fixed length form a
  finite set (`histories_finite`).
* Profiles: `prof r h` marks the edges of `h` with label `r`, padded with `false`; appending an edge
  does not decrease it lexicographically, and appending an edge of label `r` increases it
  strictly (`prof_le_snoc`, `prof_lt_snoc`).
-/

set_option autoImplicit false

namespace BCMPK10

open BCMP

/-! ## The lexicographic order on `ℕ → Bool` -/

theorem lexLt_iff (f g : ℕ → Bool) :
    toLex f < toLex g ↔ ∃ i, (∀ j < i, f j = g j) ∧ f i = false ∧ g i = true := by
  change (∃ i, (∀ j, j < i → f j = g j) ∧ f i < g i) ↔ _
  refine exists_congr fun i => and_congr Iff.rfl ?_
  cases f i <;> cases g i <;> decide

section Plays

variable {D Q Λ : Type} (A : Arena D Q Λ)

theorem hist_succ (π : ℕ → A.Edge) (n : ℕ) : A.hist π (n + 1) = A.hist π n ++ [π n] := by
  simp [Arena.hist, List.range_succ]

theorem endPos_hist_succ (π : ℕ → A.Edge) (n : ℕ) :
    A.endPos (A.hist π (n + 1)) = (π n).target := by
  simp [Arena.endPos, hist_succ]

theorem hist_length (π : ℕ → A.Edge) (n : ℕ) : (A.hist π n).length = n := by
  simp [Arena.hist]

/-- Along a play, edge `n` starts where the history of length `n` ends. -/
theorem src_eq_endPos {π : ℕ → A.Edge} (hπ : A.IsPlay π) :
    ∀ n, (π n).src = A.endPos (A.hist π n)
  | 0 => by simpa [Arena.endPos, Arena.hist] using hπ.1
  | n + 1 => by rw [hπ.2 n, endPos_hist_succ]

theorem history_snoc (h' : List A.Edge) (k : ℕ) (hh : A.IsHistory h') (hl : h'.length = k + 1) :
    ∃ (h : List A.Edge) (e : A.Edge), h' = h ++ [e] ∧ A.IsHistory h ∧ h.length = k ∧
      e.src = A.endPos h := by
  have hk : k < h'.length := by omega
  refine ⟨h'.take k, h'[k], ?_, ?_, ?_, ?_⟩
  · rw [List.take_append_getElem hk, List.take_of_length_le (by omega)]
  · intro i hi
    have hi' : i < h'.length := by simp at hi; omega
    have := hh i hi'
    rw [List.getElem_take, this, List.take_take]
    congr 2
    simp at hi; omega
  · simp; omega
  · exact hh k hk

/-- The node of the end position of a history is the initial node followed by the directions. -/
theorem endPos_node (k : ℕ) : ∀ h : List A.Edge, A.IsHistory h →
    h.length = k → (A.endPos h).1 = A.init.1 ++ h.map Arena.Edge.dir := by
  induction k with
  | zero =>
    intro h _ hl
    rw [List.length_eq_zero_iff.mp hl]
    simp [Arena.endPos]
  | succ k ih =>
    intro h' hh hl
    obtain ⟨h, e, rfl, hh0, hl0, he⟩ := history_snoc A h' k hh hl
    have h1 : A.endPos (h ++ [e]) = e.target := by simp [Arena.endPos]
    rw [h1]
    change e.src.1 ++ [e.dir] = _
    rw [he, ih h hh0 hl0]
    simp

/-- Two histories with the same end position have the same directions (and so the same
length). -/
theorem map_dir_eq_of_endPos {h h' : List A.Edge} (hh : A.IsHistory h) (hh' : A.IsHistory h')
    (he : A.endPos h = A.endPos h') : h.map Arena.Edge.dir = h'.map Arena.Edge.dir := by
  have e1 := endPos_node A h.length h hh rfl
  have e2 := endPos_node A h'.length h' hh' rfl
  rw [he, e2] at e1
  exact (List.append_cancel_left e1).symm

/-- The first `n` edges of a play form a history. -/
theorem hist_isHistory {π : ℕ → A.Edge} (hπ : A.IsPlay π) (n : ℕ) :
    A.IsHistory (A.hist π n) := by
  intro i hi
  have hi' : i < n := by simpa [Arena.hist] using hi
  have e : (A.hist π n).take i = A.hist π i := by
    apply List.ext_getElem
    · simp only [Arena.hist, List.length_take, List.length_map, List.length_range]
      omega
    · intro j h1 h2
      simp [Arena.hist]
  have g : (A.hist π n)[i]'hi = π i := by simp [Arena.hist]
  rw [g, e]
  exact src_eq_endPos A hπ i

variable {A} in
/-- Plays with the same directions have the same branch. -/
theorem branch_congr {ρ π : ℕ → A.Edge} (h : ∀ n, (ρ n).dir = (π n).dir) :
    A.branch ρ = A.branch π := by
  funext n
  unfold Arena.branch
  split_ifs
  · rfl
  · rw [h]

end Plays

/-! ## σ-histories of a player -/

section Sigma

variable {D Q Λ : Type} (A : Arena D Q Λ) {pl : Player}

/-- The move of a strategy depends on the list only. -/
theorem move_congr (σ : Strategy A pl) {h h' : List A.Edge} (e : h = h')
    (ho : A.owner (A.endPos h) = pl) (ho' : A.owner (A.endPos h') = pl) :
    σ.move h ho = σ.move h' ho' := by
  subst e; rfl

/-- A σ-history for the player `pl`: a history from the initial position in which every edge that
leaves a position of `pl` is the edge chosen by `σ` on the prefix before it (the finite form of
`Strategy.Consistent`). -/
def IsSigmaHistory (σ : Strategy A pl) (h : List A.Edge) : Prop :=
  A.IsHistory h ∧
    ∀ (i : ℕ) (hi : i < h.length) (ho : A.owner (A.endPos (h.take i)) = pl),
      h[i]'hi = σ.move (h.take i) ho

theorem isSigmaHistory_nil (σ : Strategy A pl) : IsSigmaHistory A σ [] :=
  ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩

theorem isSigmaHistory_snoc (σ : Strategy A pl) (h : List A.Edge) (e : A.Edge)
    (hh : IsSigmaHistory A σ h) (hsrc : e.src = A.endPos h)
    (hmove : ∀ ho : A.owner (A.endPos h) = pl, e = σ.move h ho) :
    IsSigmaHistory A σ (h ++ [e]) := by
  obtain ⟨hh, hs⟩ := hh
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i h.length with hlt | hge
    · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
      exact hh i hlt
    · have hi : i = h.length := by omega
      subst hi
      simp [hsrc]
  · intro i hi ho
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i h.length with hlt | hge
    · rw [List.getElem_append_left hlt]
      rw [hs i hlt (by rwa [List.take_append_of_le_length hlt.le] at ho)]
      exact move_congr A σ (List.take_append_of_le_length hlt.le).symm _ _
    · have hi' : i = h.length := by omega
      subst hi'
      have ho' : A.owner (A.endPos h) = pl := by simpa using ho
      rw [move_congr A σ (h' := h) (by simp) ho ho']
      have hlast : (h ++ [e])[h.length] = e := by simp
      rw [hlast]
      exact hmove ho'

/-- σ-histories are closed under prefixes. -/
theorem isSigmaHistory_take (σ : Strategy A pl) {h : List A.Edge} (hh : IsSigmaHistory A σ h)
    (L : ℕ) : IsSigmaHistory A σ (h.take L) := by
  obtain ⟨hh1, hh2⟩ := hh
  refine ⟨fun i hi => ?_, fun i hi ho => ?_⟩
  · have hi' : i < h.length := by simp at hi; omega
    have hiL : i < L := by simp at hi; omega
    rw [List.getElem_take, hh1 i hi', List.take_take, Nat.min_eq_left hiL.le]
  · have hi' : i < h.length := by simp at hi; omega
    have hiL : i < L := by simp at hi; omega
    have e : (h.take L).take i = h.take i := by rw [List.take_take, Nat.min_eq_left hiL.le]
    rw [List.getElem_take, hh2 i hi' (by rw [← e]; exact ho)]
    exact move_congr A σ e.symm _ _

end Sigma

/-! ## Finiteness of the histories of one length -/

section Fin

variable {D Q Λ : Type} [Finite D] [Finite Q] [Finite Λ] (A : Arena D Q Λ)

theorem edges_from_finite (x : Pos D Q) : {e : A.Edge | e.src = x}.Finite := by
  refine Set.Finite.of_finite_image (f := fun e : A.Edge => (e.label, e.dir, e.tgt))
    (Set.toFinite _) ?_
  rintro ⟨s, l, d, p, hl⟩ hs ⟨s', l', d', p', hl'⟩ hs' he
  simp only [Set.mem_ofPred_eq] at hs hs'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  subst hs hs'
  rfl

theorem histories_finite (k : ℕ) : {h : List A.Edge | A.IsHistory h ∧ h.length = k}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton ([] : List A.Edge)).subset ?_
    rintro h ⟨-, hl⟩
    simpa using hl
  | succ k ih =>
    refine (ih.biUnion fun h _ => (edges_from_finite A (A.endPos h)).image
      (fun e => h ++ [e])).subset ?_
    rintro h' ⟨hh, hl⟩
    obtain ⟨h, e, rfl, hh0, hl0, he⟩ := history_snoc A h' k hh hl
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨h, ⟨hh0, hl0⟩, e, he, rfl⟩

/-- The histories that end at a fixed position form a finite set. -/
theorem histories_endPos_finite (y : Pos D Q) :
    {h : List A.Edge | A.IsHistory h ∧ A.endPos h = y}.Finite := by
  refine (histories_finite A (y.1.length - A.init.1.length)).subset ?_
  rintro h ⟨hh, hy⟩
  refine ⟨hh, ?_⟩
  have := congrArg List.length (endPos_node A h.length h hh rfl)
  rw [hy] at this
  simp at this
  omega

end Fin

/-! ## Profiles -/

section Prof

variable {D Q Λ : Type} [DecidableEq Λ] {A : Arena D Q Λ}

/-- The profile of label `r`: bit `i` is `true` iff `i < |h|` and edge `i` of `h` has label `r`; it
is `false` for `i ≥ |h|`. -/
def prof (r : Λ) (h : List A.Edge) : ℕ → Bool := fun i =>
  if hi : i < h.length then decide ((h[i]'hi).label = r) else false

theorem prof_of_ge (r : Λ) (h : List A.Edge) (i : ℕ) (hi : h.length ≤ i) :
    prof r h i = false := by
  unfold prof
  rw [dif_neg (by omega)]

theorem prof_of_lt (r : Λ) (h : List A.Edge) (i : ℕ) (hi : i < h.length) :
    prof r h i = decide ((h[i]'hi).label = r) := by
  unfold prof
  rw [dif_pos hi]

theorem prof_snoc_of_lt (r : Λ) (h : List A.Edge) (e : A.Edge) (i : ℕ) (hi : i < h.length) :
    prof r (h ++ [e]) i = prof r h i := by
  rw [prof_of_lt r (h ++ [e]) i (by simp; omega), prof_of_lt r h i hi,
    List.getElem_append_left hi]

theorem prof_snoc_length (r : Λ) (h : List A.Edge) (e : A.Edge) :
    prof r (h ++ [e]) h.length = decide (e.label = r) := by
  rw [prof_of_lt r (h ++ [e]) h.length (by simp)]
  simp

/-- Appending an edge does not decrease a profile. -/
theorem prof_le_snoc (r : Λ) (h : List A.Edge) (e : A.Edge) :
    toLex (prof r h) ≤ toLex (prof r (h ++ [e])) := by
  rw [← not_lt]
  intro hlt
  obtain ⟨i, -, h1, h2⟩ := (lexLt_iff _ _).1 hlt
  rcases Nat.lt_or_ge i h.length with hi | hi
  · rw [prof_snoc_of_lt r h e i hi, h2] at h1
    exact absurd h1 (by decide)
  · rw [prof_of_ge r h i hi] at h2
    exact absurd h2 (by decide)

/-- Appending an edge of label `r` increases the profile `prof r` strictly. -/
theorem prof_lt_snoc (r : Λ) (h : List A.Edge) (e : A.Edge) (he : e.label = r) :
    toLex (prof r h) < toLex (prof r (h ++ [e])) :=
  (lexLt_iff _ _).2 ⟨h.length, fun j hj => (prof_snoc_of_lt r h e j hj).symm,
    prof_of_ge r h h.length le_rfl, by rw [prof_snoc_length]; simp [he]⟩

end Prof

end BCMPK10

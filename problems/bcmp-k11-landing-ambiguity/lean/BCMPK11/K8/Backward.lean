import BCMPK11.K8.Shift

/-!
# The backward direction of the residual-index theorem

Here "the note" is the accompanying note on the residual index (same authors).

From a winning strategy `σ` with residual index at most `k` at every position, a strategy with
memory `Fin k` that plays as `σ` on its own plays.

* Plays: `hist_succ`, `endPos_hist_succ`, `src_eq_endPos`, `memory_hist_succ` (histories and
  memory along a play).
* `isSigmaHistory_snoc`: a σ-history extended by an edge that leaves its end and follows `σ` at
  positions of `pl`.
* `nonempty_embedding_of_encard_le`: a set with `encard ≤ k` embeds into `Fin k`.
* The construction: per-position embeddings `J v : residuals σ v ↪ Fin k`, the encoding `enc`, the
  decoding `dec` (`dec_enc`), the choice `chooseEdge` (`chooseEdge_eq`), and `build`.
* `build_invariant`: along a play consistent with `build`, every history is a σ-history and the
  memory after it is the code of its residual.
* `backward`, and `main : Statement`.
-/

set_option autoImplicit false

namespace BCMPK8

open BCMP

section Plays

variable {D Q Λ : Type} (A : Arena D Q Λ)

theorem hist_succ (π : ℕ → A.Edge) (n : ℕ) : A.hist π (n + 1) = A.hist π n ++ [π n] := by
  simp [Arena.hist, List.range_succ]

theorem endPos_hist_succ (π : ℕ → A.Edge) (n : ℕ) :
    A.endPos (A.hist π (n + 1)) = (π n).target := by
  simp [Arena.endPos, hist_succ]

/-- Along a play, edge `n` starts where the history of length `n` ends. -/
theorem src_eq_endPos {π : ℕ → A.Edge} (hπ : A.IsPlay π) :
    ∀ n, (π n).src = A.endPos (A.hist π n)
  | 0 => by simpa [Arena.endPos, Arena.hist] using hπ.1
  | n + 1 => by rw [hπ.2 n, endPos_hist_succ]

theorem memory_hist_succ {pl : Player} {M : Type} (S : MemStrategy A pl M)
    (π : ℕ → A.Edge) (n : ℕ) :
    S.memory (A.hist π (n + 1)) = S.update (S.memory (A.hist π n)) (π n) := by
  simp [MemStrategy.memory, hist_succ]

end Plays

section Snoc

variable {D Q Λ : Type} {A : Arena D Q Λ} {pl : Player}

/-- A σ-history extended by an edge that leaves its end and that is the move of `σ` when the end
is a position of `pl` is a σ-history. -/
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
      exact move_congr σ (List.take_append_of_le_length hlt.le).symm _ _
    · have hi' : i = h.length := by omega
      subst hi'
      have ho' : A.owner (A.endPos h) = pl := by simpa using ho
      rw [move_congr σ (h' := h) (by simp) ho ho']
      have hlast : (h ++ [e])[h.length] = e := by simp
      rw [hlast]
      exact hmove ho'

end Snoc

section Build

variable {D Q Λ : Type} {A : Arena D Q Λ} {pl : Player} {k : ℕ}

/-- A set with at most `k` elements embeds into `Fin k`. -/
theorem nonempty_embedding_of_encard_le {α : Type} {s : Set α} (h : s.encard ≤ k) :
    Nonempty (s ↪ Fin k) := by
  rw [← Cardinal.le_def, Cardinal.mk_fin, ← Cardinal.toENat_le_natCast]
  exact h

theorem residual_nil_mem (σ : Strategy A pl) : residual σ [] ∈ residuals σ A.init :=
  ⟨[], isSigmaHistory_nil σ, rfl, rfl⟩

theorem residual_mem (σ : Strategy A pl) {h : List A.Edge} (hs : IsSigmaHistory A σ h) :
    residual σ h ∈ residuals σ (A.endPos h) :=
  ⟨h, hs, rfl, rfl⟩

variable (σ : Strategy A pl) (J : (v : Pos D Q) → (residuals σ v ↪ Fin k)) (d : Fin k)

/-- The code of a residual at `v`: its image under `J v`, and `d` off the residuals at `v`. -/
noncomputable def enc (v : Pos D Q) (r : List A.Edge → Option A.Edge) : Fin k := by
  classical
  exact if hr : r ∈ residuals σ v then J v ⟨r, hr⟩ else d

/-- The residual with code `m` at `v`, and the empty function off the image of `J v`. -/
noncomputable def dec (v : Pos D Q) (m : Fin k) : List A.Edge → Option A.Edge := by
  classical
  exact if hm : ∃ x : residuals σ v, J v x = m then (Classical.choose hm).1 else fun _ => none

theorem dec_enc (v : Pos D Q) (r : List A.Edge → Option A.Edge) (hr : r ∈ residuals σ v) :
    dec σ J v (enc σ J d v r) = r := by
  have e1 : enc σ J d v r = J v ⟨r, hr⟩ := by
    unfold enc
    rw [dif_pos hr]
  have hex : ∃ x : residuals σ v, J v x = J v ⟨r, hr⟩ := ⟨_, rfl⟩
  rw [e1]
  unfold dec
  rw [dif_pos hex]
  exact congrArg Subtype.val ((J v).injective (Classical.choose_spec hex))

/-- A fixed edge leaving `v`, from `Arena.total`. -/
noncomputable def fallbackEdge (A : Arena D Q Λ) (v : Pos D Q) : A.Edge :=
  ⟨v, Classical.choose (A.total v), Classical.choose (Classical.choose_spec (A.total v)),
    Classical.choose (Classical.choose_spec (Classical.choose_spec (A.total v))),
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (A.total v)))⟩

/-- The choice at memory `m` and position `v`: the edge that the decoded residual plays on the
empty continuation, when it is an edge leaving `v`; otherwise `fallbackEdge A v`. -/
noncomputable def chooseEdge (m : Fin k) (v : Pos D Q) : A.Edge := by
  classical
  exact if hm : ∃ e : A.Edge, dec σ J v m [] = some e ∧ e.src = v then Classical.choose hm
    else fallbackEdge A v

theorem chooseEdge_src (m : Fin k) (v : Pos D Q) : (chooseEdge σ J m v).src = v := by
  unfold chooseEdge
  split_ifs with hm
  · exact (Classical.choose_spec hm).2
  · rfl

/-- At the code of the residual of a σ-history ending at a position of `pl`, the choice is the
move of `σ`. -/
theorem chooseEdge_eq (h : List A.Edge) (hs : IsSigmaHistory A σ h)
    (ho : A.owner (A.endPos h) = pl) :
    chooseEdge σ J (enc σ J d (A.endPos h) (residual σ h)) (A.endPos h) = σ.move h ho := by
  have hdec : dec σ J (A.endPos h) (enc σ J d (A.endPos h) (residual σ h)) [] =
      some (σ.move h ho) := by
    rw [dec_enc σ J d _ _ (residual_mem σ hs), residual_nil σ h ho]
  have hex : ∃ e : A.Edge,
      dec σ J (A.endPos h) (enc σ J d (A.endPos h) (residual σ h)) [] = some e ∧
        e.src = A.endPos h := ⟨σ.move h ho, hdec, σ.move_src h ho⟩
  unfold chooseEdge
  rw [dif_pos hex]
  exact (Option.some.inj (hdec.symm.trans (Classical.choose_spec hex).1)).symm

/-- The strategy with memory `Fin k` built from `σ` and the embeddings `J`. -/
noncomputable def build : MemStrategy A pl (Fin k) where
  init := enc σ J d A.init (residual σ [])
  update m e := enc σ J d e.target (shift e (dec σ J e.src m))
  choose m v _ := chooseEdge σ J m v
  choose_src m v _ := chooseEdge_src σ J m v

/-- The invariant: along a play consistent with `build`, every history is a σ-history and the
memory after it is the code of its residual. -/
theorem build_invariant (π : ℕ → A.Edge) (hπ : A.IsPlay π)
    (hc : (build σ J d).toStrategy.Consistent π) :
    ∀ n, IsSigmaHistory A σ (A.hist π n) ∧
      (build σ J d).memory (A.hist π n) =
        enc σ J d (A.endPos (A.hist π n)) (residual σ (A.hist π n)) := by
  intro n
  induction n with
  | zero => exact ⟨isSigmaHistory_nil σ, rfl⟩
  | succ n ih =>
    obtain ⟨hs, hm⟩ := ih
    have hsrc := src_eq_endPos A hπ n
    have hmove : ∀ ho : A.owner (A.endPos (A.hist π n)) = pl,
        π n = σ.move (A.hist π n) ho := by
      intro ho
      rw [hc n ho]
      change chooseEdge σ J ((build σ J d).memory (A.hist π n)) (A.endPos (A.hist π n)) = _
      rw [hm]
      exact chooseEdge_eq σ J d _ hs ho
    refine ⟨?_, ?_⟩
    · rw [hist_succ]
      exact isSigmaHistory_snoc σ _ _ hs hsrc hmove
    · rw [memory_hist_succ, hm, endPos_hist_succ, hist_succ,
        residual_append_singleton σ _ _ hsrc]
      change enc σ J d (π n).target (shift (π n) (dec σ J (π n).src _)) = _
      rw [hsrc, dec_enc σ J d _ _ (residual_mem σ hs)]

/-- Plays consistent with `build` are consistent with `σ`. -/
theorem build_consistent (π : ℕ → A.Edge) (hπ : A.IsPlay π)
    (hc : (build σ J d).toStrategy.Consistent π) : σ.Consistent π := by
  intro n ho
  obtain ⟨hs, hm⟩ := build_invariant σ J d π hπ hc n
  rw [hc n ho]
  change chooseEdge σ J ((build σ J d).memory (A.hist π n)) (A.endPos (A.hist π n)) = _
  rw [hm]
  exact chooseEdge_eq σ J d _ hs ho

end Build

/-- Proposition 14 of the note, the backward direction of the residual-index theorem. -/
theorem backward {D Q Λ : Type} (G : Game D Q Λ) (pl : Player) (k : ℕ)
    (σ : Strategy G.arena pl) (hw : G.IsWinning σ) (hb : ∀ v : Pos D Q, residualIndex σ v ≤ k) :
    WinsWithMemoryBound G pl k := by
  have hJ : Nonempty ((v : Pos D Q) → (residuals σ v ↪ Fin k)) :=
    ⟨fun v => Classical.choice (nonempty_embedding_of_encard_le (hb v))⟩
  obtain ⟨J⟩ := hJ
  let d : Fin k := J G.arena.init ⟨residual σ [], residual_nil_mem σ⟩
  refine ⟨Fin k, inferInstance, (Fintype.card_fin k).le, build σ J d, ?_⟩
  intro π hπ hc
  exact hw π hπ (build_consistent σ J d π hπ hc)

/-- **The residual-index theorem.** -/
theorem main : Statement := fun _ _ _ G pl k =>
  ⟨forward G pl k, fun ⟨σ, hw, hb⟩ => backward G pl k σ hw hb⟩

end BCMPK8

import BCMPK8.Backward

/-!
# Forms of the residual-index theorem used in the note

* `leastMemory_eq` (Corollary 4 of the note): in `ℕ∞`, the least `k` such that `pl` wins `G` with at
  most `k` memory states equals the infimum, over the winning strategies `σ` of `pl`, of the
  supremum of `ι_σ(v)` over the positions `v` (the infimum of the empty set is `⊤`).
* `InGalt`, `QuestionO1` (stated and not asserted) and `questionO1_iff` (Proposition 15 of the
  note): the question of a computable memory bound `c(n)` for Eve on the class `G_alt(n)`, and its
  form given by the residual-index theorem.
-/

set_option autoImplicit false

namespace BCMPK8

open BCMP

/-- Corollary 4 of the note: the least memory with which `pl` wins `G` is the least, over the
winning strategies `σ` of `pl`, of the largest residual index of `σ`. Both sides are in `ℕ∞`; both
are `⊤` when `pl` wins with no finite memory. -/
theorem leastMemory_eq {D Q Λ : Type} (G : Game D Q Λ) (pl : Player) :
    (⨅ (k : ℕ) (_ : WinsWithMemoryBound G pl k), (k : ℕ∞)) =
      ⨅ (σ : Strategy G.arena pl) (_ : G.IsWinning σ), ⨆ v : Pos D Q, residualIndex σ v := by
  apply le_antisymm
  · refine le_iInf₂ fun σ hσ => ?_
    by_cases ht : (⨆ v : Pos D Q, residualIndex σ v) = ⊤
    · rw [ht]
      exact le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht
      have hb : ∀ v : Pos D Q, residualIndex σ v ≤ n :=
        fun v => (le_iSup (fun v => residualIndex σ v) v).trans hn.ge
      rw [← hn]
      exact iInf₂_le n (backward G pl n σ hσ hb)
  · refine le_iInf₂ fun k hk => ?_
    obtain ⟨σ, hσ, hb⟩ := forward G pl k hk
    exact (iInf₂_le σ hσ).trans (iSup_le hb)

/-- The class `G_alt(n)`: prioritized games on the binary tree (`D = Bool`) with three priorities,
at most `n` states, Borel sets `W`, `W_1 = 2^ω` (`W 0 = univ`) and `W_2 = ∅` (`W 1 = ∅`). -/
def InGalt {Q : Type} [Fintype Q] (n : ℕ) (G : PrioritizedGame Bool Q 3) : Prop :=
  Fintype.card Q ≤ n ∧ G.IsBorel ∧ G.W 0 = Set.univ ∧ G.W 1 = ∅

/-- The question of Section 5 of the note, stated and not asserted: is there a computable
`c : ℕ → ℕ` such that, for every `n`, every game of `G_alt(n)` that Eve wins, she wins with at most
`c n` memory states? -/
def QuestionO1 : Prop :=
  ∃ c : ℕ → ℕ, Computable c ∧
    ∀ (n : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3), InGalt n G →
      G.toGame.Wins .eve → WinsWithMemoryBound G.toGame .eve (c n)

/-- Proposition 15 of the note: the question in the form given by the residual-index theorem, a
computable `c` such that every game of `G_alt(n)` that Eve wins has a winning strategy of Eve whose
residual index is at most `c n` at every position. -/
theorem questionO1_iff : QuestionO1 ↔
    ∃ c : ℕ → ℕ, Computable c ∧
      ∀ (n : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3), InGalt n G →
        G.toGame.Wins .eve →
          ∃ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ ∧
            ∀ v : Pos Bool Q, residualIndex σ v ≤ c n := by
  refine exists_congr fun c => and_congr Iff.rfl ?_
  refine forall_congr' fun n => forall_congr' fun Q => forall_congr' fun _ =>
    forall_congr' fun G => forall_congr' fun _ => imp_congr_right fun _ => ?_
  exact main Bool Q (Fin 3) G.toGame .eve (c n)

end BCMPK8

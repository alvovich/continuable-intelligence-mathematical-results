import BCMPK11.Main

/-!
# Consequences: the arena form, where landings lie, the classes with at most `n` states

* `landing_below`: the last landing of a history is the initial position or lies at a node
  strictly below the node of the initial position. So a landing above the node of the initial
  position never enters `landings σ u` or `arenaLandings A u`.
* `arenaLandings A u`: the last landings of all histories ending at `u` (no strategy involved);
  `landings_subset_arenaLandings`: for every strategy `σ`, `landings σ u ⊆ arenaLandings A u`.
* `arenaBound`: the arena form of `LandingBound`. If Eve wins a game of the class and at every
  position `u` the histories ending at `u` have at most `c` distinct last landings, then Eve wins
  with at most `c` memory states.
* `threePublic_of_edges`: the condition on all edges of the arena implies `ThreePublic`, which
  constrains only the edges of histories from the initial position. `twoGame_not_public`: the
  model `twoGame` is 3-public for no set of nodes.
* `winsWithMemoryBound_mono`, `publicBound_le`: every 3-public game of the class with at most
  `n` states that Eve wins, she wins with at most `n` memory states.
* `exists_landings_gt`: if Eve wins and does not win with at most `c` memory states, every winning
  strategy of Eve has more than `c` last landings at some position.
* `InGalt`, `QuestionO1` (stated and not asserted; the definitions of the accompanying note on the
  residual index, same authors): the class `G_alt(n)` and the question of a computable memory
  bound on it. `publicGalt`: on 3-public games of `G_alt(n)` the bound `n`.
  `questionO1_of_landings`: a computable bound on the number of last landings of some winning
  strategy answers the question.
-/

set_option autoImplicit false

namespace BCMPK11

open BCMP

section Arena

variable {D Q : Type} {A : Arena D Q (Fin 3)}

/-- The last landing of a history is the initial position, or it lies at a node `node(init) ++ t`
with `t` nonempty, strictly below the node of the initial position. -/
theorem landing_below (h : List A.Edge) (hh : A.IsHistory h) :
    lastLanding h = A.init ∨
      ∃ t : List D, t ≠ [] ∧ (lastLanding h).1 = A.init.1 ++ t := by
  rcases lastLanding_cases h with h0 | ⟨e, he, -, h1⟩
  · exact Or.inl h0
  · right
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hk : (h.take (i + 1)).length = i + 1 := by simp; omega
    have hht : A.IsHistory (h.take (i + 1)) := by
      intro j hj
      have hj' : j < h.length := by simp at hj; omega
      have := hh j hj'
      simp only [List.getElem_take]
      rw [this, List.take_take]
      congr 2
      simp at hj; omega
    have hnode := BCMPK3.endPos_node A (i + 1) _ hht hk
    have hend : A.endPos (h.take (i + 1)) = (h[i]'hi).target := by
      simp [Arena.endPos, List.getLast?_take, hi]
    refine ⟨(h.take (i + 1)).map Arena.Edge.dir,
      by rw [Ne, List.map_eq_nil_iff, ← List.length_eq_zero_iff, hk]; omega, ?_⟩
    rw [h1, ← hend, hnode]

/-- The landings of the arena at `u`: the last landings `lastLanding h` of all histories `h`
(Section 4.1 of arXiv:2611.10136v1, "a finite path in the arena from the initial position") that
end at `u`. No strategy is involved. -/
def arenaLandings (A : Arena D Q (Fin 3)) (u : Pos D Q) : Set (Pos D Q) :=
  {y | ∃ h : List A.Edge, A.IsHistory h ∧ A.endPos h = u ∧ lastLanding h = y}

/-- The landings of a strategy at `u` are landings of the arena at `u`. -/
theorem landings_subset_arenaLandings (σ : Strategy A .eve) (u : Pos D Q) :
    landings σ u ⊆ arenaLandings A u := by
  rintro y ⟨h, hs, hv, rfl⟩
  exact ⟨h, hs.1, hv, rfl⟩

/-- Every landing of the arena is the initial position or lies strictly below its node. -/
theorem arenaLandings_below (u : Pos D Q) (y : Pos D Q) (hy : y ∈ arenaLandings A u) :
    y = A.init ∨ ∃ t : List D, t ≠ [] ∧ y.1 = A.init.1 ++ t := by
  obtain ⟨h, hh, -, rfl⟩ := hy
  exact landing_below h hh

/-- Every landing of a strategy is the initial position or lies strictly below its node. -/
theorem landings_below (σ : Strategy A .eve) (u : Pos D Q) (y : Pos D Q)
    (hy : y ∈ landings σ u) :
    y = A.init ∨ ∃ t : List D, t ≠ [] ∧ y.1 = A.init.1 ++ t :=
  arenaLandings_below u y (landings_subset_arenaLandings σ u hy)

end Arena

/-- **Arena form.** For every game of the class that Eve wins and every `c : ℕ`: if at every
position `u` the histories ending at `u` have at most `c` distinct last landings, then Eve wins
with at most `c` memory states. -/
theorem arenaBound {D Q : Type} [Finite D] [Finite Q]
    (G : PrioritizedGame D Q 3) (hW0 : G.W 0 = Set.univ) (hW1 : G.W 1 = ∅)
    (hw : G.toGame.Wins .eve) (c : ℕ)
    (hc : ∀ u : Pos D Q, (arenaLandings G.toGame.arena u).encard ≤ c) :
    WinsWithMemoryBound G.toGame .eve c := by
  classical
  have := Fintype.ofFinite D
  have := Fintype.ofFinite Q
  obtain ⟨σ, hσ⟩ := hw
  exact landingBound D Q G hW0 hW1 σ hσ c fun u =>
    (Set.encard_le_encard (landings_subset_arenaLandings σ u)).trans (hc u)

/-- The condition on every edge of the arena implies `ThreePublic`, which constrains only the
edges of histories. -/
theorem threePublic_of_edges {D Q : Type} (G : PrioritizedGame D Q 3) (P : Set (List D))
    (hP : ∀ e : G.toGame.arena.Edge, (e.label = 2 ↔ e.target.1 ∈ P)) : ThreePublic G P :=
  fun _ _ e _ => hP e

/-- `ThreePublic` is not vacuous: `twoGame` is 3-public for no set of nodes (an edge with label
`0` and an edge with label `2` both enter the node `[()]` along histories). -/
theorem twoGame_not_public (P : Set (List Unit)) : ¬ ThreePublic twoGame P := by
  intro hP
  have h0 := hP [twoEdge 0 (Or.inl rfl)] (twoEdge_hist _ _).1 _ (List.mem_singleton_self _)
  have h2 := hP [twoEdge 2 (Or.inr rfl)] (twoEdge_hist _ _).1 _ (List.mem_singleton_self _)
  have hm : [()] ∈ P := h2.mp rfl
  have := h0.mpr hm
  exact absurd this (by decide)

/-- Winning with at most `c` memory states implies winning with at most `d ≥ c`. -/
theorem winsWithMemoryBound_mono {D Q Λ : Type} (G : Game D Q Λ) (pl : Player) {c d : ℕ}
    (hcd : c ≤ d) (h : WinsWithMemoryBound G pl c) : WinsWithMemoryBound G pl d := by
  obtain ⟨M, hM, hc, hw⟩ := h
  exact ⟨M, hM, hc.trans hcd, hw⟩

/-- **At most `n` states, at most `n` memory states.** Every 3-public game of the class with at
most `n` states that Eve wins, she wins with at most `n` memory states. -/
theorem publicBound_le (n : ℕ) {D Q : Type} [Finite D] [Fintype Q]
    (G : PrioritizedGame D Q 3) (hQ : Fintype.card Q ≤ n)
    (hW0 : G.W 0 = Set.univ) (hW1 : G.W 1 = ∅) (P : Set (List D)) (hP : ThreePublic G P)
    (hw : G.toGame.Wins .eve) : WinsWithMemoryBound G.toGame .eve n := by
  classical
  have := Fintype.ofFinite D
  exact winsWithMemoryBound_mono _ _ hQ (publicBound D Q G hW0 hW1 P hP hw)

/-- If Eve wins and does not win with at most `c` memory states, then every winning strategy of
Eve has more than `c` distinct last landings at some position. -/
theorem exists_landings_gt {D Q : Type} [Finite D] [Finite Q]
    (G : PrioritizedGame D Q 3) (hW0 : G.W 0 = Set.univ) (hW1 : G.W 1 = ∅) (c : ℕ)
    (hc : ¬ WinsWithMemoryBound G.toGame .eve c) (σ : Strategy G.toGame.arena .eve)
    (hσ : G.toGame.IsWinning σ) : ∃ u : Pos D Q, (c : ℕ∞) < (landings σ u).encard := by
  classical
  have := Fintype.ofFinite D
  have := Fintype.ofFinite Q
  by_contra h
  push Not at h
  exact hc (landingBound D Q G hW0 hW1 σ hσ c h)

/-- The class `G_alt(n)`: prioritized games on the binary tree (`D = Bool`) with three priorities,
at most `n` states, Borel sets `W`, `W_1 = 2^ω` (`W 0 = univ`) and `W_2 = ∅` (`W 1 = ∅`). -/
def InGalt {Q : Type} [Fintype Q] (n : ℕ) (G : PrioritizedGame Bool Q 3) : Prop :=
  Fintype.card Q ≤ n ∧ G.IsBorel ∧ G.W 0 = Set.univ ∧ G.W 1 = ∅

/-- Question O1, stated and not asserted: is there a computable `c : ℕ → ℕ` such that, for every
`n`, every game of `G_alt(n)` that Eve wins, she wins with at most `c n` memory states? -/
def QuestionO1 : Prop :=
  ∃ c : ℕ → ℕ, Computable c ∧
    ∀ (n : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3), InGalt n G →
      G.toGame.Wins .eve → WinsWithMemoryBound G.toGame .eve (c n)

/-- Every 3-public game of `G_alt(n)` that Eve wins, she wins with at most `n` memory states. -/
theorem publicGalt (n : ℕ) {Q : Type} [Fintype Q] (G : PrioritizedGame Bool Q 3)
    (hG : InGalt n G) (P : Set (List Bool)) (hP : ThreePublic G P)
    (hw : G.toGame.Wins .eve) : WinsWithMemoryBound G.toGame .eve n :=
  publicBound_le n G hG.1 hG.2.2.1 hG.2.2.2 P hP hw

/-- Question O1 has a positive answer if there is a computable `c` such that every game of
`G_alt(n)` that Eve wins has a winning strategy of Eve with at most `c n` distinct last landings at
every position. -/
theorem questionO1_of_landings
    (h : ∃ c : ℕ → ℕ, Computable c ∧
      ∀ (n : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3), InGalt n G →
        G.toGame.Wins .eve → ∃ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ ∧
          ∀ u : Pos Bool Q, (landings σ u).encard ≤ c n) : QuestionO1 := by
  obtain ⟨c, hc, hb⟩ := h
  refine ⟨c, hc, fun n Q _ G hG hw => ?_⟩
  classical
  obtain ⟨σ, hσ, hl⟩ := hb n Q G hG hw
  exact landingBound Bool Q G hG.2.2.1 hG.2.2.2 σ hσ (c n) hl

end BCMPK11

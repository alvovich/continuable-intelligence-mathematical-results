import DominatedMatrixGames.Perturbation

namespace DominatedMatrixGames

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

theorem compact_matches {X : Type*} [NormedAddCommGroup X] {s t : Set X}
    (hs : IsCompact s) (ht : IsCompact t) (hns : s.Nonempty) (hnt : t.Nonempty) :
    Matches (fun x : s => fun y : t => ‖(x : X) - (y : X)‖ ≤ Metric.hausdorffDist s t) := by
  have hst := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    hns hnt hs.isBounded ht.isBounded
  have hts := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    hnt hns ht.isBounded hs.isBounded
  constructor
  · intro x
    obtain ⟨y, hy, hdy⟩ := ht.exists_infDist_eq_dist hnt (x : X)
    refine ⟨⟨y, hy⟩, ?_⟩
    change ‖(x : X) - y‖ ≤ _
    rw [← dist_eq_norm, ← hdy]
    exact Metric.infDist_le_hausdorffDist_of_mem x.property hst
  · intro y
    obtain ⟨x, hx, hdx⟩ := hs.exists_infDist_eq_dist hns (y : X)
    refine ⟨⟨x, hx⟩, ?_⟩
    change ‖x - (y : X)‖ ≤ _
    rw [← dist_eq_norm, dist_comm, ← hdx, Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem y.property hts

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable {K : Set (RealMatrix d)} (G : ProductControl K)

/-- Nonempty compact action sets for an ordered round game. -/
structure ActionSets (d : Type*) where
  minSet : Set (RealMatrix d)
  maxSet : Set (RealMatrix d)
  minCompact : IsCompact minSet
  maxCompact : IsCompact maxSet
  minNonempty : minSet.Nonempty
  maxNonempty : maxSet.Nonempty

namespace ActionSets

instance minMoves (S : ActionSets d) : Nonempty S.minSet :=
  ⟨⟨S.minNonempty.choose, S.minNonempty.choose_spec⟩⟩

instance maxMoves (S : ActionSets d) : Nonempty S.maxSet :=
  ⟨⟨S.maxNonempty.choose, S.maxNonempty.choose_spec⟩⟩

def round (S : ActionSets d) (a : S.minSet) (b : S.maxSet) : RealMatrix d :=
  (a : RealMatrix d) * (b : RealMatrix d)

def payoff (S : ActionSets d) (hS : ∀ a b, S.round a b ∈ K) :
    WordPayoff S.minSet S.maxSet :=
  G.matrixPayoff S.round hS

theorem log_rate_hausdorff (S T : ActionSets d) (hS : ∀ a b, S.round a b ∈ K)
    (hT : ∀ a b, T.round a b ∈ K) {Lmin Lmax : ℝ} (hLmin : 0 ≤ Lmin)
    (ha : ∀ a : T.minSet, ‖(a : RealMatrix d)‖ ≤ Lmin)
    (hb : ∀ b : S.maxSet, ‖(b : RealMatrix d)‖ ≤ Lmax) :
    |(S.payoff G hS).rate - (T.payoff G hT).rate| ≤
      (Lmax * Metric.hausdorffDist S.minSet T.minSet +
       Lmin * Metric.hausdorffDist S.maxSet T.maxSet) / G.replacementScale := by
  apply G.matrixRate_comparison S.round T.round hS hT
    (compact_matches S.minCompact T.minCompact S.minNonempty T.minNonempty)
    (compact_matches S.maxCompact T.maxCompact S.maxNonempty T.maxNonempty)
  intro a a' b b' har hbr
  have hleft := mul_le_mul har (hb b) (norm_nonneg _) (Metric.hausdorffDist_nonneg)
  have hright := mul_le_mul (ha a') hbr (norm_nonneg _) hLmin
  rw [mul_comm (Metric.hausdorffDist S.minSet T.minSet) Lmax] at hleft
  exact (round_dist_le _ _ _ _).trans (add_le_add hleft hright)

/-- A single reference horizon encloses the rate throughout the compared neighborhood. -/
theorem nearby_rate_enclosure (S T : ActionSets d) (hS : ∀ a b, S.round a b ∈ K)
    (hT : ∀ a b, T.round a b ∈ K) {Lmin Lmax : ℝ} (hLmin : 0 ≤ Lmin)
    (ha : ∀ a : T.minSet, ‖(a : RealMatrix d)‖ ≤ Lmin)
    (hb : ∀ b : S.maxSet, ‖(b : RealMatrix d)‖ ≤ Lmax) {n : ℕ} (hn : n ≠ 0) :
    let P := S.payoff G hS
    let Q := T.payoff G hT
    let Δ := (Lmax * Metric.hausdorffDist S.minSet T.minSet +
      Lmin * Metric.hausdorffDist S.maxSet T.maxSet) / G.replacementScale
    (P.finiteValue n - G.logDefect) / n - Δ ≤ Q.rate ∧
      Q.rate ≤ P.finiteValue n / n + Δ := by
  dsimp only
  have hrate := abs_le.mp (S.log_rate_hausdorff G T hS hT hLmin ha hb)
  have hfinite := (S.payoff G hS).rate_enclosure hn
  change ((S.payoff G hS).finiteValue n - G.logDefect) / n ≤
    (S.payoff G hS).rate ∧ (S.payoff G hS).rate ≤ (S.payoff G hS).finiteValue n / n at hfinite
  constructor <;> linarith [hrate.1, hrate.2, hfinite.1, hfinite.2]

end ActionSets

end

end DominatedMatrixGames

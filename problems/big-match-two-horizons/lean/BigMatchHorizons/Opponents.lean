import BigMatchHorizons.History

/-!
# Pure and randomized opponents

Section 1, first paragraph. Against a fixed Player 1 policy, given by its conditional stopping
probabilities on unabsorbed histories, a pure opponent plan chooses a sign at every unabsorbed
history, which is the list of the opponent's previous moves. The plan determines one sign word
on the unabsorbed path, and its payoff is the payoff against that word. Every word is played
by some plan. A randomized opponent, a finite mixture of pure plans, keeps every guarantee
that holds against every word.
-/

open scoped BigOperators

namespace BigMatchHorizons

/-- A pure opponent plan: a sign for every unabsorbed history. -/
abbrev PurePlan := List Bool → Bool

/-- The unabsorbed history after `t` rounds against a pure plan. -/
def planHistory (σ : PurePlan) : ℕ → List Bool
  | 0 => []
  | t + 1 => planHistory σ t ++ [σ (planHistory σ t)]

/-- The sign word that a pure plan plays on the unabsorbed path. -/
def planWord (σ : PurePlan) (t : ℕ) : Bool := σ (planHistory σ t)

/-- Expected total payoff against a pure plan, from an unabsorbed history `h` with `n` rounds
remaining: the current sign is the plan's choice at `h`. -/
def planTotal (policy : List Bool → ℝ) (σ : PurePlan) : ℕ → List Bool → ℝ
  | 0, _ => 0
  | n + 1, h =>
    (1 - policy h - ((n : ℝ) + 1) * policy h) * sign (σ h) +
      (1 - policy h) * planTotal policy σ n (h ++ [σ h])

theorem planTotal_eq_historyTotal_at (policy : List Bool → ℝ) (σ : PurePlan) (n t : ℕ) :
    planTotal policy σ n (planHistory σ t) =
      historyTotal policy (planWord σ) n t (planHistory σ t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [historyTotal_succ, planTotal]
    have hw : planWord σ t = σ (planHistory σ t) := rfl
    have hh : planHistory σ t ++ [σ (planHistory σ t)] = planHistory σ (t + 1) := rfl
    rw [hw, hh, ih (t + 1)]

/-- A pure opponent plan determines one sign word on the unabsorbed path: its payoff is the
payoff against that word. -/
theorem planTotal_eq_historyTotal (policy : List Bool → ℝ) (σ : PurePlan) (n : ℕ) :
    planTotal policy σ n [] = historyTotal policy (planWord σ) n 0 [] :=
  planTotal_eq_historyTotal_at policy σ n 0

/-- The plan that plays a prescribed word, reading the round from the length of the history. -/
def wordPlan (x : ℕ → Bool) : PurePlan := fun h => x h.length

theorem planHistory_length (x : ℕ → Bool) (t : ℕ) :
    (planHistory (wordPlan x) t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [planHistory, ih]

/-- Every word is admissible: it is the word of some pure plan. -/
theorem planWord_wordPlan (x : ℕ → Bool) : planWord (wordPlan x) = x := by
  funext t
  simp [planWord, wordPlan, planHistory_length]

/-- A randomized opponent, a finite mixture of pure plans, preserves every guarantee that holds
against every word. -/
theorem mixture_guarantee {ι : Type*} [Fintype ι] (policy : List Bool → ℝ) (n : ℕ) (c : ℝ)
    (μ : ι → ℝ) (σ : ι → PurePlan) (hμ : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hc : ∀ x : ℕ → Bool, c ≤ historyTotal policy x n 0 []) :
    c ≤ ∑ i, μ i * planTotal policy (σ i) n [] := by
  calc c = ∑ i, μ i * c := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ i, μ i * planTotal policy (σ i) n [] := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ i)
      rw [planTotal_eq_historyTotal]
      exact hc _

end BigMatchHorizons

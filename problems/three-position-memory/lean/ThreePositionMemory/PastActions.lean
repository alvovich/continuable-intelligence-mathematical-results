import ThreePositionMemory.ExactGap
import Mathlib.Analysis.Convex.Combination

/-! # Allowing the full-history controller to retain its own actions -/

namespace ThreePositionMemory

open scoped BigOperators

noncomputable section

private def policyExpectation {X : Type*} [Fintype X]
    (p : stdSimplex ℝ X) (f : X → ℝ) : ℝ :=
  ∑ x, p x * f x

/-- Time zero sees the initial position. Later rows may use the initial action, all preceding
recorded readings with their actions, and the current reading. -/
structure FullActionController where
  initialAction : Position → stdSimplex ℝ Position
  action : Position → Position → List (Recorded × Position) → Recorded → stdSimplex ℝ Position

/-- Including the time-zero action multiplies the entire later trace by its initial likelihood. -/
theorem fullActionTraceMass_factor (c : FullActionController) (initial first : Position)
    (h : List (Recorded × Position)) (j : Position) :
    let policy : ActionLikelihood := fun i tail y a => c.action i first tail y a
    c.initialAction initial first * actionTraceMass policy initial h j =
      (c.initialAction initial first * actionTraceWeight policy initial h) *
        beliefOf (known initial (h.map Prod.fst)) j := by
  dsimp only
  rw [actionTraceMass_factor, mul_assoc]

/-- Conditional expectation over past actions with the recorded readings fixed, newest first. -/
def expectedActionHistory (c : FullActionController) (initial first : Position) :
    List Recorded → (List (Recorded × Position) → ℝ) → ℝ :=
  List.rec (fun f => f []) (fun reading _ previous f =>
    previous fun tail =>
      policyExpectation (c.action initial first tail reading) fun a =>
        f ((reading, a) :: tail))

private theorem expectation_mem_Icc {X : Type*} [Fintype X]
    (p : stdSimplex ℝ X) (f : X → ℝ) {lo hi : ℝ} (hf : ∀ x, f x ∈ Set.Icc lo hi) :
    policyExpectation p f ∈ Set.Icc lo hi := by
  simpa only [policyExpectation, smul_eq_mul] using
    (convex_Icc lo hi).sum_mem (t := Finset.univ) (w := fun x => p x) (z := f)
      (fun x _ => p.property.1 x) p.property.2 (fun x _ => hf x)

theorem expectedActionHistory_mem_Icc (c : FullActionController) (initial first : Position)
    (readings : List Recorded) (f : List (Recorded × Position) → ℝ) {lo hi : ℝ}
    (hf : ∀ tail, tail.map Prod.fst = readings → f tail ∈ Set.Icc lo hi) :
    expectedActionHistory c initial first readings f ∈ Set.Icc lo hi := by
  induction readings generalizing f with
  | nil => exact hf [] rfl
  | cons reading readings ih =>
    apply ih
    intro tail ht
    apply expectation_mem_Icc
    intro a
    exact hf ((reading, a) :: tail) (congrArg (reading :: ·) ht)

/-- Success after a fixed numerical record, averaging the exhibited action history law. -/
def FullActionController.score (c : FullActionController) (initial : Position) : List Recorded → ℝ
  | [] => c.initialAction initial initial
  | reading :: readings =>
    policyExpectation (c.initialAction initial) fun first =>
      expectedActionHistory c initial first readings fun tail =>
        ∑ j, beliefOf (known initial (reading :: readings)) j *
          c.action initial first tail reading j

private theorem beliefOf_nonneg (k : Option Position) (j : Position) : 0 ≤ beliefOf k j := by
  cases k with
  | none => norm_num [beliefOf, uniformBelief]
  | some _ =>
    simp only [beliefOf, pointBelief]
    split <;> norm_num

theorem fullActionController_score_mem (c : FullActionController) (initial : Position)
    (readings : List Recorded) :
    c.score initial readings ∈ Set.Icc 0 (tagScore (recordedTags readings)) := by
  cases readings with
  | nil =>
    refine ⟨(c.initialAction initial).property.1 initial, ?_⟩
    change c.initialAction initial initial ≤ 1
    rw [← (c.initialAction initial).property.2]
    exact Finset.single_le_sum (fun j _ => (c.initialAction initial).property.1 j)
      (Finset.mem_univ _)
  | cons reading readings =>
    apply expectation_mem_Icc
    intro first
    apply expectedActionHistory_mem_Icc
    intro tail _
    let k := known initial (reading :: readings)
    let p := c.action initial first tail reading
    exact ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (beliefOf_nonneg k j) (p.property.1 j)),
      (guess_le_best k _ p.property.1 p.property.2).trans_eq (bestGuess_score initial _)⟩

/-- The observation-only maximizing decoder is available also in the larger class. -/
def fullActionOptimal : FullActionController where
  initialAction initial := ⟨pointBelief initial, fun j => beliefOf_nonneg (some initial) j,
    sum_pointBelief initial⟩
  action initial _ tail reading :=
    ⟨fullOptimal.guess initial (reading :: tail.map Prod.fst), fullOptimal.guess_nonneg initial _,
      fullOptimal.guess_sum initial _⟩

theorem fullActionOptimal_score (initial : Position) (readings : List Recorded) :
    fullActionOptimal.score initial readings = tagScore (recordedTags readings) := by
  cases readings with
  | nil =>
    change pointBelief initial initial = 1
    simp [pointBelief]
  | cons reading readings =>
    let v := tagScore (recordedTags (reading :: readings))
    have hv : fullActionOptimal.score initial (reading :: readings) ∈ Set.Icc v v := by
      apply expectation_mem_Icc
      intro first
      apply expectedActionHistory_mem_Icc
      intro tail ht
      change (∑ j, beliefOf (known initial (reading :: readings)) j *
        fullOptimal.guess initial (reading :: tail.map Prod.fst) j) ∈ Set.Icc v v
      rw [ht]
      exact ⟨(fullOptimal_score initial _).ge, (fullOptimal_score initial _).le⟩
    exact le_antisymm hv.2 hv.1

/-- Exact stage value for the full history with past actions. Numerical readings have the same
law as in the observation-only benchmark, because actions do not affect the sensor. -/
def fullActionReward (s : Sensor) (c : FullActionController) (n : ℕ) : ℝ :=
  expected s n fun h => (∑ initial, expectedRecordings h (c.score initial)) / 3

private theorem expectedRecordings_nonneg_of_pointwise (h : List Tag)
    (f : List Recorded → ℝ) (hf : ∀ readings, 0 ≤ f readings) : 0 ≤ expectedRecordings h f := by
  induction h generalizing f with
  | nil => exact hf []
  | cons tag tail ih =>
    exact ih _ fun l => Finset.sum_nonneg fun o _ => mul_nonneg (codeWeight_nonneg tag o) (hf _)

theorem fullActionReward_mem (s : Sensor) (c : FullActionController) (n : ℕ) :
    fullActionReward s c n ∈ Set.Icc 0 (benchmarkReward s n) := by
  constructor
  · rw [← expected_const s n 0]
    exact expected_mono s n fun h => div_nonneg (Finset.sum_nonneg fun i _ =>
      expectedRecordings_nonneg_of_pointwise h (c.score i) fun l =>
        (fullActionController_score_mem c i l).1) (by norm_num)
  · rw [← expected_tagScore]
    apply expected_mono
    intro h
    calc
      _ ≤ (∑ _ : Position, tagScore h) / 3 := by
        gcongr with i
        apply expectedRecordings_le
        intro l hl
        simpa only [hl] using (fullActionController_score_mem c i l).2
      _ = _ := by simp

theorem fullActionReward_attained (s : Sensor) (n : ℕ) :
    fullActionReward s fullActionOptimal n = benchmarkReward s n := by
  rw [← expected_tagScore]
  unfold fullActionReward
  congr 1
  funext h
  have hs (initial : Position) :
      expectedRecordings h (fullActionOptimal.score initial) = tagScore h :=
    expectedRecordings_eq h _ _ fun l hl => by
      simpa only [hl] using fullActionOptimal_score initial l
  simp_rw [hs]
  simp

def fullActionValue (s : Sensor) (γ : ℝ) (c : FullActionController) : ℝ :=
  ∑' n, γ ^ n * fullActionReward s c n

theorem fullActionOptimal_value (s : Sensor) {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    IsGreatest (Set.range (fullActionValue s γ)) (benchmark s γ) := by
  refine ⟨⟨fullActionOptimal, ?_⟩, ?_⟩
  · simp only [fullActionValue, fullActionReward_attained, benchmark]
  · rintro _ ⟨c, rfl⟩
    apply Summable.tsum_le_tsum
    · exact fun n => mul_le_mul_of_nonneg_left (fullActionReward_mem s c n).2 (pow_nonneg hγ.1 _)
    · exact discounted_summable hγ fun n => ⟨(fullActionReward_mem s c n).1,
        (fullActionReward_mem s c n).2.trans (benchmark_mem s n).2⟩
    · exact discounted_summable hγ (benchmark_mem s)

theorem exact_gap_with_past_actions (s : Sensor) {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    IsGreatest (Set.range (fullActionValue s γ)) (benchmark s γ) ∧
    IsGreatest (Set.range (value s γ)) (value s γ optimal) ∧
    benchmark s γ - value s γ optimal =
      (1 + γ * s.b / (1 - γ)) *
        ((γ * s.r) * (1 - (γ * s.r) / 3) / (3 * (1 - γ * s.r) * (1 - 2 * (γ * s.r) / 3))) :=
  ⟨fullActionOptimal_value s hγ, (exact_gap s hγ).2⟩

end

end ThreePositionMemory

import ThreePositionMemory.Discount
import ThreePositionMemory.FullHistory

open scoped BigOperators

namespace ThreePositionMemory

noncomputable section

/-- The expectation over recorded values for a fixed list of sensor tags. -/
def expectedRecordings : List Tag → (List Recorded → ℝ) → ℝ :=
  List.rec (fun f => f []) (fun tag _ previous f =>
    previous (fun h => ∑ o, codeWeight tag o * f ((tag,o) :: h)))

theorem expectedRecordings_cons (tag : Tag) (h : List Tag) (f : List Recorded → ℝ) :
    expectedRecordings (tag :: h) f = expectedRecordings h (fun tail =>
      ∑ o, codeWeight tag o * f ((tag,o) :: tail)) :=
  rfl

theorem expectedRecordings_const (h : List Tag) (v : ℝ) :
    expectedRecordings h (fun _ => v) = v := by
  induction h with
  | nil => rfl
  | cons tag tail ih =>
    simp only [expectedRecordings_cons, ← Finset.sum_mul, sum_codeWeight, one_mul, ih]

theorem expectedRecordings_le (h : List Tag) (f : List Recorded → ℝ) (v : ℝ)
    (hf : ∀ l, recordedTags l = h → f l ≤ v) : expectedRecordings h f ≤ v := by
  induction h generalizing f with
  | nil => exact hf [] rfl
  | cons tag tail ih =>
    apply ih
    intro l hl
    calc
      _ ≤ ∑ o, codeWeight tag o * v := by
        apply Finset.sum_le_sum
        intro o _
        apply mul_le_mul_of_nonneg_left _ (codeWeight_nonneg tag o)
        exact hf ((tag,o) :: l) (congrArg (tag :: ·) hl)
      _ = v := by rw [← Finset.sum_mul, sum_codeWeight, one_mul]

theorem expectedRecordings_eq (h : List Tag) (f : List Recorded → ℝ) (v : ℝ)
    (hf : ∀ l, recordedTags l = h → f l = v) : expectedRecordings h f = v := by
  induction h generalizing f with
  | nil => exact hf [] rfl
  | cons tag tail ih =>
    apply ih
    intro l hl
    have hf' (o : Position) : f ((tag,o) :: l) = v :=
      hf ((tag,o) :: l) (congrArg (tag :: ·) hl)
    simp_rw [hf', ← Finset.sum_mul, sum_codeWeight, one_mul]

/-- A decoder using the initial beacon and all recorded readings. Past actions carry no
    additional information in this action-independent observation model. -/
structure FullController where
  guess : Position → List Recorded → Position → ℝ
  guess_nonneg : ∀ initial h i, 0 ≤ guess initial h i
  guess_sum : ∀ initial h, ∑ i, guess initial h i = 1

def fullOptimal : FullController where
  guess initial h i := pointBelief (bestGuess (known initial h)) i
  guess_nonneg := fun _ _ _ => by unfold pointBelief; split <;> norm_num
  guess_sum := fun _ _ => sum_pointBelief _

def FullController.score (c : FullController) (initial : Position) (h : List Recorded) : ℝ :=
  ∑ j, beliefOf (known initial h) j * c.guess initial h j

def tagScore : List Tag → ℝ
  | [] => 1
  | tag :: tail => fullScore tag (age tail)

theorem bestGuess_score (initial : Position) (h : List Recorded) :
    beliefOf (known initial h) (bestGuess (known initial h)) =
      tagScore (recordedTags h) := by
  cases h with
  | nil => simp [known, bestGuess, beliefOf, pointBelief, tagScore, recordedTags]
  | cons head tail =>
    rcases head with ⟨tag,o⟩
    exact score_eq_of_reading initial tag o tail

theorem fullController_score_le (c : FullController) (initial : Position) (h : List Recorded) :
    c.score initial h ≤ tagScore (recordedTags h) := by
  rw [← bestGuess_score initial h]
  exact guess_le_best _ _ (c.guess_nonneg initial h) (c.guess_sum initial h)

theorem fullOptimal_score (initial : Position) (h : List Recorded) :
    fullOptimal.score initial h = tagScore (recordedTags h) := by
  rw [← bestGuess_score initial h]
  simp [FullController.score, fullOptimal, pointBelief]

/-- Initial beacon is uniform. Subsequent tags and recorded values are integrated separately. -/
def fullReward (s : Sensor) (c : FullController) (n : ℕ) : ℝ :=
  expected s n (fun h => (∑ initial, expectedRecordings h (c.score initial))/3)

theorem expected_nil_zero (s : Sensor) (n : ℕ) (f g : List Tag → ℝ)
    (hfg : ∀ l, l.length = n → f l = g l) :
    expected s n f = expected s n g := by
  induction n generalizing f g with
  | zero => exact hfg [] rfl
  | succ n ih =>
    apply ih
    intro l hl
    apply Finset.sum_congr rfl
    intro tag _
    rw [hfg (tag :: l) (congrArg Nat.succ hl)]

theorem expected_tagScore (s : Sensor) (n : ℕ) :
    expected s n tagScore = benchmarkReward s n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold benchmarkReward
    apply expected_nil_zero
    intro l hl
    cases l with
    | nil => simp at hl
    | cons tag tail => rfl

theorem fullReward_le (s : Sensor) (c : FullController) (n : ℕ) :
    fullReward s c n ≤ benchmarkReward s n := by
  rw [← expected_tagScore]
  apply expected_mono
  intro h
  calc
    _ ≤ (∑ _ : Position, tagScore h)/3 := by
      gcongr with initial
      apply expectedRecordings_le
      intro l hl
      simpa only [hl] using fullController_score_le c initial l
    _ = _ := by simp

theorem fullReward_attained (s : Sensor) (n : ℕ) :
    fullReward s fullOptimal n = benchmarkReward s n := by
  rw [← expected_tagScore]
  unfold fullReward
  congr 1
  funext h
  have hs (initial : Position) : expectedRecordings h (fullOptimal.score initial) = tagScore h :=
    expectedRecordings_eq h _ _ fun l hl => by simpa only [hl] using fullOptimal_score initial l
  simp_rw [hs]
  simp

def fullValue (s : Sensor) (γ : ℝ) (c : FullController) : ℝ :=
  ∑' n, γ^n * fullReward s c n

theorem fullReward_nonneg (s : Sensor) (c : FullController) (n : ℕ) :
    0 ≤ fullReward s c n := by
  have hn (initial : Position) (h : List Recorded) : 0 ≤ c.score initial h := by
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg _ (c.guess_nonneg _ _ _)
    cases known initial h <;> norm_num [beliefOf, pointBelief, uniformBelief]
    split <;> norm_num
  have hr (h : List Tag) (initial : Position) : 0 ≤ expectedRecordings h (c.score initial) := by
    induction h with
    | nil => exact hn _ _
    | cons tag tail ih =>
      have hgeneral (f : List Recorded → ℝ) (hf : ∀ l, 0 ≤ f l) :
          0 ≤ expectedRecordings tail f := by
        clear ih
        induction tail generalizing f with
        | nil => exact hf []
        | cons tag' tail' ih' =>
          exact ih' _ fun l => Finset.sum_nonneg fun o _ =>
            mul_nonneg (codeWeight_nonneg tag' o) (hf _)
      exact hgeneral _ fun l => Finset.sum_nonneg fun o _ =>
        mul_nonneg (codeWeight_nonneg tag o) (hn _ _)
  rw [← expected_const s n 0]
  exact expected_mono s n fun h =>
    div_nonneg (Finset.sum_nonneg fun i _ => hr h i) (by norm_num)

theorem full_optimal_value (s : Sensor) {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    IsGreatest (Set.range (fullValue s γ)) (benchmark s γ) := by
  refine ⟨⟨fullOptimal, ?_⟩, ?_⟩
  · simp only [fullValue, fullReward_attained, benchmark]
  · rintro _ ⟨c,rfl⟩
    apply Summable.tsum_le_tsum
    · exact fun n => mul_le_mul_of_nonneg_left (fullReward_le s c n) (pow_nonneg hγ.1 _)
    · exact discounted_summable hγ fun n =>
        ⟨fullReward_nonneg s c n, (fullReward_le s c n).trans (benchmark_mem s n).2⟩
    · exact discounted_summable hγ (benchmark_mem s)

/-- The closed-form difference of the two attained optima. -/
theorem exact_gap (s : Sensor) {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    IsGreatest (Set.range (fullValue s γ)) (benchmark s γ) ∧
    IsGreatest (Set.range (value s γ)) (value s γ optimal) ∧
    benchmark s γ - value s γ optimal =
      (1+γ*s.b/(1-γ)) *
      ((γ*s.r)*(1-(γ*s.r)/3)/(3*(1-γ*s.r)*(1-2*(γ*s.r)/3))) :=
  ⟨full_optimal_value s hγ, optimal_value s hγ, benchmark_sub_optimal hγ s⟩

end

end ThreePositionMemory

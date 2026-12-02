import ThreePositionMemory.History

open scoped BigOperators

namespace ThreePositionMemory

noncomputable section

abbrev Belief := Position → ℝ

/-- A recorded value is the position, the increment, or the fixed erasure code 0. -/
def Tag.code (tag : Tag) (j d : Position) : Position :=
  match tag with
  | .beacon => j
  | .odometry => d
  | .erasedBeacon | .erasedOdometry => 0

/-- Joint mass of the next position and a recorded value, given a tag and an old belief. -/
def observationMass (tag : Tag) (a : Belief) (o j : Position) : ℝ :=
  ∑ d, if tag.code j d = o then a (j-d)/3 else 0

def pointBelief (j : Position) : Belief := fun i => if i = j then 1 else 0

def uniformBelief : Belief := fun _ => 1/3

def beliefOf : Option Position → Belief
  | none => uniformBelief
  | some j => pointBelief j

def Tag.known (tag : Tag) (o : Position) (j : Option Position) : Option Position :=
  match tag with
  | .beacon => some o
  | .odometry => j.map (· + o)
  | .erasedBeacon | .erasedOdometry => none

def codeWeight (tag : Tag) (o : Position) : ℝ :=
  match tag with
  | .beacon | .odometry => 1/3
  | .erasedBeacon | .erasedOdometry => if o = 0 then 1 else 0

@[simp] theorem sum_pointBelief (j : Position) : ∑ i, pointBelief j i = 1 := by
  simp [pointBelief]

@[simp] theorem sum_beliefOf (k : Option Position) : ∑ i, beliefOf k i = 1 := by
  cases k <;> norm_num [beliefOf, uniformBelief]

theorem codeWeight_nonneg (tag : Tag) (o : Position) : 0 ≤ codeWeight tag o := by
  cases tag <;> norm_num [codeWeight] <;> split <;> norm_num

theorem sum_codeWeight (tag : Tag) : ∑ o, codeWeight tag o = 1 := by
  cases tag <;> norm_num [codeWeight]

/-- Exact Bayes factorization for every recorded symbol, including impossible ones. -/
theorem observationMass_factor (tag : Tag) (k : Option Position) (o j : Position) :
    observationMass tag (beliefOf k) o j =
      codeWeight tag o * beliefOf (tag.known o k) j := by
  have hsum : (∑ d, beliefOf k (j-d)/3) = 1/3 := by
    rw [← Finset.sum_div, sum_neg_shift, sum_beliefOf]
  cases tag with
  | beacon =>
    by_cases h : j = o
    · change (∑ d, if j = o then beliefOf k (j-d)/3 else 0) =
        (1/3) * (if j = o then 1 else 0)
      simp only [if_pos h, mul_one]
      exact hsum
    · simp [observationMass, Tag.code, codeWeight, Tag.known, beliefOf, pointBelief, h]
  | odometry =>
    change (∑ d, if d = o then beliefOf k (j-d)/3 else 0) =
      (1/3) * beliefOf (k.map (· + o)) j
    rw [Finset.sum_ite_eq' Finset.univ o]
    simp only [Finset.mem_univ, if_true]
    cases k with
    | none => norm_num [beliefOf, uniformBelief]
    | some i =>
      have h : j-o=i ↔ j=i+o := sub_eq_iff_eq_add
      change (if j-o=i then 1 else 0)/3 = (1/3) * (if j=i+o then 1 else 0)
      by_cases hi : j = i+o
      · norm_num [hi, h.mpr hi]
      · have hj : j - o ≠ i := fun he => hi (h.mp he)
        norm_num [hi, hj]
  | erasedBeacon =>
    change (∑ d, if (0 : Position) = o then beliefOf k (j-d)/3 else 0) =
      (if o = 0 then 1 else 0) * (1/3)
    by_cases h : o = 0
    · simp only [if_pos h, if_pos h.symm, one_mul]
      exact hsum
    · simp [h, Ne.symm h]
  | erasedOdometry =>
    change (∑ d, if (0 : Position) = o then beliefOf k (j-d)/3 else 0) =
      (if o = 0 then 1 else 0) * (1/3)
    by_cases h : o = 0
    · simp only [if_pos h, if_pos h.symm, one_mul]
      exact hsum
    · simp [h, Ne.symm h]

abbrev Recorded := Tag × Position

def recordedTags (h : List Recorded) : List Tag := h.map Prod.fst

/-- The recursion is newest first and begins at the time-zero reliable beacon. -/
def known (initial : Position) : List Recorded → Option Position :=
  List.rec (some initial) (fun reading _ previous => reading.1.known reading.2 previous)

theorem known_iff_age (initial : Position) (h : List Recorded) :
    (known initial h).isSome = (age (recordedTags h)).isSome := by
  induction h with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨tag,o⟩
    cases tag with
    | beacon => rfl
    | odometry => simpa [known, Tag.known, recordedTags, age, Tag.advance] using ih
    | erasedBeacon => rfl
    | erasedOdometry => rfl

/-- A position-independent likelihood factors through the observation transition. -/
theorem observationMass_smul (tag : Tag) (c : ℝ) (a : Belief) (o j : Position) :
    observationMass tag (fun i => c * a i) o j = c * observationMass tag a o j := by
  rw [observationMass, observationMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> ring

/-- Unnormalized position mass given a recorded trace and its fixed tags. -/
def recordedMass (initial : Position) : List Recorded → Belief :=
  List.rec (pointBelief initial) (fun reading _ previous =>
    observationMass reading.1 previous reading.2)

def traceWeight : List Recorded → ℝ :=
  List.rec 1 (fun reading _ previous => codeWeight reading.1 reading.2 * previous)

theorem recordedMass_factor (initial : Position) (h : List Recorded) (j : Position) :
    recordedMass initial h j = traceWeight h * beliefOf (known initial h) j := by
  induction h generalizing j with
  | nil => simp [recordedMass, traceWeight, beliefOf, known]
  | cons head tail ih =>
    rcases head with ⟨tag,o⟩
    change observationMass tag (recordedMass initial tail) o j = _
    have hm : observationMass tag (recordedMass initial tail) o j =
        traceWeight tail * observationMass tag (beliefOf (known initial tail)) o j := by
      rw [observationMass, observationMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      split
      · rw [ih]; ring
      · ring
    rw [hm, observationMass_factor]
    simp only [traceWeight, known]
    ring

def bestGuess (k : Option Position) : Position := k.getD 0

theorem score_eq_of_reading (initial : Position) (tag : Tag) (o : Position)
    (h : List Recorded) :
    beliefOf (known initial ((tag,o) :: h)) (bestGuess (known initial ((tag,o) :: h))) =
      fullScore tag (age (recordedTags h)) := by
  have hk := known_iff_age initial h
  cases tag with
  | beacon => simp [known, Tag.known, bestGuess, beliefOf, pointBelief, fullScore]
  | odometry =>
    unfold fullScore
    rw [← hk]
    change beliefOf ((known initial h).map (· + o))
      (bestGuess ((known initial h).map (· + o))) =
        if (known initial h).isSome then 1 else 1/3
    cases known initial h <;> simp [bestGuess, beliefOf, pointBelief, uniformBelief]
  | erasedBeacon => rfl
  | erasedOdometry => rfl

theorem guess_le_best (k : Option Position) (a : Position → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    (∑ i, beliefOf k i * a i) ≤ beliefOf k (bestGuess k) := by
  cases k with
  | none => simp [beliefOf, uniformBelief, ← Finset.mul_sum, hs]
  | some j =>
    have h : a j ≤ 1 := hs ▸ Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ j)
    simpa [beliefOf, bestGuess, pointBelief] using h

theorem traceWeight_nonneg (h : List Recorded) : 0 ≤ traceWeight h := by
  induction h with
  | nil => exact zero_le_one
  | cons head tail ih =>
    rcases head with ⟨tag,o⟩
    exact mul_nonneg (codeWeight_nonneg tag o) ih

/-- Best conditional success for any trace-dependent stochastic action. -/
theorem trace_guess_le (initial : Position) (tag : Tag) (o : Position) (h : List Recorded)
    (a : Position → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    (∑ j, recordedMass initial ((tag,o) :: h) j * a j) ≤
      traceWeight ((tag,o) :: h) * fullScore tag (age (recordedTags h)) := by
  simp_rw [recordedMass_factor, mul_assoc, ← Finset.mul_sum, ← score_eq_of_reading initial tag o h]
  exact mul_le_mul_of_nonneg_left (guess_le_best _ _ ha hs) (traceWeight_nonneg _)

/-- The decoder that retains its full trace attains the conditional benchmark. -/
theorem trace_guess_attained (initial : Position) (tag : Tag) (o : Position)
    (h : List Recorded) :
    recordedMass initial ((tag,o) :: h) (bestGuess (known initial ((tag,o) :: h))) =
      traceWeight ((tag,o) :: h) * fullScore tag (age (recordedTags h)) := by
  rw [recordedMass_factor, score_eq_of_reading]

/-- An action likelihood after the current reading, given the preceding actions and readings. -/
abbrev ActionLikelihood := Position → List (Recorded × Position) → Recorded → Position → ℝ

/-- Unnormalized position mass of the joint observation and chosen-action trace. -/
def actionTraceMass (policy : ActionLikelihood) (initial : Position) :
    List (Recorded × Position) → Belief :=
  List.rec (pointBelief initial) (fun node tail previous j =>
    policy initial tail node.1 node.2 *
      observationMass node.1.1 previous node.1.2 j)

def actionTraceWeight (policy : ActionLikelihood) (initial : Position) :
    List (Recorded × Position) → ℝ :=
  List.rec 1 (fun node tail previous =>
    policy initial tail node.1 node.2 * (previous * codeWeight node.1.1 node.1.2))

/-- Conditioning additionally on the previous actions does not change the posterior. -/
theorem actionTraceMass_factor (policy : ActionLikelihood) (initial : Position)
    (h : List (Recorded × Position)) (j : Position) :
    actionTraceMass policy initial h j =
      actionTraceWeight policy initial h * beliefOf (known initial (h.map Prod.fst)) j := by
  induction h generalizing j with
  | nil => simp [actionTraceMass, actionTraceWeight, known, beliefOf]
  | cons node tail ih =>
    change policy initial tail node.1 node.2 *
      observationMass node.1.1 (actionTraceMass policy initial tail) node.1.2 j = _
    rw [show actionTraceMass policy initial tail = _ from funext ih, observationMass_smul,
      observationMass_factor]
    rw [← mul_assoc (actionTraceWeight policy initial tail), ← mul_assoc]
    rfl

end

end ThreePositionMemory

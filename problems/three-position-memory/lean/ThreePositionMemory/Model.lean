import ThreePositionMemory.Attainment

open scoped BigOperators

namespace ThreePositionMemory

noncomputable section

/-- Each constructor specifies a mode and its independent reliability flag. -/
inductive Tag where
  | beacon | odometry | erasedBeacon | erasedOdometry
  deriving DecidableEq

instance : Fintype Tag where
  elems := {.beacon, .odometry, .erasedBeacon, .erasedOdometry}
  complete x := by cases x <;> simp

def Tag.reading (tag : Tag) (j d : Position) : Reading :=
  match tag with
  | .beacon => .beacon j
  | .odometry => .odometry d
  | .erasedBeacon => .erased true
  | .erasedOdometry => .erased false

def tagWeight (q p : ℝ) : Tag → ℝ
  | .beacon => q*(1-p)
  | .odometry => (1-q)*(1-p)
  | .erasedBeacon => q*p
  | .erasedOdometry => (1-q)*p

theorem sum_tag (f : Tag → ℝ) :
    ∑ tag, f tag = f .beacon + f .odometry + f .erasedBeacon + f .erasedOdometry := by
  have hu : (Finset.univ : Finset Tag) = {.beacon, .odometry, .erasedBeacon, .erasedOdometry} := by
    ext tag
    cases tag <;> simp
  rw [hu]
  simp
  ring

theorem tagWeight_nonneg {q p : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (tag : Tag) : 0 ≤ tagWeight q p tag := by
  cases tag
  · exact mul_nonneg hq.1 (sub_nonneg.mpr hp.2)
  · exact mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hp.2)
  · exact mul_nonneg hq.1 hp.1
  · exact mul_nonneg (sub_nonneg.mpr hq.2) hp.1

theorem sum_tagWeight (q p : ℝ) : ∑ tag, tagWeight q p tag = 1 := by
  rw [sum_tag]
  simp only [tagWeight]
  ring

/-- The marginal probability of a given bit before a fresh increment. -/
def marginal (a : Channel) (z : Bool) : ℝ := (∑ i, bitWeight a z i) / 3

theorem marginal_nonneg {a : Channel} (ha : Valid a) (z : Bool) : 0 ≤ marginal a z :=
  div_nonneg (Finset.sum_nonneg fun i _ => bitWeight_nonneg ha z i) (by norm_num)

theorem sum_marginal (a : Channel) : ∑ z : Bool, marginal a z = 1 := by
  unfold marginal
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [sum_bitWeight]
  norm_num

/-- The previous position conditional on current position j and increment d is j-d. -/
def pushChannel (step : ControllerStep) (tag : Tag) (a : Channel) (j : Position) : ℝ :=
  3 * ∑ d, ∑ z : Bool, cleanMass a (j-d) z d * step.writeZero z (tag.reading j d)

theorem push_odometry (step : ControllerStep) (a : Channel) :
    pushChannel step .odometry a = cleanTransition step a := rfl

theorem sum_neg_shift (f : Position → ℝ) (j : Position) :
    (∑ d, f (j-d)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.subLeft j) f

theorem sum_joint_position (a : Channel) (z : Bool) (j : Position) :
    (∑ d, cleanMass a (j-d) z d) = marginal a z / 3 := by
  simp only [cleanMass, ← Finset.sum_div, sum_neg_shift, marginal]
  ring

theorem push_position_only (step : ControllerStep) (tag : Tag) (a : Channel)
    (j : Position) (y : Reading) (hy : ∀ d, tag.reading j d = y) :
    pushChannel step tag a j = ∑ z : Bool, marginal a z * step.writeZero z y := by
  unfold pushChannel
  simp_rw [hy]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.sum_mul, sum_joint_position]
  ring

theorem push_valid (step : ControllerStep) (tag : Tag) {a : Channel} (ha : Valid a) :
    Valid (pushChannel step tag a) := by
  have h (y : Reading) :
      (∑ z : Bool, marginal a z * step.writeZero z y) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun z _ =>
      mul_nonneg (marginal_nonneg ha z) (step.writeZero_mem z y).1, ?_⟩
    calc
      _ ≤ ∑ z : Bool, marginal a z := Finset.sum_le_sum fun z _ =>
        mul_le_of_le_one_right (marginal_nonneg ha z) (step.writeZero_mem z y).2
      _ = 1 := sum_marginal a
  intro j
  cases tag
  · rw [push_position_only step .beacon a j (.beacon j) (fun _ => rfl)]
    exact h _
  · exact cleanTransition_valid step ha j
  · rw [push_position_only step .erasedBeacon a j (.erased true) (fun _ => rfl)]
    exact h _
  · rw [push_position_only step .erasedOdometry a j (.erased false) (fun _ => rfl)]
    exact h _

/-- Success computed by summing over current position, increment and old bit. -/
def stageSuccess (step : ControllerStep) (tag : Tag) (a : Channel) : ℝ :=
  ∑ j, ∑ d, ∑ z : Bool, cleanMass a (j-d) z d * step.action z (tag.reading j d) j

theorem stage_odometry (step : ControllerStep) (a : Channel) :
    stageSuccess step .odometry a = cleanSuccess step a := by
  unfold stageSuccess cleanSuccess
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  symm
  simpa [Tag.reading] using sum_shift
    (fun j => cleanMass a (j-d) z d * step.action z (.odometry d) j) d

theorem stage_position_only (step : ControllerStep) (tag : Tag) (a : Channel)
    (reading : Position → Reading) (h : ∀ j d, tag.reading j d = reading j) :
    stageSuccess step tag a =
      ∑ j, ∑ z : Bool, (marginal a z / 3) * step.action z (reading j) j := by
  unfold stageSuccess
  simp_rw [h]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.sum_mul, sum_joint_position]

theorem ControllerStep.action_le_one (step : ControllerStep) (z : Bool) (y : Reading)
    (j : Position) : step.action z y j ≤ 1 := by
  rw [← step.action_sum z y]
  exact Finset.single_le_sum (fun i _ => step.action_nonneg z y i) (Finset.mem_univ j)

theorem stage_beacon_le (step : ControllerStep) {a : Channel} (ha : Valid a) :
    stageSuccess step .beacon a ≤ 1 := by
  rw [stage_position_only step .beacon a Reading.beacon (fun _ _ => rfl)]
  have term (j : Position) :
      (∑ z : Bool, marginal a z / 3 * step.action z (.beacon j) j) ≤ 1/3 := by
    calc
      _ ≤ ∑ z : Bool, marginal a z / 3 := Finset.sum_le_sum fun z _ =>
        mul_le_of_le_one_right (div_nonneg (marginal_nonneg ha z) (by norm_num))
          (step.action_le_one z _ j)
      _ = _ := by rw [← Finset.sum_div, sum_marginal]
  exact (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => term j).trans (by norm_num)

theorem stage_erased_eq (step : ControllerStep) (a : Channel) (mode : Bool) :
    stageSuccess step (if mode then .erasedBeacon else .erasedOdometry) a = 1/3 := by
  have h (j d : Position) :
      (if mode then Tag.erasedBeacon else Tag.erasedOdometry).reading j d = .erased mode := by
    cases mode <;> rfl
  rw [stage_position_only step _ a (fun _ => .erased mode) h, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, step.action_sum, mul_one, ← Finset.sum_div, sum_marginal]

theorem erased_channel_constant (step : ControllerStep) (a : Channel) (mode : Bool) :
    pushChannel step (if mode then .erasedBeacon else .erasedOdometry) a =
      fun _ => ∑ z : Bool, marginal a z * step.writeZero z (.erased mode) := by
  funext j
  apply push_position_only
  intro d
  cases mode <;> rfl

theorem optimal_beacon_channel (a : Channel) :
    pushChannel optimalStep .beacon a = symmetric 1 0 := by
  funext j
  rw [push_position_only optimalStep .beacon a j (.beacon j) (fun _ => rfl)]
  simp only [optimalStep_writeZero, write, bne_iff_ne, symmetric]
  by_cases h : j = 0
  · have hm := sum_marginal a
    rw [Fintype.sum_bool] at hm
    simpa [h] using hm
  · simp [h]

theorem optimal_beacon_success (a : Channel) : stageSuccess optimalStep .beacon a = 1 := by
  rw [stage_position_only optimalStep .beacon a Reading.beacon (fun _ _ => rfl)]
  have term (j : Position) :
      (∑ z : Bool, marginal a z / 3 * optimalStep.action z (.beacon j) j) = 1/3 := by
    change (∑ z : Bool, marginal a z / 3 * (if j = j then 1 else 0)) = _
    simp only [if_true, mul_one]
    rw [← Finset.sum_div, sum_marginal]
  simp_rw [term]
  norm_num

theorem constant_cleanTransition (step : ControllerStep) (v : ℝ) :
    ∃ w, cleanTransition step (fun _ => v) = fun _ => w := by
  exact ⟨_, funext fun j => cleanTransition_eq step _ j⟩

theorem constant_cleanSuccess (step : ControllerStep) (v : ℝ) :
    cleanSuccess step (fun _ => v) = 1/3 := by
  unfold cleanSuccess
  have term (d : Position) (z : Bool) :
      (∑ i, cleanMass (fun _ => v) i z d * step.action z (.odometry d) (i+d)) =
        (if z then 1-v else v) / 9 := by
    change (∑ i, ((if z then 1-v else v) / 9) * step.action z (.odometry d) (i+d)) = _
    rw [← Finset.mul_sum, sum_shift, step.action_sum, mul_one]
  simp_rw [term]
  norm_num [Fintype.sum_bool]
  ring

end

end ThreePositionMemory

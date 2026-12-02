import ThreePositionMemory.Model

open scoped BigOperators

namespace ThreePositionMemory

noncomputable section

abbrev Age := Option ℕ

def Tag.advance (tag : Tag) (age : Age) : Age :=
  match tag with
  | .beacon => some 0
  | .odometry => age.map Nat.succ
  | .erasedBeacon | .erasedOdometry => none

def age : List Tag → Age :=
  List.rec (some 0) (fun tag _ previous => tag.advance previous)

def ChannelBound (a : Channel) (n : Age) : Prop :=
  match n with
  | some j => oscillation a ≤ (2/3 : ℝ)^j
  | none => ∃ v : ℝ, a = fun _ => v

def Attaining (a : Channel) (n : Age) : Prop :=
  match n with
  | some j => ∃ u v : ℝ, v ≤ u ∧ u-v = (2/3 : ℝ)^j ∧ a = symmetric u v
  | none => ∃ v : ℝ, a = fun _ => v

theorem push_channelBound (step : ControllerStep) (tag : Tag)
    {a : Channel} {n : Age} (ha : Valid a) (hb : ChannelBound a n) :
    ChannelBound (pushChannel step tag a) (tag.advance n) := by
  cases tag with
  | beacon =>
    change oscillation (pushChannel step .beacon a) ≤ (2/3 : ℝ)^0
    simpa using oscillation_le_one (push_valid step .beacon ha)
  | odometry =>
    rw [push_odometry]
    cases n with
    | none =>
      obtain ⟨v, hv⟩ := hb
      rw [hv]
      exact constant_cleanTransition step v
    | some j =>
      change oscillation a ≤ (2/3 : ℝ)^j at hb
      change oscillation (cleanTransition step a) ≤ (2/3 : ℝ)^(j+1)
      rw [pow_succ']
      exact (clean_contraction _ _).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  | erasedBeacon =>
    exact ⟨_, erased_channel_constant step a true⟩
  | erasedOdometry =>
    exact ⟨_, erased_channel_constant step a false⟩

theorem push_attaining (tag : Tag) {a : Channel} {n : Age} (h : Attaining a n) :
    Attaining (pushChannel optimalStep tag a) (tag.advance n) := by
  cases tag with
  | beacon =>
    rw [optimal_beacon_channel]
    exact ⟨1, 0, by norm_num, by norm_num, rfl⟩
  | odometry =>
    rw [push_odometry]
    cases n with
    | none =>
      obtain ⟨v, hv⟩ := h
      rw [hv]
      exact constant_cleanTransition optimalStep v
    | some j =>
      obtain ⟨u,v,hvu,hd,ha⟩ := h
      change Attaining (cleanTransition optimalStep a) (some (j+1))
      rw [ha, optimal_transition]
      exact ⟨_, _, by linarith, by rw [pow_succ', ← hd]; ring, rfl⟩
  | erasedBeacon =>
    exact ⟨_, erased_channel_constant optimalStep a true⟩
  | erasedOdometry =>
    exact ⟨_, erased_channel_constant optimalStep a false⟩

def fullScore (tag : Tag) (n : Age) : ℝ :=
  match tag with
  | .beacon => 1
  | .odometry => if n.isSome then 1 else 1/3
  | .erasedBeacon | .erasedOdometry => 1/3

def bitScore (tag : Tag) (n : Age) : ℝ :=
  match tag, n with
  | .beacon, _ => 1
  | .odometry, some j => (1 + (2/3 : ℝ)^j)/3
  | _, _ => 1/3

theorem stage_le_bitScore (step : ControllerStep) (tag : Tag) {a : Channel} {n : Age}
    (ha : Valid a) (hb : ChannelBound a n) :
    stageSuccess step tag a ≤ bitScore tag n := by
  cases tag with
  | beacon => exact stage_beacon_le step ha
  | odometry =>
    rw [stage_odometry]
    cases n with
    | none =>
      obtain ⟨v,hv⟩ := hb
      rw [hv, constant_cleanSuccess]
      exact le_rfl
    | some j =>
      change oscillation a ≤ (2/3 : ℝ)^j at hb
      exact (cleanSuccess_le _ _).trans (by change _ ≤ (1+(2/3 : ℝ)^j)/3; gcongr)
  | erasedBeacon =>
    exact (stage_erased_eq step a true).le
  | erasedOdometry =>
    exact (stage_erased_eq step a false).le

theorem stage_eq_bitScore (tag : Tag) {a : Channel} {n : Age} (h : Attaining a n) :
    stageSuccess optimalStep tag a = bitScore tag n := by
  cases tag with
  | beacon => exact optimal_beacon_success a
  | odometry =>
    rw [stage_odometry]
    cases n with
    | none =>
      obtain ⟨v,hv⟩ := h
      rw [hv, constant_cleanSuccess]
      rfl
    | some j =>
      obtain ⟨u,v,_,hd,ha⟩ := h
      rw [ha, optimal_success]
      change _ = (1+(2/3 : ℝ)^j)/3
      linarith
  | erasedBeacon => exact stage_erased_eq optimalStep a true
  | erasedOdometry => exact stage_erased_eq optimalStep a false

/-- Time zero is a reliable beacon. Initialization is itself allowed to depend on it. -/
structure Controller where
  initial : Channel
  initial_valid : Valid initial
  step : ℕ → ControllerStep

def initialChannel (c : Controller) (j : Position) : ℝ :=
  ∑ z : Bool, bitWeight c.initial z j * (c.step 0).writeZero z (.beacon j)

def initialSuccess (c : Controller) : ℝ :=
  ∑ j, ∑ z : Bool, bitWeight c.initial z j / 3 * (c.step 0).action z (.beacon j) j

theorem initial_valid (c : Controller) : Valid (initialChannel c) := by
  intro j
  refine ⟨Finset.sum_nonneg fun z _ => mul_nonneg
    (bitWeight_nonneg c.initial_valid z j) ((c.step 0).writeZero_mem z (.beacon j)).1, ?_⟩
  calc
    _ ≤ ∑ z : Bool, bitWeight c.initial z j := Finset.sum_le_sum fun z _ =>
      mul_le_of_le_one_right (bitWeight_nonneg c.initial_valid z j)
        ((c.step 0).writeZero_mem z (.beacon j)).2
    _ = 1 := sum_bitWeight _ _

theorem initialSuccess_le (c : Controller) : initialSuccess c ≤ 1 := by
  unfold initialSuccess
  have term (j : Position) :
      (∑ z : Bool, bitWeight c.initial z j / 3 * (c.step 0).action z (.beacon j) j) ≤ 1/3 := by
    calc
      _ ≤ ∑ z : Bool, bitWeight c.initial z j / 3 := Finset.sum_le_sum fun z _ =>
        mul_le_of_le_one_right (div_nonneg (bitWeight_nonneg c.initial_valid z j) (by norm_num))
          ((c.step 0).action_le_one z _ j)
      _ = _ := by rw [← Finset.sum_div, sum_bitWeight]
  exact (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => term j).trans (by norm_num)

def optimal : Controller := ⟨fun _ => 1, fun _ => by norm_num, fun _ => optimalStep⟩

theorem optimal_initialChannel : initialChannel optimal = symmetric 1 0 := by
  funext j
  unfold initialChannel
  simp only [optimal, optimalStep_writeZero, write, bne_iff_ne, symmetric]
  by_cases h : j = 0
  · rw [if_neg (not_not_intro h), if_pos h]
    simp [bitWeight]
  · rw [if_pos h, if_neg h]
    simp

theorem optimal_initialSuccess : initialSuccess optimal = 1 := by
  unfold initialSuccess
  have term (j : Position) :
      (∑ z : Bool, bitWeight optimal.initial z j / 3 *
        (optimal.step 0).action z (.beacon j) j) = 1/3 := by
    change (∑ z : Bool, bitWeight optimal.initial z j / 3 * (if j=j then 1 else 0)) = _
    simp only [if_true, mul_one]
    rw [← Finset.sum_div, sum_bitWeight]
  simp_rw [term]
  norm_num

/-- Tags are stored newest first. At length n the next stage is n+1. -/
def historyChannel (c : Controller) : List Tag → Channel :=
  List.rec (initialChannel c) (fun tag tail previous =>
    pushChannel (c.step (tail.length+1)) tag previous)

theorem history_valid (c : Controller) (h : List Tag) : Valid (historyChannel c h) := by
  induction h with
  | nil => exact initial_valid c
  | cons tag tail ih => exact push_valid _ _ ih

theorem history_channelBound (c : Controller) (h : List Tag) :
    ChannelBound (historyChannel c h) (age h) := by
  induction h with
  | nil => simpa [historyChannel, age, ChannelBound] using oscillation_le_one (initial_valid c)
  | cons tag tail ih => exact push_channelBound _ _ (history_valid c tail) ih

theorem history_attaining (h : List Tag) : Attaining (historyChannel optimal h) (age h) := by
  induction h with
  | nil => exact ⟨1, 0, by norm_num, by norm_num, optimal_initialChannel⟩
  | cons tag tail ih => exact push_attaining _ ih

end

end ThreePositionMemory

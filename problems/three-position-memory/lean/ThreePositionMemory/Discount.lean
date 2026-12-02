import ThreePositionMemory.History
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators

namespace ThreePositionMemory

noncomputable section

structure Sensor where
  beaconRate : ℝ
  erasureRate : ℝ
  beacon_mem : beaconRate ∈ Set.Icc (0 : ℝ) 1
  erasure_mem : erasureRate ∈ Set.Icc (0 : ℝ) 1

def Sensor.weight (s : Sensor) : Tag → ℝ := tagWeight s.beaconRate s.erasureRate

theorem Sensor.weight_nonneg (s : Sensor) (tag : Tag) : 0 ≤ s.weight tag :=
  tagWeight_nonneg s.beacon_mem s.erasure_mem tag

@[simp] theorem Sensor.weight_sum (s : Sensor) : ∑ tag, s.weight tag = 1 :=
  sum_tagWeight _ _

theorem Sensor.weight_le_one (s : Sensor) (tag : Tag) : s.weight tag ≤ 1 := by
  rw [← s.weight_sum]
  exact Finset.single_le_sum (fun x _ => s.weight_nonneg x) (Finset.mem_univ tag)

/-- Expected value over n independent tag draws, with the most recent first. -/
def expected (s : Sensor) : ℕ → (List Tag → ℝ) → ℝ :=
  Nat.rec (fun f => f []) (fun _ previous f =>
    previous (fun tail => ∑ tag, s.weight tag * f (tag :: tail)))

theorem expected_succ (s : Sensor) (n : ℕ) (f : List Tag → ℝ) :
    expected s (n+1) f = expected s n (fun tail => ∑ tag, s.weight tag * f (tag :: tail)) :=
  rfl

@[simp] theorem expected_const (s : Sensor) (n : ℕ) (v : ℝ) :
    expected s n (fun _ => v) = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expected_succ, ← Finset.sum_mul, s.weight_sum, one_mul, ih]

theorem expected_mono (s : Sensor) (n : ℕ) {f g : List Tag → ℝ}
    (h : ∀ l, f l ≤ g l) : expected s n f ≤ expected s n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    apply ih
    intro l
    exact Finset.sum_le_sum fun tag _ => mul_le_mul_of_nonneg_left (h _) (s.weight_nonneg tag)

theorem expected_add (s : Sensor) (n : ℕ) (f g : List Tag → ℝ) :
    expected s n (fun l => f l + g l) = expected s n f + expected s n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simpa only [expected_succ, mul_add, Finset.sum_add_distrib] using ih _ _

theorem expected_mul (s : Sensor) (n : ℕ) (c : ℝ) (f : List Tag → ℝ) :
    expected s n (fun l => c * f l) = c * expected s n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [expected_succ]
    have h (l : List Tag) : (∑ tag, s.weight tag * (c * f (tag :: l))) =
        c * ∑ tag, s.weight tag * f (tag :: l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro tag _
      ring
    simp only [h, ih]

theorem expected_sub (s : Sensor) (n : ℕ) (f g : List Tag → ℝ) :
    expected s n (fun l => f l - g l) = expected s n f - expected s n g := by
  have h (l : List Tag) : f l - g l = f l + (-1) * g l := by ring
  simp_rw [h, expected_add, expected_mul]
  ring

theorem stageSuccess_nonneg (step : ControllerStep) (tag : Tag) {a : Channel} (ha : Valid a) :
    0 ≤ stageSuccess step tag a := by
  unfold stageSuccess
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun d _ =>
    Finset.sum_nonneg fun z _ => mul_nonneg ?_ (step.action_nonneg _ _ _)
  exact div_nonneg (bitWeight_nonneg ha _ _) (by norm_num)

theorem bitScore_mem (tag : Tag) (n : Age) : bitScore tag n ∈ Set.Icc (0 : ℝ) 1 := by
  cases tag <;> cases n <;> try norm_num [bitScore]
  rename_i j
  have h₀ : 0 ≤ (2/3 : ℝ)^j := pow_nonneg (by norm_num) _
  have h₁ : (2/3 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> linarith

theorem fullScore_mem (tag : Tag) (n : Age) : fullScore tag n ∈ Set.Icc (0 : ℝ) 1 := by
  cases tag <;> cases n <;> norm_num [fullScore]

/-- Expected stage reward at time n, where the initial reliable beacon is time zero. -/
def reward (s : Sensor) (c : Controller) : ℕ → ℝ
  | 0 => initialSuccess c
  | n+1 => expected s (n+1) fun h => match h with
    | [] => 0
    | tag :: tail => stageSuccess (c.step (n+1)) tag (historyChannel c tail)

def benchmarkReward (s : Sensor) : ℕ → ℝ
  | 0 => 1
  | n+1 => expected s (n+1) fun h => match h with
    | [] => 0
    | tag :: tail => fullScore tag (age tail)

theorem reward_le_optimal (s : Sensor) (c : Controller) (n : ℕ) :
    reward s c n ≤ reward s optimal n := by
  cases n with
  | zero => rw [reward, reward, optimal_initialSuccess]; exact initialSuccess_le c
  | succ n =>
    simp only [reward]
    apply expected_mono
    intro l
    cases l with
    | nil => exact le_rfl
    | cons tag tail =>
      change stageSuccess _ tag (historyChannel c tail) ≤
        stageSuccess optimalStep tag (historyChannel optimal tail)
      rw [stage_eq_bitScore tag (history_attaining tail)]
      exact stage_le_bitScore _ _ (history_valid c tail) (history_channelBound c tail)

theorem reward_nonneg (s : Sensor) (c : Controller) (n : ℕ) : 0 ≤ reward s c n := by
  cases n with
  | zero =>
    unfold reward initialSuccess
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (div_nonneg (bitWeight_nonneg c.initial_valid _ _) (by norm_num))
        ((c.step 0).action_nonneg _ _ _)
  | succ n =>
    unfold reward
    rw [← expected_const s (n+1) 0]
    apply expected_mono
    intro l
    cases l with
    | nil => norm_num
    | cons tag tail => exact stageSuccess_nonneg _ _ (history_valid c tail)

theorem reward_le_one (s : Sensor) (c : Controller) (n : ℕ) : reward s c n ≤ 1 := by
  apply (reward_le_optimal s c n).trans
  cases n with
  | zero => exact (optimal_initialSuccess).le
  | succ n =>
    unfold reward
    rw [← expected_const s (n+1) 1]
    apply expected_mono
    intro l
    cases l with
    | nil => norm_num
    | cons tag tail =>
      change stageSuccess optimalStep tag (historyChannel optimal tail) ≤ 1
      rw [stage_eq_bitScore tag (history_attaining tail)]
      exact (bitScore_mem _ _).2

theorem benchmark_mem (s : Sensor) (n : ℕ) : benchmarkReward s n ∈ Set.Icc (0 : ℝ) 1 := by
  cases n with
  | zero => norm_num [benchmarkReward]
  | succ n =>
    unfold benchmarkReward
    constructor
    · rw [← expected_const s (n+1) 0]
      apply expected_mono
      intro l
      cases l with
      | nil => norm_num
      | cons tag tail => exact (fullScore_mem tag (age tail)).1
    · rw [← expected_const s (n+1) 1]
      apply expected_mono
      intro l
      cases l with
      | nil => norm_num
      | cons tag tail => exact (fullScore_mem tag (age tail)).2

def value (s : Sensor) (γ : ℝ) (c : Controller) : ℝ :=
  ∑' n, γ^n * reward s c n

def benchmark (s : Sensor) (γ : ℝ) : ℝ :=
  ∑' n, γ^n * benchmarkReward s n

theorem discounted_summable {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun n => γ^n * f n) := by
  apply Summable.of_nonneg_of_le
  · exact fun n => mul_nonneg (pow_nonneg hγ.1 _) (hf n).1
  · exact fun n => mul_le_of_le_one_right (pow_nonneg hγ.1 _) (hf n).2
  · exact summable_geometric_of_lt_one hγ.1 hγ.2

theorem optimal_value (s : Sensor) {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    IsGreatest (Set.range (value s γ)) (value s γ optimal) := by
  refine ⟨⟨optimal, rfl⟩, ?_⟩
  rintro _ ⟨c,rfl⟩
  apply Summable.tsum_le_tsum
  · exact fun n => mul_le_mul_of_nonneg_left (reward_le_optimal s c n) (pow_nonneg hγ.1 _)
  · exact discounted_summable hγ fun n => ⟨reward_nonneg s c n, reward_le_one s c n⟩
  · exact discounted_summable hγ fun n => ⟨reward_nonneg s optimal n, reward_le_one s optimal n⟩

def reliability (w : ℝ) : Age → ℝ
  | none => 0
  | some n => w^n

def moment (s : Sensor) (w : ℝ) (n : ℕ) : ℝ :=
  expected s n (fun h => reliability w (age h))

theorem reliability_advance (w : ℝ) (n : Age) :
    reliability w (Tag.odometry.advance n) = w * reliability w n := by
  cases n with
  | none => simp [Tag.advance, reliability]
  | some j => exact pow_succ' w j

def Sensor.b (s : Sensor) := s.weight .beacon
def Sensor.r (s : Sensor) := s.weight .odometry

@[simp] theorem moment_zero (s : Sensor) (w : ℝ) : moment s w 0 = 1 := by
  simp [moment, expected, age, reliability]

theorem moment_succ (s : Sensor) (w : ℝ) (n : ℕ) :
    moment s w (n+1) = s.b + s.r*w*moment s w n := by
  unfold moment
  simp only [expected_succ]
  have h (l : List Tag) : (∑ tag, s.weight tag * reliability w (age (tag :: l))) =
      s.b + (s.r*w)*reliability w (age l) := by
    rw [sum_tag]
    change s.b * w^0 + s.r * reliability w (Tag.odometry.advance (age l)) +
      s.weight .erasedBeacon * 0 + s.weight .erasedOdometry * 0 = _
    rw [reliability_advance]
    ring
  simp only [h, expected_add, expected_const, expected_mul]

theorem moment_mem (s : Sensor) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    moment s w n ∈ Set.Icc (0 : ℝ) 1 := by
  have h (l : List Tag) : reliability w (age l) ∈ Set.Icc (0 : ℝ) 1 := by
    cases age l with
    | none => norm_num [reliability]
    | some j => exact ⟨pow_nonneg hw.1 _, pow_le_one₀ hw.1 hw.2⟩
  unfold moment
  constructor
  · rw [← expected_const s n 0]
    exact expected_mono s n fun l => (h l).1
  · rw [← expected_const s n 1]
    exact expected_mono s n fun l => (h l).2

theorem discount_moment {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (s : Sensor) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (∑' n, γ^n * moment s w n) = (1+γ*s.b/(1-γ))/(1-γ*s.r*w) := by
  let total : ℝ := ∑' n, γ^n * moment s w n
  have hsum := discounted_summable hγ (moment_mem s hw)
  have hden₁ : 1-γ ≠ 0 := by linarith [hγ.2]
  have hden₂ : 1-γ*s.r*w ≠ 0 := by
    have hr := s.weight_le_one .odometry
    change s.r ≤ 1 at hr
    have hr₀ := s.weight_nonneg .odometry
    change 0 ≤ s.r at hr₀
    have hle : γ*s.r*w ≤ γ :=
      (mul_le_of_le_one_right (mul_nonneg hγ.1 hr₀) hw.2).trans
        (mul_le_of_le_one_right hγ.1 hr)
    linarith [hγ.2]
  have hsplit : total = 1 + ∑' n, γ^(n+1) * moment s w (n+1) := by
    have hs := (hsum.sum_add_tsum_nat_add 1).symm
    simpa [total] using hs
  have hrewrite (n : ℕ) : γ^(n+1) * moment s w (n+1) =
      (γ*s.b)*γ^n + (γ*s.r*w)*(γ^n * moment s w n) := by
    rw [moment_succ, pow_succ]
    ring
  simp_rw [hrewrite] at hsplit
  rw [((summable_geometric_of_lt_one hγ.1 hγ.2).mul_left _).tsum_add
      (hsum.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one hγ.1 hγ.2, ← show total = _ from rfl] at hsplit
  change total = _
  apply (eq_div_iff hden₂).mpr
  have hscalar : γ*s.b*(1-γ)⁻¹ = γ*s.b/(1-γ) := by ring
  rw [hscalar] at hsplit
  linarith only [hsplit, show total*(1-γ*s.r*w) = total-γ*s.r*w*total by ring]

theorem stage_gap (tag : Tag) (n : Age) :
    fullScore tag n - bitScore tag n =
    if tag = .odometry then (2*reliability 1 n - reliability (2/3) n)/3 else 0 := by
  have hbo : Tag.beacon ≠ Tag.odometry := by decide
  have hebo : Tag.erasedBeacon ≠ Tag.odometry := by decide
  have heoo : Tag.erasedOdometry ≠ Tag.odometry := by decide
  cases tag <;> cases n <;> norm_num [fullScore, bitScore, reliability, hbo, hebo, heoo]
  ring

theorem reward_gap_succ (s : Sensor) (n : ℕ) :
    benchmarkReward s (n+1) - reward s optimal (n+1) =
      (s.r/3)*(2*moment s 1 n - moment s (2/3) n) := by
  unfold benchmarkReward reward
  rw [← expected_sub]
  rw [expected_succ]
  have h (l : List Tag) :
      (∑ tag, s.weight tag *
        (fullScore tag (age l) -
          stageSuccess (optimal.step (n+1)) tag (historyChannel optimal l))) =
      (s.r/3)*(2*reliability 1 (age l) - reliability (2/3) (age l)) := by
    change (∑ tag, s.weight tag *
      (fullScore tag (age l) - stageSuccess optimalStep tag (historyChannel optimal l))) = _
    simp_rw [fun tag => stage_eq_bitScore tag (history_attaining l), stage_gap]
    rw [sum_tag]
    have hbo : Tag.beacon ≠ Tag.odometry := by decide
    have hebo : Tag.erasedBeacon ≠ Tag.odometry := by decide
    have heoo : Tag.erasedOdometry ≠ Tag.odometry := by decide
    simp only [hbo, hebo, heoo, if_false, if_true, Sensor.r]
    ring
  change expected s n (fun l => ∑ tag, s.weight tag *
    (fullScore tag (age l) -
          stageSuccess (optimal.step (n+1)) tag (historyChannel optimal l))) = _
  simp only [h, expected_mul, expected_sub, moment]

theorem benchmark_sub_optimal {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (s : Sensor) :
    benchmark s γ - value s γ optimal =
      (1+γ*s.b/(1-γ)) *
      ((γ*s.r)*(1-(γ*s.r)/3)/(3*(1-γ*s.r)*(1-2*(γ*s.r)/3))) := by
  have h₁ := discounted_summable hγ (benchmark_mem s)
  have h₂ := discounted_summable hγ
    (fun n => ⟨reward_nonneg s optimal n, reward_le_one s optimal n⟩)
  unfold benchmark value
  rw [← h₁.tsum_sub h₂]
  let f : ℕ → ℝ := fun n => γ^n * benchmarkReward s n - γ^n * reward s optimal n
  change ∑' n, f n = _
  have hsum : Summable f := h₁.sub h₂
  rw [← hsum.sum_add_tsum_nat_add 1]
  have hz : f 0 = 0 := by simp [f, benchmarkReward, reward, optimal_initialSuccess]
  simp only [Finset.sum_range_one, hz, zero_add]
  have hf (n : ℕ) : f (n+1) =
      (2*(γ*s.r)/3)*(γ^n*moment s 1 n) -
      (γ*s.r/3)*(γ^n*moment s (2/3) n) := by
    dsimp [f]
    rw [← mul_sub, reward_gap_succ, pow_succ]
    ring
  simp_rw [hf]
  have hs₁ := discounted_summable hγ (moment_mem s (w:=1) (by norm_num))
  have hs₂ := discounted_summable hγ (moment_mem s (w:=2/3) (by norm_num))
  rw [(hs₁.mul_left _).tsum_sub (hs₂.mul_left _), tsum_mul_left, tsum_mul_left,
    discount_moment hγ s (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1),
    discount_moment hγ s (by norm_num : (2/3 : ℝ) ∈ Set.Icc 0 1)]
  have hpos : γ*s.r ≤ γ := mul_le_of_le_one_right hγ.1 (s.weight_le_one .odometry)
  let x := γ*s.r
  let c := 1+γ*s.b/(1-γ)
  have hd₁ : 1-x ≠ 0 := by dsimp [x]; linarith [hγ.2]
  have hd₂ : 3-x*2 ≠ 0 := by dsimp [x]; linarith [hγ.2]
  change 2*x/3*(c/(1-x*1)) - x/3*(c/(1-x*(2/3))) =
    c*(x*(1-x/3)/(3*(1-x)*(1-2*x/3)))
  rw [mul_one,
    show 1-x*(2/3) = (3-x*2)/3 by ring,
    show 3*(1-x)*(1-2*x/3) = (1-x)*(3-x*2) by ring, div_div_eq_mul_div]
  have hcalc : 2*x/3/(1-x) - x/(3-x*2) =
      x*(1-x/3)/((1-x)*(3-x*2)) := by
    rw [div_sub_div _ _ hd₁ hd₂]
    congr 1
    ring
  convert congrArg (c * ·) hcalc using 1
  ring

theorem benchmark_sub_optimal_no_erasures {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (s : Sensor) (hp : s.erasureRate = 0) :
    benchmark s γ - value s γ optimal =
      (γ*s.r)*(1-(γ*s.r)/3)/(3*(1-γ)*(1-2*(γ*s.r)/3)) := by
  rw [benchmark_sub_optimal hγ]
  have hr : s.b + s.r = 1 := by
    simp [Sensor.b, Sensor.r, Sensor.weight, tagWeight, hp]
  have hpos : γ*s.r ≤ γ := mul_le_of_le_one_right hγ.1 (s.weight_le_one .odometry)
  have h₁ : 1-γ ≠ 0 := by linarith [hγ.2]
  have h₂ : 1-γ*s.r ≠ 0 := by linarith [hγ.2]
  have h₃ : 3-2*(γ*s.r) ≠ 0 := by linarith [hγ.2]
  have heq : 1+γ*s.b/(1-γ) = (1-γ*s.r)/(1-γ) := by
    field_simp [h₁]
    linear_combination γ * hr
  rw [heq, show 1-2*(γ*s.r)/3 = (3-2*(γ*s.r))/3 by ring]
  field_simp [h₁, h₂, h₃]

/-- Proposition 1 counts a loss of 1/3 at each known-position odometry stage. -/
def countingBound (s : Sensor) (γ : ℝ) : ℝ :=
  (1+γ*s.b/(1-γ)) * ((γ*s.r)/(3*(1-γ*s.r)))

theorem excess_over_countingBound {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (s : Sensor) :
    benchmark s γ - value s γ optimal - countingBound s γ =
      (1+γ*s.b/(1-γ)) * ((γ*s.r)^2/(9*(1-γ*s.r)*(1-2*(γ*s.r)/3))) := by
  rw [benchmark_sub_optimal hγ]
  have hpos : γ*s.r ≤ γ := mul_le_of_le_one_right hγ.1 (s.weight_le_one .odometry)
  let x := γ*s.r
  let c := 1+γ*s.b/(1-γ)
  have hd₁ : 1-x ≠ 0 := by dsimp [x]; linarith [hγ.2]
  have hd₂ : 3-x*2 ≠ 0 := by dsimp [x]; linarith [hγ.2]
  change c*(x*(1-x/3)/(3*(1-x)*(1-2*x/3))) - c*(x/(3*(1-x))) =
    c*(x^2/(9*(1-x)*(1-2*x/3)))
  rw [← mul_sub]
  congr 1
  rw [show 3*(1-x)*(1-2*x/3) = (1-x)*(3-x*2) by ring,
    show 9*(1-x)*(1-2*x/3) = 3*((1-x)*(3-x*2)) by ring]
  rw [show x/(3*(1-x)) = (x/3)/(1-x) by rw [div_div]]
  rw [show x^2/(3*((1-x)*(3-x*2))) = (x^2/3)/((1-x)*(3-x*2)) by
    rw [div_div]]
  apply (sub_eq_iff_eq_add).mpr
  rw [show (x/3)/(1-x) = ((x/3)*(3-x*2))/((1-x)*(3-x*2)) by
    rw [mul_div_mul_right _ _ hd₂]]
  rw [← add_div]
  congr 1
  ring

end

end ThreePositionMemory

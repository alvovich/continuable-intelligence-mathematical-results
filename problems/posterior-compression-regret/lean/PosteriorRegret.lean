import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

namespace PosteriorRegret

noncomputable section

def IsProb (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

/-- Expected reward of the informed player, including the uniform type prior. -/
def payoff (c a b r s : ℝ) : ℝ :=
  (a * (c + 2 * r) + (1 - a) * (1 - s) +
    b * (c + 1 - r) + (1 - b) * (2 * s)) / 2

def firstGain (c r s : ℝ) : ℝ := c + 2 * r + s - 1

def secondGain (c r s : ℝ) : ℝ := c + 1 - r - 2 * s

def plusCoefficient (a b : ℝ) : ℝ := 2 * a - b

def minusCoefficient (a b : ℝ) : ℝ := 1 + a - 2 * b

theorem payoff_by_type (c a b r s : ℝ) :
    payoff c a b r s =
      ((1 - s) + 2 * s + a * firstGain c r s + b * secondGain c r s) / 2 := by
  unfold payoff firstGain secondGain
  ring

theorem payoff_by_signal (c a b r s : ℝ) :
    payoff c a b r s =
      ((a + b) * c + 1 - a + b + r * plusCoefficient a b + s * minusCoefficient a b) / 2 := by
  unfold payoff plusCoefficient minusCoefficient
  ring

def bestAlice (c r s : ℝ) : ℝ :=
  ((1 - s) + 2 * s + max 0 (firstGain c r s) + max 0 (secondGain c r s)) / 2

def bestBob (c a b : ℝ) : ℝ :=
  ((a + b) * c + 1 - a + b + min 0 (plusCoefficient a b) + min 0 (minusCoefficient a b)) / 2

private theorem coefficient_bounds {p : ℝ} (hp : IsProb p) (q : ℝ) :
    min 0 q ≤ p * q ∧ p * q ≤ max 0 q := by
  by_cases hq : 0 ≤ q
  · rw [min_eq_left hq, max_eq_right hq]
    exact ⟨mul_nonneg hp.1 hq, by simpa using mul_le_mul_of_nonneg_right hp.2 hq⟩
  · have hq' : q ≤ 0 := le_of_lt (lt_of_not_ge hq)
    rw [min_eq_right hq', max_eq_left hq']
    exact ⟨by simpa using mul_le_mul_of_nonpos_right hp.2 hq',
      mul_nonpos_of_nonneg_of_nonpos hp.1 hq'⟩

private theorem max_attained (q : ℝ) : ∃ p : ℝ, IsProb p ∧ p * q = max 0 q := by
  by_cases hq : 0 ≤ q
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [one_mul, max_eq_right hq]⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [zero_mul, max_eq_left (le_of_lt (lt_of_not_ge hq))]⟩

private theorem min_attained (q : ℝ) : ∃ p : ℝ, IsProb p ∧ p * q = min 0 q := by
  by_cases hq : 0 ≤ q
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [zero_mul, min_eq_left hq]⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [one_mul, min_eq_right (le_of_lt (lt_of_not_ge hq))]⟩

theorem bestAlice_exact (c r s : ℝ) :
    (∀ a b : ℝ, IsProb a → IsProb b → payoff c a b r s ≤ bestAlice c r s) ∧
      ∃ a b : ℝ, IsProb a ∧ IsProb b ∧ payoff c a b r s = bestAlice c r s := by
  constructor
  · intro a b ha hb
    rw [payoff_by_type, bestAlice]
    linarith [(coefficient_bounds ha (firstGain c r s)).2,
      (coefficient_bounds hb (secondGain c r s)).2]
  · obtain ⟨a, ha, heqa⟩ := max_attained (firstGain c r s)
    obtain ⟨b, hb, heqb⟩ := max_attained (secondGain c r s)
    exact ⟨a, b, ha, hb, by rw [payoff_by_type, bestAlice, heqa, heqb]⟩

theorem bestBob_exact (c a b : ℝ) :
    (∀ r s : ℝ, IsProb r → IsProb s → bestBob c a b ≤ payoff c a b r s) ∧
      ∃ r s : ℝ, IsProb r ∧ IsProb s ∧ payoff c a b r s = bestBob c a b := by
  constructor
  · intro r s hr hs
    rw [payoff_by_signal, bestBob]
    linarith [(coefficient_bounds hr (plusCoefficient a b)).1,
      (coefficient_bounds hs (minusCoefficient a b)).1]
  · obtain ⟨r, hr, heqr⟩ := min_attained (plusCoefficient a b)
    obtain ⟨s, hs, heqs⟩ := min_attained (minusCoefficient a b)
    exact ⟨r, s, hr, hs, by rw [payoff_by_signal, bestBob, heqr, heqs]⟩

def aliceRegret (c a b r s : ℝ) : ℝ := bestAlice c r s - payoff c a b r s

def bobRegret (c a b r s : ℝ) : ℝ := payoff c a b r s - bestBob c a b

/-- An ex ante regret bound against every full-history behavioral deviation. -/
def RegretBound (c a b r s ε : ℝ) : Prop :=
  (∀ a' b' : ℝ, IsProb a' → IsProb b' → payoff c a' b' r s - payoff c a b r s ≤ ε) ∧
    (∀ r' s' : ℝ, IsProb r' → IsProb s' → payoff c a b r s - payoff c a b r' s' ≤ ε)

theorem regretBound_iff (c a b r s ε : ℝ) :
    RegretBound c a b r s ε ↔ aliceRegret c a b r s ≤ ε ∧ bobRegret c a b r s ≤ ε := by
  obtain ⟨upper, a', b', ha', hb', hmax⟩ := bestAlice_exact c r s
  obtain ⟨lower, r', s', hr', hs', hmin⟩ := bestBob_exact c a b
  constructor
  · intro h
    exact ⟨by simpa only [aliceRegret, hmax] using h.1 a' b' ha' hb',
      by simpa only [bobRegret, hmin] using h.2 r' s' hr' hs'⟩
  · intro h
    exact ⟨fun aa bb haa hbb ↦ le_trans (sub_le_sub_right (upper aa bb haa hbb) _) h.1,
      fun rr ss hrr hss ↦ le_trans (sub_le_sub_left (lower rr ss hrr hss) _) h.2⟩

theorem regret_bound_nonneg {c a b r s ε : ℝ} (ha : IsProb a) (hb : IsProb b)
    (h : RegretBound c a b r s ε) : 0 ≤ ε := by
  simpa only [sub_self] using h.1 a b ha hb

def value (c : ℝ) : ℝ := c / 2 + 2 / 3

def equilibriumR (c : ℝ) : ℝ := 1 / 3 - c

def equilibriumS (c : ℝ) : ℝ := 1 / 3 + c

theorem payoff_eq_of_alice_equilibrium (c r s : ℝ) :
    payoff c (1 / 3) (2 / 3) r s = value c := by
  unfold payoff value
  ring

theorem payoff_eq_of_bob_equilibrium (c a b : ℝ) :
    payoff c a b (equilibriumR c) (equilibriumS c) = value c := by
  unfold payoff value equilibriumR equilibriumS
  ring

private theorem margin_max {p d q : ℝ} (hp : d ≤ p) (hp' : d ≤ 1 - p) :
    d * |q| ≤ max 0 q - p * q := by
  by_cases hq : 0 ≤ q
  · rw [abs_of_nonneg hq, max_eq_right hq]
    calc
      d * q ≤ (1 - p) * q := mul_le_mul_of_nonneg_right hp' hq
      _ = q - p * q := by ring
  · have hq' : q ≤ 0 := le_of_lt (lt_of_not_ge hq)
    rw [abs_of_nonpos hq', max_eq_left hq']
    calc
      d * (-q) ≤ p * (-q) := mul_le_mul_of_nonneg_right hp (neg_nonneg.mpr hq')
      _ = 0 - p * q := by ring

private theorem margin_min {p d q : ℝ} (hp : d ≤ p) (hp' : d ≤ 1 - p) :
    d * |q| ≤ p * q - min 0 q := by
  have h := margin_max (q := -q) hp hp'
  rw [abs_neg] at h
  by_cases hq : 0 ≤ q
  · rw [min_eq_left hq]
    rw [max_eq_left (neg_nonpos.mpr hq)] at h
    linarith
  · have hq' : q ≤ 0 := le_of_lt (lt_of_not_ge hq)
    rw [min_eq_right hq']
    rw [max_eq_right (neg_nonneg.mpr hq')] at h
    linarith

theorem bestAlice_margin (c r s : ℝ) :
    (|firstGain c r s| + |secondGain c r s|) / 6 ≤ bestAlice c r s - value c := by
  rw [← payoff_eq_of_alice_equilibrium c r s, bestAlice, payoff_by_type]
  have hf := margin_max (p := (1 / 3 : ℝ)) (d := (1 / 3 : ℝ)) (q := firstGain c r s)
    le_rfl (by norm_num)
  have hs := margin_max (p := (2 / 3 : ℝ)) (d := (1 / 3 : ℝ)) (q := secondGain c r s)
    (by norm_num) (by norm_num)
  linarith

theorem bestBob_margin {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    (1 / 3 - c) * (|plusCoefficient a b| + |minusCoefficient a b|) / 2 ≤
      value c - bestBob c a b := by
  rw [← payoff_eq_of_bob_equilibrium c a b, bestBob, payoff_by_signal]
  have hf := margin_min (p := equilibriumR c) (d := (1 / 3 - c : ℝ))
    (q := plusCoefficient a b) le_rfl (by unfold equilibriumR; linarith)
  have hs := margin_min (p := equilibriumS c) (d := (1 / 3 - c : ℝ))
    (q := minusCoefficient a b) (by unfold equilibriumS; linarith)
    (by unfold equilibriumS; linarith)
  linarith only [hf, hs, mul_add (1 / 3 - c) |plusCoefficient a b| |minusCoefficient a b|]

private theorem abs_add_scaled (u v : ℝ) :
    |(2 * u + v) / 3| + |(u + 2 * v) / 3| ≤ |u| + |v| := by
  have hu := abs_add_le (2 * u) v
  have hv := abs_add_le u (2 * v)
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hu hv
  rw [abs_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

theorem alice_displacement_le_coefficients (a b : ℝ) :
    |a - 1 / 3| + |b - 2 / 3| ≤ |plusCoefficient a b| + |minusCoefficient a b| := by
  have h := abs_add_scaled (plusCoefficient a b) (-minusCoefficient a b)
  rw [abs_neg] at h
  have ha : (2 * plusCoefficient a b + -minusCoefficient a b) / 3 = a - 1 / 3 := by
    unfold plusCoefficient minusCoefficient
    ring
  have hb : (plusCoefficient a b + 2 * -minusCoefficient a b) / 3 = b - 2 / 3 := by
    unfold plusCoefficient minusCoefficient
    ring
  rwa [ha, hb] at h

theorem bob_displacement_le_coefficients (c r s : ℝ) :
    |r - equilibriumR c| + |s - equilibriumS c| ≤
      |firstGain c r s| + |secondGain c r s| := by
  have h := abs_add_scaled (firstGain c r s) (secondGain c r s)
  have hr : (2 * firstGain c r s + secondGain c r s) / 3 = r - equilibriumR c := by
    unfold firstGain secondGain equilibriumR
    ring
  have hs : (firstGain c r s + 2 * secondGain c r s) / 3 = -(s - equilibriumS c) := by
    unfold firstGain secondGain equilibriumS
    ring
  rwa [hr, hs, abs_neg] at h

theorem regret_controls_coefficients {c a b r s ε : ℝ} (hc : 0 ≤ c) (hc' : c < 1 / 3)
    (h : RegretBound c a b r s ε) :
    |firstGain c r s| + |secondGain c r s| ≤ 12 * ε ∧
      |plusCoefficient a b| + |minusCoefficient a b| ≤ 4 * ε / (1 / 3 - c) := by
  obtain ⟨ha, hb⟩ := (regretBound_iff c a b r s ε).mp h
  unfold aliceRegret at ha
  unfold bobRegret at hb
  have ham := bestAlice_margin c r s
  have hbm := bestBob_margin hc a b
  have hbm0 : 0 ≤ (1 / 3 - c) * (|plusCoefficient a b| + |minusCoefficient a b|) / 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hc'.le) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      (by norm_num)
  have ham0 : 0 ≤ (|firstGain c r s| + |secondGain c r s|) / 6 :=
    div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  constructor
  · linarith
  · apply (le_div_iff₀ (sub_pos.mpr hc')).2
    linarith

theorem regret_controls_displacement {c a b r s ε : ℝ} (hc : 0 ≤ c) (hc' : c < 1 / 3)
    (h : RegretBound c a b r s ε) :
    |r - equilibriumR c| + |s - equilibriumS c| ≤ 12 * ε ∧
      |a - 1 / 3| + |b - 2 / 3| ≤ 4 * ε / (1 / 3 - c) := by
  obtain ⟨hr, ha⟩ := regret_controls_coefficients hc hc' h
  exact ⟨le_trans (bob_displacement_le_coefficients c r s) hr,
    le_trans (alice_displacement_le_coefficients a b) ha⟩

theorem equilibrium_attains {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1 / 3) :
    IsProb (1 / 3) ∧ IsProb (2 / 3) ∧ IsProb (equilibriumR c) ∧
      IsProb (equilibriumS c) ∧
      RegretBound c (1 / 3) (2 / 3) (equilibriumR c) (equilibriumS c) 0 := by
  refine ⟨by norm_num [IsProb], by norm_num [IsProb], ?_, ?_, ?_⟩
  · unfold IsProb equilibriumR
    constructor <;> linarith
  · unfold IsProb equilibriumS
    constructor <;> linarith
  · constructor
    · intro a b _ _
      rw [payoff_eq_of_bob_equilibrium, payoff_eq_of_bob_equilibrium, sub_self]
    · intro r s _ _
      rw [payoff_eq_of_alice_equilibrium, payoff_eq_of_alice_equilibrium, sub_self]

theorem equilibrium_unique {c a b r s : ℝ} (hc : 0 ≤ c) (hc' : c < 1 / 3)
    (h : RegretBound c a b r s 0) :
    a = 1 / 3 ∧ b = 2 / 3 ∧ r = equilibriumR c ∧ s = equilibriumS c := by
  obtain ⟨hr, ha⟩ := regret_controls_displacement hc hc' h
  simp only [mul_zero, zero_div] at hr ha
  have ha0 : |a - 1 / 3| = 0 := le_antisymm (by linarith [abs_nonneg (b - 2 / 3)]) (abs_nonneg _)
  have hb0 : |b - 2 / 3| = 0 := le_antisymm (by linarith [abs_nonneg (a - 1 / 3)]) (abs_nonneg _)
  have hr0 : |r - equilibriumR c| = 0 :=
    le_antisymm (by linarith [abs_nonneg (s - equilibriumS c)]) (abs_nonneg _)
  have hs0 : |s - equilibriumS c| = 0 :=
    le_antisymm (by linarith [abs_nonneg (r - equilibriumR c)]) (abs_nonneg _)
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp ha0), sub_eq_zero.mp (abs_eq_zero.mp hb0),
    sub_eq_zero.mp (abs_eq_zero.mp hr0), sub_eq_zero.mp (abs_eq_zero.mp hs0)⟩

/-- Joint masses of the uniform type and the informed player's signal. -/
def signalMass (a b : ℝ) (typePositive signalPositive : Bool) : ℝ :=
  (if typePositive then if signalPositive then a else 1 - a
    else if signalPositive then b else 1 - b) / 2

/-- Reward conditional on the type and the signal, averaged over Bob's action. -/
def conditionalReward (c r s : ℝ) (typePositive signalPositive : Bool) : ℝ :=
  (if signalPositive then c else 0) +
    if typePositive = signalPositive then 2 * (if signalPositive then r else s)
    else 1 - (if signalPositive then r else s)

theorem payoff_is_expected_reward (c a b r s : ℝ) :
    payoff c a b r s =
      signalMass a b true true * conditionalReward c r s true true +
      signalMass a b true false * conditionalReward c r s true false +
      signalMass a b false true * conditionalReward c r s false true +
      signalMass a b false false * conditionalReward c r s false false := by
  simp [payoff, signalMass, conditionalReward]
  ring

/-- The realized game reward is the usual pairing of finite masses with conditional rewards. -/
theorem payoff_eq_dotProduct (c a b r s : ℝ) :
    payoff c a b r s =
      dotProduct (fun x : Bool × Bool => signalMass a b x.1 x.2)
        (fun x : Bool × Bool => conditionalReward c r s x.1 x.2) := by
  rw [payoff_is_expected_reward, dotProduct, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring

def plusWeight (a b : ℝ) : ℝ := a + b

def minusWeight (a b : ℝ) : ℝ := 2 - a - b

def plusPosterior (a b : ℝ) : ℝ := a / plusWeight a b

def minusPosterior (a b : ℝ) : ℝ := (1 - b) / minusWeight a b

theorem signal_marginals (a b : ℝ) :
    signalMass a b true true + signalMass a b false true = plusWeight a b / 2 ∧
      signalMass a b true false + signalMass a b false false = minusWeight a b / 2 := by
  simp only [signalMass, if_true, if_false, Bool.false_eq_true, plusWeight, minusWeight]
  constructor <;> ring

theorem bayes_posteriors (a b : ℝ) :
    signalMass a b true true /
      (signalMass a b true true + signalMass a b false true) = plusPosterior a b ∧
    signalMass a b false false /
      (signalMass a b true false + signalMass a b false false) = minusPosterior a b := by
  obtain ⟨hp, hm⟩ := signal_marginals a b
  rw [hp, hm]
  simp only [signalMass, if_true, if_false, Bool.false_eq_true, plusPosterior, minusPosterior]
  constructor <;> ring

theorem plusPosterior_is_prob {a b : ℝ} (ha : IsProb a) (hb : IsProb b)
    (h : 0 < plusWeight a b) : IsProb (plusPosterior a b) := by
  refine ⟨div_nonneg ha.1 h.le, (div_le_iff₀ h).2 ?_⟩
  unfold plusWeight
  linarith [hb.1]

theorem minusPosterior_is_prob {a b : ℝ} (ha : IsProb a) (hb : IsProb b)
    (h : 0 < minusWeight a b) : IsProb (minusPosterior a b) := by
  refine ⟨div_nonneg (sub_nonneg.mpr hb.2) h.le, (div_le_iff₀ h).2 ?_⟩
  unfold minusWeight
  linarith [ha.2]

/-- The factorization condition uses Bayes posteriors only on positive-mass histories. -/
def OnPathPosteriorDecoder (a b r s : ℝ) (f : ℝ → ℝ) : Prop :=
  (0 < plusWeight a b → f (plusPosterior a b) = r) ∧
    (0 < minusWeight a b → f (minusPosterior a b) = s)

def PosteriorBased (a b r s : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (∀ x : ℝ, IsProb (f x)) ∧ OnPathPosteriorDecoder a b r s f

theorem no_posterior_equilibrium {c a b r s : ℝ} (hc : 0 < c) (hc' : c < 1 / 3)
    (h : RegretBound c a b r s 0) : ¬PosteriorBased a b r s := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := equilibrium_unique hc.le hc' h
  rintro ⟨f, -, hp, hm⟩
  norm_num [plusWeight, minusWeight, plusPosterior, minusPosterior] at hp hm
  unfold equilibriumR at hp
  unfold equilibriumS at hm
  linarith

theorem plusPosterior_center {a b : ℝ} (h : 0 < plusWeight a b) :
    plusPosterior a b - 1 / 3 = plusCoefficient a b / (3 * plusWeight a b) := by
  unfold plusPosterior plusCoefficient plusWeight at *
  field_simp
  ring

theorem minusPosterior_center {a b : ℝ} (h : 0 < minusWeight a b) :
    minusPosterior a b - 1 / 3 = minusCoefficient a b / (3 * minusWeight a b) := by
  unfold minusPosterior minusCoefficient minusWeight at *
  field_simp
  ring

theorem small_regret_signal_weights {c a b r s ε : ℝ} (hc : 0 ≤ c) (hc' : c < 1 / 3)
    (hε : ε < (1 / 3 - c) / 16) (h : RegretBound c a b r s ε) :
    3 / 4 ≤ plusWeight a b ∧ 3 / 4 ≤ minusWeight a b := by
  have hdist := (regret_controls_displacement hc hc' h).2
  have hquarter : 4 * ε / (1 / 3 - c) < 1 / 4 :=
    (div_lt_iff₀ (sub_pos.mpr hc')).2 (by linarith)
  have hsum := le_trans (abs_add_le (a - 1 / 3) (b - 2 / 3)) hdist
  have heq : a - 1 / 3 + (b - 2 / 3) = a + b - 1 := by ring
  rw [heq] at hsum
  have hlow := neg_abs_le (a + b - 1)
  have hhigh := le_abs_self (a + b - 1)
  unfold plusWeight minusWeight
  constructor <;> linarith

theorem posterior_gap {a b : ℝ} (hp : 3 / 4 ≤ plusWeight a b) (hm : 3 / 4 ≤ minusWeight a b) :
    |plusPosterior a b - minusPosterior a b| ≤
      (4 / 9) * (|plusCoefficient a b| + |minusCoefficient a b|) := by
  have hp0 : 0 < plusWeight a b := by linarith
  have hm0 : 0 < minusWeight a b := by linarith
  have heq : plusPosterior a b - minusPosterior a b =
      (plusPosterior a b - 1 / 3) - (minusPosterior a b - 1 / 3) := by ring
  rw [heq]
  refine (abs_sub_le _ (0 : ℝ) _).trans ?_
  rw [sub_zero, zero_sub, abs_neg]
  rw [plusPosterior_center hp0, minusPosterior_center hm0, abs_div, abs_div,
    abs_of_pos (by positivity : 0 < 3 * plusWeight a b),
    abs_of_pos (by positivity : 0 < 3 * minusWeight a b)]
  have hb1 := div_le_div_of_nonneg_left (abs_nonneg (plusCoefficient a b))
    (by norm_num : (0 : ℝ) < 9 / 4) (show 9 / 4 ≤ 3 * plusWeight a b by linarith)
  have hb2 := div_le_div_of_nonneg_left (abs_nonneg (minusCoefficient a b))
    (by norm_num : (0 : ℝ) < 9 / 4) (show 9 / 4 ≤ 3 * minusWeight a b by linarith)
  linarith

theorem response_separation {c : ℝ} (hc : 0 < c) (r s : ℝ) :
    2 * c ≤ |r - equilibriumR c| + |r - s| + |s - equilibriumS c| := by
  have h1 := abs_sub_le (equilibriumR c) r s
  have h2 := abs_sub_le (equilibriumR c) s (equilibriumS c)
  rw [abs_sub_comm (equilibriumR c) r] at h1
  have heq : equilibriumR c - equilibriumS c = -(2 * c) := by
    unfold equilibriumR equilibriumS
    ring
  rw [heq, abs_neg, abs_of_pos (by positivity : 0 < 2 * c),
    abs_sub_comm (equilibriumR c) s] at h2
  rw [abs_sub_comm (equilibriumR c) s] at h1
  linarith

theorem lipschitz_regret_lower {c a b r s ε L : ℝ} (hc : 0 < c) (hc' : c < 1 / 3)
    (hL : 0 ≤ L) (h : RegretBound c a b r s ε)
    (hgap : 0 < plusWeight a b → 0 < minusWeight a b →
      |r - s| ≤ L * |plusPosterior a b - minusPosterior a b|) :
    min ((1 / 3 - c) / 16) (2 * c / (12 + 16 * L / (9 * (1 / 3 - c)))) ≤ ε := by
  by_cases hε : ε < (1 / 3 - c) / 16
  · obtain ⟨hp, hm⟩ := small_regret_signal_weights hc.le hc' hε h
    have hr := (regret_controls_displacement hc.le hc' h).1
    have hcoeff := (regret_controls_coefficients hc.le hc' h).2
    have hpositive : 0 < 1 / 3 - c := sub_pos.mpr hc'
    have hgap' := hgap (by linarith) (by linarith)
    have hgap'' := mul_le_mul_of_nonneg_left
      ((posterior_gap hp hm).trans (mul_le_mul_of_nonneg_left hcoeff (by norm_num))) hL
    have hsep := response_separation hc r s
    have hpos : 0 < 12 + 16 * L / (9 * (1 / 3 - c)) :=
      add_pos_of_pos_of_nonneg (by norm_num) (by positivity)
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ hpos).2
    calc
      2 * c ≤ 12 * ε + L * ((4 / 9) * (4 * ε / (1 / 3 - c))) := by linarith
      _ = ε * (12 + 16 * L / (9 * (1 / 3 - c))) := by
        field_simp
        ring
  · exact (min_le_left _ _).trans (le_of_not_gt hε)

theorem local_lipschitz_regret_bound {c a b r s ε L : ℝ} (hc : 0 < c) (hc' : c < 1 / 3)
    (hL : 0 ≤ L) (hε : ε < (1 / 3 - c) / 16) (h : RegretBound c a b r s ε)
    (hgap : 0 < plusWeight a b → 0 < minusWeight a b →
      |r - s| ≤ L * |plusPosterior a b - minusPosterior a b|) :
    2 * c ≤ 12 * ε +
      L * (2 * ε / ((1 / 3 - c - 12 * ε) * (3 * (1 - 4 * ε / (1 / 3 - c))))) := by
  obtain ⟨hr, ha⟩ := regret_controls_displacement hc.le hc' h
  have hd : 0 < 1 / 3 - c := sub_pos.mpr hc'
  have hm : 0 < 1 / 3 - c - 12 * ε := by linarith
  have hs₀ : 0 < 1 - 4 * ε / (1 / 3 - c) := by
    have hdiv : 4 * ε / (1 / 3 - c) < 1 :=
      (div_lt_iff₀ hd).2 (by linarith)
    linarith
  have hsum := le_trans (abs_add_le (a - 1 / 3) (b - 2 / 3)) ha
  have heq : a - 1 / 3 + (b - 2 / 3) = a + b - 1 := by ring
  rw [heq] at hsum
  have hp : 1 - 4 * ε / (1 / 3 - c) ≤ plusWeight a b := by
    unfold plusWeight
    linarith [neg_abs_le (a + b - 1)]
  have hn : 1 - 4 * ε / (1 / 3 - c) ≤ minusWeight a b := by
    unfold minusWeight
    linarith [le_abs_self (a + b - 1)]
  have hp' := hs₀.trans_le hp
  have hn' := hs₀.trans_le hn
  have hrr : |r - equilibriumR c| ≤ 12 * ε := by
    linarith [abs_nonneg (s - equilibriumS c)]
  have hss : |s - equilibriumS c| ≤ 12 * ε := by
    linarith [abs_nonneg (r - equilibriumR c)]
  have hmargin_r : 1 / 3 - c - 12 * ε ≤ r := by
    unfold equilibriumR at hrr
    linarith [neg_abs_le (r - (1 / 3 - c))]
  have hmargin_r' : 1 / 3 - c - 12 * ε ≤ 1 - r := by
    unfold equilibriumR at hrr
    linarith [le_abs_self (r - (1 / 3 - c))]
  have hmargin_s : 1 / 3 - c - 12 * ε ≤ s := by
    unfold equilibriumS at hss
    linarith [neg_abs_le (s - (1 / 3 + c))]
  have hmargin_s' : 1 / 3 - c - 12 * ε ≤ 1 - s := by
    unfold equilibriumS at hss
    linarith [le_abs_self (s - (1 / 3 + c))]
  have hu := margin_min (q := plusCoefficient a b) hmargin_r hmargin_r'
  have hv := margin_min (q := minusCoefficient a b) hmargin_s hmargin_s'
  have hreg := ((regretBound_iff c a b r s ε).1 h).2
  unfold bobRegret at hreg
  rw [payoff_by_signal, bestBob] at hreg
  have hab : |plusCoefficient a b| + |minusCoefficient a b| ≤
      2 * ε / (1 / 3 - c - 12 * ε) := by
    apply (le_div_iff₀ hm).2
    linarith only [hu, hv, hreg, mul_add (1 / 3 - c - 12 * ε)
      |plusCoefficient a b| |minusCoefficient a b|, mul_comm (1 / 3 - c - 12 * ε)
      (|plusCoefficient a b| + |minusCoefficient a b|)]
  have hps : |plusPosterior a b - 1 / 3| ≤
      |plusCoefficient a b| / (3 * (1 - 4 * ε / (1 / 3 - c))) := by
    rw [plusPosterior_center hp', abs_div, abs_of_pos (by positivity : 0 < 3 * plusWeight a b)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
  have hns : |minusPosterior a b - 1 / 3| ≤
      |minusCoefficient a b| / (3 * (1 - 4 * ε / (1 / 3 - c))) := by
    rw [minusPosterior_center hn', abs_div, abs_of_pos (by positivity : 0 < 3 * minusWeight a b)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
  have hpg : |plusPosterior a b - minusPosterior a b| ≤
      2 * ε / ((1 / 3 - c - 12 * ε) * (3 * (1 - 4 * ε / (1 / 3 - c)))) := by
    calc
      _ ≤ |plusPosterior a b - 1 / 3| + |minusPosterior a b - 1 / 3| := by
        simpa only [abs_sub_comm (1 / 3 : ℝ) (minusPosterior a b)] using
          abs_sub_le (plusPosterior a b) (1 / 3) (minusPosterior a b)
      _ ≤ (|plusCoefficient a b| + |minusCoefficient a b|) /
          (3 * (1 - 4 * ε / (1 / 3 - c))) := by
        rw [add_div]
        exact add_le_add hps hns
      _ ≤ _ := by
        rw [← div_div (2 * ε) (1 / 3 - c - 12 * ε)]
        exact div_le_div_of_nonneg_right hab (by positivity)
  have hsep := response_separation hc r s
  have hdiff := (hgap hp' hn').trans (mul_le_mul_of_nonneg_left hpg hL)
  linarith

theorem lipschitz_decoder_lower {c a b r s ε L : ℝ} (hc : 0 < c) (hc' : c < 1 / 3)
    (hL : 0 ≤ L) (h : RegretBound c a b r s ε)
    {f : ℝ → ℝ} (hf : OnPathPosteriorDecoder a b r s f)
    (hLip : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|) :
    min ((1 / 3 - c) / 16) (2 * c / (12 + 16 * L / (9 * (1 / 3 - c)))) ≤ ε :=
  lipschitz_regret_lower hc hc' hL h (fun hp hm ↦ by
    simpa only [hf.1 hp, hf.2 hm] using hLip (plusPosterior a b) (minusPosterior a b))

def perturbedA (t : ℝ) : ℝ := 1 / 3 + t

def perturbedB (t : ℝ) : ℝ := 2 / 3 + t / 2

def posteriorSeparation (t : ℝ) : ℝ := t / (2 + 3 * t)

def requiredSlope (c t : ℝ) : ℝ := 2 * c / posteriorSeparation t

def decoder (c t p : ℝ) : ℝ :=
  min (equilibriumS c) (max (equilibriumR c)
    (equilibriumS c - requiredSlope c t * (p - 1 / 3)))

theorem perturbed_strategies {c t : ℝ} (hc : 0 < c) (hc' : c < 1 / 3)
    (ht : 0 < t) (ht' : t < 2 / 3) :
    IsProb (perturbedA t) ∧ IsProb (perturbedB t) ∧
      IsProb (equilibriumR c) ∧ IsProb (equilibriumS c) := by
  unfold perturbedA perturbedB equilibriumR equilibriumS IsProb
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem perturbed_signal_weights {t : ℝ} (ht : 0 < t) (ht' : t < 2 / 3) :
    0 < plusWeight (perturbedA t) (perturbedB t) ∧
      0 < minusWeight (perturbedA t) (perturbedB t) := by
  unfold plusWeight minusWeight perturbedA perturbedB
  constructor <;> linarith

theorem perturbed_posteriors {t : ℝ} (ht : 0 < t) (ht' : t < 2 / 3) :
    plusPosterior (perturbedA t) (perturbedB t) = 1 / 3 + posteriorSeparation t ∧
      minusPosterior (perturbedA t) (perturbedB t) = 1 / 3 := by
  obtain ⟨hp, hm⟩ := perturbed_signal_weights ht ht'
  have hd : 0 < 2 + 3 * t := by positivity
  unfold plusWeight perturbedA perturbedB at hp
  unfold minusWeight perturbedA perturbedB at hm
  unfold plusPosterior minusPosterior plusWeight minusWeight
    perturbedA perturbedB posteriorSeparation
  constructor
  · field_simp
    ring
  · have hm' : 0 < 2 - (1 / 3 + t) - (2 / 3 + t / 2) := hm
    apply (div_eq_iff hm'.ne').2
    ring

theorem exact_perturbed_regrets (c : ℝ) {t : ℝ} (ht : 0 < t) :
    aliceRegret c (perturbedA t) (perturbedB t) (equilibriumR c) (equilibriumS c) = 0 ∧
      bobRegret c (perturbedA t) (perturbedB t) (equilibriumR c) (equilibriumS c) =
        3 * (1 / 3 - c) * t / 4 := by
  have hfirst : firstGain c (equilibriumR c) (equilibriumS c) = 0 := by
    unfold firstGain equilibriumR equilibriumS
    ring
  have hsecond : secondGain c (equilibriumR c) (equilibriumS c) = 0 := by
    unfold secondGain equilibriumR equilibriumS
    ring
  have hplus : plusCoefficient (perturbedA t) (perturbedB t) = 3 * t / 2 := by
    unfold plusCoefficient perturbedA perturbedB
    ring
  have hminus : minusCoefficient (perturbedA t) (perturbedB t) = 0 := by
    unfold minusCoefficient perturbedA perturbedB
    ring
  unfold aliceRegret bobRegret
  rw [payoff_eq_of_bob_equilibrium, bestAlice, bestBob, hfirst, hsecond, hplus, hminus,
    min_eq_left (by positivity : 0 ≤ 3 * t / 2), max_self, min_self]
  unfold equilibriumS perturbedA perturbedB value
  constructor <;> ring

theorem decoder_is_prob {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 3) (t p : ℝ) :
    IsProb (decoder c t p) := by
  unfold IsProb decoder
  have hr : 0 ≤ equilibriumR c := by unfold equilibriumR; linarith
  have hs : 0 ≤ equilibriumS c := by unfold equilibriumS; linarith
  have hs' : equilibriumS c ≤ 1 := by unfold equilibriumS; linarith
  exact ⟨le_min hs (hr.trans (le_max_left _ _)), (min_le_left _ _).trans hs'⟩

theorem decoder_values {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (ht' : t < 2 / 3) :
    OnPathPosteriorDecoder (perturbedA t) (perturbedB t) (equilibriumR c) (equilibriumS c)
      (decoder c t) := by
  obtain ⟨hp, hm⟩ := perturbed_posteriors ht ht'
  have hsep : 0 < posteriorSeparation t := by unfold posteriorSeparation; positivity
  have hrs : equilibriumR c ≤ equilibriumS c := by unfold equilibriumR equilibriumS; linarith
  have heq : equilibriumS c - requiredSlope c t * posteriorSeparation t = equilibriumR c := by
    unfold requiredSlope
    rw [div_mul_cancel₀ _ hsep.ne']
    unfold equilibriumR equilibriumS
    ring
  constructor
  · intro _
    rw [hp, decoder, add_sub_cancel_left, heq, max_self, min_eq_right hrs]
  · intro _
    rw [hm, decoder, sub_self, mul_zero, sub_zero, max_eq_right hrs, min_self]

theorem decoder_lipschitz {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (x y : ℝ) :
    |decoder c t x - decoder c t y| ≤ requiredSlope c t * |x - y| := by
  have hSlope : 0 ≤ requiredSlope c t := by unfold requiredSlope posteriorSeparation; positivity
  unfold decoder
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  have heq : equilibriumS c - requiredSlope c t * (x - 1 / 3) -
      (equilibriumS c - requiredSlope c t * (y - 1 / 3)) = -(requiredSlope c t * (x - y)) := by ring
  rw [heq, abs_neg, abs_mul, abs_of_nonneg hSlope]

theorem requiredSlope_formula {c t : ℝ} (ht : 0 < t) :
    requiredSlope c t = 4 * c / t + 6 * c := by
  have hd : 0 < 2 + 3 * t := by positivity
  unfold requiredSlope posteriorSeparation
  field_simp
  ring

theorem decoder_lipschitz_necessary {c t L : ℝ} (hc : 0 < c) (ht : 0 < t) (ht' : t < 2 / 3)
    {f : ℝ → ℝ}
    (hf : OnPathPosteriorDecoder (perturbedA t) (perturbedB t) (equilibriumR c) (equilibriumS c) f)
    (hLip : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|) :
    requiredSlope c t ≤ L := by
  obtain ⟨hp, hm⟩ := perturbed_posteriors ht ht'
  obtain ⟨hwp, hwm⟩ := perturbed_signal_weights ht ht'
  have h := hLip (plusPosterior (perturbedA t) (perturbedB t))
    (minusPosterior (perturbedA t) (perturbedB t))
  have hsep : 0 < posteriorSeparation t := by unfold posteriorSeparation; positivity
  have hdiff : equilibriumR c - equilibriumS c = -(2 * c) := by
    unfold equilibriumR equilibriumS
    ring
  rw [hf.1 hwp, hf.2 hwm, hp, hm, add_sub_cancel_left, hdiff, abs_neg,
    abs_of_pos (by positivity : 0 < 2 * c), abs_of_pos hsep] at h
  exact (div_le_iff₀ hsep).2 h

theorem approximate_posterior_equilibrium {c t : ℝ} (hc : 0 < c) (hc' : c < 1 / 3)
    (ht : 0 < t) (ht' : t < 2 / 3) :
    PosteriorBased (perturbedA t) (perturbedB t) (equilibriumR c) (equilibriumS c) ∧
      RegretBound c (perturbedA t) (perturbedB t) (equilibriumR c) (equilibriumS c)
        (3 * (1 / 3 - c) * t / 4) := by
  refine ⟨⟨decoder c t, decoder_is_prob hc hc' t, decoder_values hc ht ht'⟩, ?_⟩
  apply (regretBound_iff _ _ _ _ _ _).2
  obtain ⟨ha, hb⟩ := exact_perturbed_regrets c ht
  rw [ha, hb]
  exact ⟨by positivity, le_rfl⟩

def LipschitzProfile (a b r s L : ℝ) : Prop :=
  IsProb a ∧ IsProb b ∧ IsProb r ∧ IsProb s ∧
    ∃ f : ℝ → ℝ, (∀ x : ℝ, IsProb (f x)) ∧ OnPathPosteriorDecoder a b r s f ∧
      ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|

/-- Restriction and the interval projection identify the two policy domains at the same slope. -/
theorem lipschitzProfile_iff_interval {a b r s L : ℝ} (hL : 0 ≤ L) :
    LipschitzProfile a b r s L ↔
      IsProb a ∧ IsProb b ∧ IsProb r ∧ IsProb s ∧
        ∃ f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
          LipschitzWith ⟨L, hL⟩ f ∧
          (∀ p, p.val = plusPosterior a b → 0 < plusWeight a b → (f p).val = r) ∧
          (∀ p, p.val = minusPosterior a b → 0 < minusWeight a b → (f p).val = s) := by
  constructor
  · rintro ⟨ha, hb, hr, hs, f, hprob, hfit, hlip⟩
    let fI : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
      fun p => ⟨f p.val, hprob p.val⟩
    refine ⟨ha, hb, hr, hs, fI, LipschitzWith.of_dist_le_mul ?_, ?_, ?_⟩
    · intro x y
      change dist (f x.val) (f y.val) ≤ L * dist x.val y.val
      simpa only [Real.dist_eq] using hlip x.val y.val
    · intro p hp hm
      change f p.val = r
      rw [hp, hfit.1 hm]
    · intro p hp hm
      change f p.val = s
      rw [hp, hfit.2 hm]
  · rintro ⟨ha, hb, hr, hs, f, hlip, hplus, hminus⟩
    let proj := Set.projIcc (0 : ℝ) 1 zero_le_one
    refine ⟨ha, hb, hr, hs, (fun p => (f (proj p)).val), (fun p => (f (proj p)).property),
      ⟨?_, ?_⟩, ?_⟩
    · intro hp
      apply hplus _ _ hp
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (plusPosterior_is_prob ha hb hp))
    · intro hm
      apply hminus _ _ hm
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (minusPosterior_is_prob ha hb hm))
    · intro x y
      have hproj : LipschitzWith 1 proj := LipschitzWith.projIcc zero_le_one
      have hprojected := hproj.dist_le_mul x y
      change dist (proj x) (proj y) ≤ (1 : ℝ) * dist x y at hprojected
      rw [one_mul] at hprojected
      have h := hlip.dist_le_mul (proj x) (proj y)
      change dist (f (proj x)).val (f (proj y)).val ≤ L * dist (proj x) (proj y) at h
      simpa only [Real.dist_eq] using h.trans (mul_le_mul_of_nonneg_left hprojected hL)

theorem LipschitzProfile.response_gap {a b r s L : ℝ} (h : LipschitzProfile a b r s L)
    (hp : 0 < plusWeight a b) (hm : 0 < minusWeight a b) :
    |r - s| ≤ L * |plusPosterior a b - minusPosterior a b| := by
  obtain ⟨-, -, -, -, f, -, hf, hL⟩ := h
  simpa only [hf.1 hp, hf.2 hm] using hL (plusPosterior a b) (minusPosterior a b)

theorem bounded_decoder_upper_exact {c L : ℝ} (hc : 0 < c) (hc' : c < 1 / 3) (hL : 12 * c < L) :
    ∃ a b r s : ℝ, LipschitzProfile a b r s L ∧
      max (aliceRegret c a b r s) (bobRegret c a b r s) =
        3 * c * (1 / 3 - c) / (L - 6 * c) := by
  let t := 4 * c / (L - 6 * c)
  have hden : 0 < L - 6 * c := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t < 2 / 3 := by
    dsimp [t]
    apply (div_lt_iff₀ hden).2
    linarith
  have hSlope : requiredSlope c t = L := by
    rw [requiredSlope_formula ht]
    dsimp [t]
    field_simp
    ring
  obtain ⟨ha, hb, hr, hs⟩ := perturbed_strategies hc hc' ht ht'
  refine ⟨perturbedA t, perturbedB t, equilibriumR c, equilibriumS c, ?_, ?_⟩
  · refine ⟨ha, hb, hr, hs, decoder c t, decoder_is_prob hc hc' t, decoder_values hc ht ht', ?_⟩
    intro x y
    rw [← hSlope]
    exact decoder_lipschitz hc ht x y
  · have heq : 3 * (1 / 3 - c) * t / 4 = 3 * c * (1 / 3 - c) / (L - 6 * c) := by
      dsimp [t]
      ring
    obtain ⟨ha, hb⟩ := exact_perturbed_regrets c ht
    rw [ha, hb, max_eq_right (by positivity), heq]

theorem bounded_decoder_upper {c L : ℝ} (hc : 0 < c) (hc' : c < 1 / 3)
    (hL : 12 * c < L) :
    ∃ a b r s : ℝ, LipschitzProfile a b r s L ∧
      RegretBound c a b r s (3 * c * (1 / 3 - c) / (L - 6 * c)) := by
  obtain ⟨a, b, r, s, hprofile, hmax⟩ := bounded_decoder_upper_exact hc hc' hL
  refine ⟨a, b, r, s, hprofile, (regretBound_iff _ _ _ _ _ _).2 ?_⟩
  rw [← hmax]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

open Filter Topology

def admissibleRegrets (c L : ℝ) : Set ℝ :=
  {ε | ∃ a b r s : ℝ, LipschitzProfile a b r s L ∧ RegretBound c a b r s ε}

def optimalRegret (c L : ℝ) : ℝ := sInf (admissibleRegrets c L)

theorem admissibleRegrets_nonempty (c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (admissibleRegrets c L).Nonempty := by
  let ε := max (aliceRegret c 0 0 0 0) (bobRegret c 0 0 0 0)
  have h0 : IsProb 0 := ⟨le_rfl, zero_le_one⟩
  refine ⟨ε, 0, 0, 0, 0, ⟨h0, h0, h0, h0, (fun _ ↦ 0), (fun _ ↦ h0), ?_, ?_⟩, ?_⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · intro x y
    simpa only [sub_self, abs_zero] using mul_nonneg hL (abs_nonneg (x - y))
  · exact (regretBound_iff _ _ _ _ _ _).2 ⟨le_max_left _ _, le_max_right _ _⟩

theorem admissibleRegrets_bddBelow (c L : ℝ) : BddBelow (admissibleRegrets c L) := by
  refine ⟨0, ?_⟩
  intro ε hε
  obtain ⟨a, b, r, s, hp, hr⟩ := hε
  exact regret_bound_nonneg hp.1 hp.2.1 hr

/-- Infimizing attainable bounds gives the infimum of actual maximum regrets. -/
theorem optimalRegret_eq_sInf_max (c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    optimalRegret c L =
      sInf {ε : ℝ | ∃ a b r s : ℝ, LipschitzProfile a b r s L ∧
        ε = max (aliceRegret c a b r s) (bobRegret c a b r s)} := by
  let actual : Set ℝ := {ε | ∃ a b r s : ℝ, LipschitzProfile a b r s L ∧
    ε = max (aliceRegret c a b r s) (bobRegret c a b r s)}
  change sInf (admissibleRegrets c L) = sInf actual
  have hsub : actual ⊆ admissibleRegrets c L := by
    rintro _ ⟨a, b, r, s, hp, rfl⟩
    exact ⟨a, b, r, s, hp, (regretBound_iff _ _ _ _ _ _).2 ⟨le_max_left _ _, le_max_right _ _⟩⟩
  have hnonempty : actual.Nonempty := by
    obtain ⟨_, a, b, r, s, hp, _⟩ := admissibleRegrets_nonempty c hL
    exact ⟨_, a, b, r, s, hp, rfl⟩
  have hbdd := admissibleRegrets_bddBelow c L
  apply le_antisymm
  · exact le_csInf hnonempty (fun _ hx => csInf_le hbdd (hsub hx))
  · apply le_csInf (admissibleRegrets_nonempty c hL)
    rintro ε ⟨a, b, r, s, hp, hr⟩
    have hmem : max (aliceRegret c a b r s) (bobRegret c a b r s) ∈ actual :=
      ⟨a, b, r, s, hp, rfl⟩
    obtain ⟨ha, hb⟩ := (regretBound_iff _ _ _ _ _ _).1 hr
    exact (csInf_le (hbdd.mono hsub) hmem).trans (max_le ha hb)

theorem optimal_regret_lower {c L : ℝ} (hc : 0 < c) (hc' : c < 1 / 3) (hL : 0 ≤ L) :
    min ((1 / 3 - c) / 16) (2 * c / (12 + 16 * L / (9 * (1 / 3 - c)))) ≤
      optimalRegret c L := by
  apply le_csInf (admissibleRegrets_nonempty c hL)
  intro ε hε
  obtain ⟨a, b, r, s, hp, hr⟩ := hε
  exact lipschitz_regret_lower hc hc' hL hr hp.response_gap

theorem optimal_regret_pos {c L : ℝ} (hc : 0 < c) (hc' : c < 1 / 3) (hL : 0 ≤ L) :
    0 < optimalRegret c L := by
  have hδ : 0 < 1 / 3 - c := sub_pos.mpr hc'
  exact (lt_min (by positivity) (by positivity)).trans_le (optimal_regret_lower hc hc' hL)

def upperRate (c L : ℝ) : ℝ := 3 * c * (1 / 3 - c) / (L - 6 * c)

def localDenominator (c ε : ℝ) : ℝ :=
  (1 / 3 - c - 12 * ε) * (3 * (1 - 4 * ε / (1 / 3 - c)))

def lowerRate (c L : ℝ) : ℝ := 2 * c / (12 + 2 * L / localDenominator c (upperRate c L))

private theorem positive_local_factors {c ε : ℝ} (hc' : c < 1 / 3)
    (hε : ε < (1 / 3 - c) / 16) :
    0 < 1 / 3 - c - 12 * ε ∧ 0 < 3 * (1 - 4 * ε / (1 / 3 - c)) := by
  have hd : 0 < 1 / 3 - c := sub_pos.mpr hc'
  have hdiv : 4 * ε / (1 / 3 - c) < 1 := (div_lt_iff₀ hd).2 (by linarith)
  exact ⟨by linarith, by linarith⟩

private theorem localDenominator_pos {c ε : ℝ} (hc' : c < 1 / 3)
    (hε : ε < (1 / 3 - c) / 16) : 0 < localDenominator c ε := by
  obtain ⟨h₁, h₂⟩ := positive_local_factors hc' hε
  exact mul_pos h₁ h₂

private theorem localDenominator_antitone {c ε t : ℝ} (hc' : c < 1 / 3)
    (ht : t < (1 / 3 - c) / 16) (he : ε ≤ t) :
    localDenominator c t ≤ localDenominator c ε := by
  obtain ⟨ht₁, ht₂⟩ := positive_local_factors hc' ht
  have h₁ : 1 / 3 - c - 12 * t ≤ 1 / 3 - c - 12 * ε := by linarith
  have hdiv : 4 * ε / (1 / 3 - c) ≤ 4 * t / (1 / 3 - c) :=
    div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hc'.le)
  have h₂ : 3 * (1 - 4 * t / (1 / 3 - c)) ≤ 3 * (1 - 4 * ε / (1 / 3 - c)) := by
    linarith
  exact mul_le_mul h₁ h₂ ht₂.le (ht₁.le.trans h₁)

private theorem upperRate_small {c L : ℝ} (hc : 0 < c) (hc' : c < 1 / 3)
    (hL : 54 * c < L) : 0 < upperRate c L ∧ upperRate c L < (1 / 3 - c) / 16 := by
  have hd : 0 < 1 / 3 - c := sub_pos.mpr hc'
  have hden : 0 < L - 6 * c := by linarith
  unfold upperRate
  refine ⟨by positivity, (div_lt_iff₀ hden).2 ?_⟩
  nlinarith only [mul_pos hd (show 0 < L - 54 * c by linarith)]

private theorem lowerRate_le_small_regret {c L a b r s ε : ℝ}
    (hc : 0 < c) (hc' : c < 1 / 3) (hL : 54 * c < L) (he : ε ≤ upperRate c L)
    (hp : LipschitzProfile a b r s L) (hr : RegretBound c a b r s ε) :
    lowerRate c L ≤ ε := by
  have hL₀ : 0 ≤ L := by linarith
  have ht := (upperRate_small hc hc' hL).2
  have hε := he.trans_lt ht
  have hlocal := local_lipschitz_regret_bound hc hc' hL₀ hε hr hp.response_gap
  change 2 * c ≤ 12 * ε + L * (2 * ε / localDenominator c ε) at hlocal
  have he₀ := regret_bound_nonneg hp.1 hp.2.1 hr
  have hd := localDenominator_pos hc' ht
  have hdiv : 2 * ε / localDenominator c ε ≤ 2 * ε / localDenominator c (upperRate c L) :=
    div_le_div_of_nonneg_left (by positivity) hd (localDenominator_antitone hc' ht he)
  unfold lowerRate
  apply (div_le_iff₀ (show 0 < 12 + 2 * L / localDenominator c (upperRate c L) by positivity)).2
  calc
    2 * c ≤ 12 * ε + L * (2 * ε / localDenominator c (upperRate c L)) :=
      hlocal.trans (add_le_add_right (mul_le_mul_of_nonneg_left hdiv hL₀) _)
    _ = ε * (12 + 2 * L / localDenominator c (upperRate c L)) := by ring

theorem optimal_regret_sandwich {c L : ℝ} (hc : 0 < c) (hc' : c < 1 / 3)
    (hL : 54 * c < L) :
    lowerRate c L ≤ optimalRegret c L ∧ optimalRegret c L ≤ upperRate c L := by
  have hupper : upperRate c L ∈ admissibleRegrets c L :=
    bounded_decoder_upper hc hc' (by linarith)
  have hlow : lowerRate c L ≤ upperRate c L := by
    obtain ⟨a, b, r, s, hp, hr⟩ := hupper
    exact lowerRate_le_small_regret hc hc' hL le_rfl hp hr
  constructor
  · apply le_csInf ⟨_, hupper⟩
    intro ε hε
    obtain ⟨aa, bb, rr, ss, hpp, hrr⟩ := hε
    rcases le_total ε (upperRate c L) with h | h
    · exact lowerRate_le_small_regret hc hc' hL h hpp hrr
    · exact hlow.trans h
  · exact csInf_le (admissibleRegrets_bddBelow c L) hupper

theorem optimal_regret_sharp_limit {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 3) :
    Tendsto (fun L ↦ L * optimalRegret c L) atTop (𝓝 (3 * c * (1 / 3 - c))) := by
  have hid : Tendsto (fun L : ℝ ↦ L) atTop atTop := tendsto_id
  have hinv : Tendsto (fun L : ℝ ↦ L⁻¹) atTop (𝓝 0) := hid.inv_tendsto_atTop
  have hshift : Tendsto (fun L : ℝ ↦ L - 6 * c) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-(6 * c)) hid
  have hup : Tendsto (upperRate c) atTop (𝓝 0) := by
    change Tendsto (fun L ↦ 3 * c * (1 / 3 - c) / (L - 6 * c)) atTop (𝓝 0)
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
      hshift.inv_tendsto_atTop.const_mul (3 * c * (1 / 3 - c))
  have hden : Tendsto (fun L ↦ localDenominator c (upperRate c L)) atTop (𝓝 ((1 / 3 - c) * 3)) := by
    have hm := (hup.const_mul 12).const_sub (1 / 3 - c)
    have hw := (((hup.const_mul 4).div_const (1 / 3 - c)).const_sub 1).const_mul 3
    simpa only [localDenominator, mul_zero, zero_div, sub_zero, mul_one] using hm.mul hw
  have htwelve : Tendsto (fun L : ℝ ↦ L⁻¹ * 12) atTop (𝓝 0) := by
    simpa only [zero_mul] using hinv.mul_const 12
  have hlower_den := ((htwelve.mul hden).const_add 2)
  have hlower := (hden.const_mul (2 * c)).div hlower_den
    (show (2 : ℝ) + 0 * ((1 / 3 - c) * 3) ≠ 0 by norm_num)
  have hlower' : Tendsto (fun L ↦ L * lowerRate c L) atTop (𝓝 (3 * c * (1 / 3 - c))) := by
    have heq : 2 * c * ((1 / 3 - c) * 3) / (2 + 0 * ((1 / 3 - c) * 3)) =
        3 * c * (1 / 3 - c) := by ring
    rw [heq] at hlower
    apply hlower.congr'
    filter_upwards [eventually_gt_atTop (54 * c)] with L hL
    have hL₀ : 0 < L := by linarith
    have hD := localDenominator_pos hc' (upperRate_small hc hc' hL).2
    have hp : 0 < 12 + 2 * L / localDenominator c (upperRate c L) := by positivity
    have hp' : 0 < 2 + L⁻¹ * 12 * localDenominator c (upperRate c L) := by positivity
    change 2 * c * localDenominator c (upperRate c L) /
      (2 + L⁻¹ * 12 * localDenominator c (upperRate c L)) = L * lowerRate c L
    unfold lowerRate
    field_simp
    ring
  have hupper_den := (hinv.const_mul (6 * c)).const_sub 1
  have hupper := (tendsto_const_nhds (x := 3 * c * (1 / 3 - c))).div hupper_den
    (show (1 : ℝ) - 6 * c * 0 ≠ 0 by norm_num)
  have hupper' : Tendsto (fun L ↦ L * upperRate c L) atTop (𝓝 (3 * c * (1 / 3 - c))) := by
    simp only [mul_zero, sub_zero, div_one] at hupper
    apply hupper.congr'
    filter_upwards [eventually_gt_atTop (54 * c)] with L hL
    have hL₀ : 0 < L := by linarith
    have hshift₀ : 0 < L - 6 * c := by linarith
    have hd : 1 - 6 * c * L⁻¹ ≠ 0 := by
      have heq : 1 - 6 * c * L⁻¹ = (L - 6 * c) / L := by
        field_simp
      rw [heq]
      exact (div_pos hshift₀ hL₀).ne'
    change 3 * c * (1 / 3 - c) / (1 - 6 * c * L⁻¹) = L * upperRate c L
    unfold upperRate
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower' hupper'
  · filter_upwards [eventually_gt_atTop (54 * c)] with L hL
    exact mul_le_mul_of_nonneg_left (optimal_regret_sandwich hc hc' hL).1 (by linarith)
  · filter_upwards [eventually_gt_atTop (54 * c)] with L hL
    exact mul_le_mul_of_nonneg_left (optimal_regret_sandwich hc hc' hL).2 (by linarith)

def perturbation (n : ℕ) : ℝ := (1 / (↑n + 1)) / 3

theorem perturbation_positive (n : ℕ) : 0 < perturbation n := by unfold perturbation; positivity

theorem perturbation_small (n : ℕ) : perturbation n < 2 / 3 := by
  unfold perturbation
  have hden : 0 < (↑n : ℝ) + 1 := by positivity
  have hone : 1 / ((↑n : ℝ) + 1) ≤ 1 :=
    (div_le_iff₀ hden).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

theorem perturbation_tendsto : Tendsto perturbation atTop (𝓝 0) := by
  unfold perturbation
  change Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) / 3) atTop (𝓝 0)
  simpa only [zero_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 3

theorem approximate_regret_arbitrarily_small {c η : ℝ} (hc : 0 < c) (hc' : c < 1 / 3)
    (hη : 0 < η) :
    ∃ a b r s : ℝ, IsProb a ∧ IsProb b ∧ IsProb r ∧ IsProb s ∧
      PosteriorBased a b r s ∧ RegretBound c a b r s η := by
  have htend : Tendsto (fun n ↦ 3 * (1 / 3 - c) * perturbation n / 4) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      (perturbation_tendsto.const_mul (3 * (1 / 3 - c))).div_const 4
  obtain ⟨n, hn⟩ := (htend.eventually_lt_const hη).exists
  obtain ⟨ha, hb, hr, hs⟩ :=
    perturbed_strategies hc hc' (perturbation_positive n) (perturbation_small n)
  obtain ⟨hpost, hreg⟩ :=
    approximate_posterior_equilibrium hc hc' (perturbation_positive n) (perturbation_small n)
  refine ⟨perturbedA (perturbation n), perturbedB (perturbation n), equilibriumR c,
    equilibriumS c, ha, hb, hr, hs, hpost, ?_⟩
  exact ⟨fun a b ha hb ↦ (hreg.1 a b ha hb).trans hn.le,
    fun r s hr hs ↦ (hreg.2 r s hr hs).trans hn.le⟩

/-- Valid profiles for which Bob's responses factor through the on-path posterior. -/
def posteriorProfiles : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | IsProb p.1 ∧ IsProb p.2.1 ∧ IsProb p.2.2.1 ∧ IsProb p.2.2.2 ∧
    PosteriorBased p.1 p.2.1 p.2.2.1 p.2.2.2}

theorem equilibrium_in_closure {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 3) :
    ((1 / 3 : ℝ), (2 / 3 : ℝ), equilibriumR c, equilibriumS c) ∈ closure posteriorProfiles := by
  have ha : Tendsto (fun n ↦ perturbedA (perturbation n)) atTop (𝓝 (1 / 3)) := by
    simpa only [perturbedA, add_zero] using perturbation_tendsto.const_add (1 / 3)
  have hb : Tendsto (fun n ↦ perturbedB (perturbation n)) atTop (𝓝 (2 / 3)) := by
    simpa only [perturbedB, zero_div, add_zero] using
      (perturbation_tendsto.div_const 2).const_add (2 / 3)
  have hr : Tendsto (fun _ : ℕ ↦ equilibriumR c) atTop (𝓝 (equilibriumR c)) := tendsto_const_nhds
  have hs : Tendsto (fun _ : ℕ ↦ equilibriumS c) atTop (𝓝 (equilibriumS c)) := tendsto_const_nhds
  apply mem_closure_of_tendsto (ha.prodMk_nhds (hb.prodMk_nhds (hr.prodMk_nhds hs)))
  apply Eventually.of_forall
  intro n
  have ht := perturbation_positive n
  have ht' := perturbation_small n
  obtain ⟨hpa, hpb, hpr, hps⟩ := perturbed_strategies hc hc' ht ht'
  exact ⟨hpa, hpb, hpr, hps, (approximate_posterior_equilibrium hc hc' ht ht').1⟩

theorem equilibrium_outside {c : ℝ} (hc : 0 < c) :
    ((1 / 3 : ℝ), (2 / 3 : ℝ), equilibriumR c, equilibriumS c) ∉ posteriorProfiles := by
  rintro ⟨-, -, -, -, f, -, hp, hm⟩
  norm_num [plusWeight, minusWeight, plusPosterior, minusPosterior] at hp hm
  unfold equilibriumR at hp
  unfold equilibriumS at hm
  linarith

theorem posteriorProfiles_not_closed {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 3) :
    ¬ IsClosed posteriorProfiles := by
  intro h
  have hmem := equilibrium_in_closure hc hc'
  rw [h.closure_eq] at hmem
  exact equilibrium_outside hc hmem

end

end PosteriorRegret

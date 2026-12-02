import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Exact recovery with small ℓ₁ noise

The state coordinates carry the squared Euclidean norm 'stateSq'. The coordinates
returned by a decoder are before the invertible diagonal target map. Thus the
squared target error is the quadratic form 'targetSq' on the difference.
-/
namespace SmallNoiseRecovery

noncomputable section

abbrev State := ℝ × ℝ × ℝ × ℝ
abbrev Report := ℝ × ℝ

inductive Axis
  | first
  | second

def weight : Axis → ℝ
  | .first => 3 / 2
  | .second => 5 / 4

def stateSq (x : State) : ℝ :=
  x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2

def reportSq (y : Report) : ℝ := y.1 ^ 2 + y.2 ^ 2

def target (x : State) : State :=
  (Real.sqrt (3 / 2) * x.1, Real.sqrt (5 / 4) * x.2.1, x.2.2.1, x.2.2.2)

def targetSq (x : State) : ℝ :=
  (3 / 2) * x.1 ^ 2 + (5 / 4) * x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2

theorem target_surjective : Function.Surjective target := by
  rintro ⟨u, v, z, w⟩
  refine ⟨(u / Real.sqrt (3 / 2), v / Real.sqrt (5 / 4), z, w), ?_⟩
  have hu : Real.sqrt (3 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hv : Real.sqrt (5 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  simp only [target, Prod.mk.injEq, and_true]
  constructor <;> field_simp

theorem every_target_decoder (D : Report → State) :
    ∃ C : Report → State, ∀ y, target (C y) = D y := by
  choose C hC using fun y => target_surjective (D y)
  exact ⟨C, hC⟩

theorem target_linear : ∃ Q : State →ₗ[ℝ] State, ∀ f, Q f = target f := by
  refine ⟨{ toFun := target, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · rintro ⟨x₁, x₂, z, w⟩ ⟨u₁, u₂, v, t⟩
    simp [target, mul_add]
  · rintro t ⟨x₁, x₂, z, w⟩
    simp [target, mul_left_comm]

theorem target_sub (x u : State) : target (x - u) = target x - target u := by
  rcases x with ⟨x₁, x₂, z, w⟩
  rcases u with ⟨u₁, u₂, v, t⟩
  simp [target, mul_sub]

theorem normSq_target (x : State) : stateSq (target x) = targetSq x := by
  have h₁ : Real.sqrt (3 / 2 : ℝ) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have h₂ : Real.sqrt (5 / 4 : ℝ) ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
  simp only [stateSq, target, targetSq, mul_pow, h₁, h₂]

theorem targetSq_nonneg (x : State) : 0 ≤ targetSq x := by
  unfold targetSq
  positivity

def observe (x : State) : Report := (x.1, x.2.1)

def axis (j : Axis) (θ : ℝ) : Report :=
  match j with
  | .first => (θ, 0)
  | .second => (0, θ)

def lift (j : Axis) (θ : ℝ) : State :=
  match j with
  | .first => (θ, 0, 0, 0)
  | .second => (0, θ, 0, 0)

theorem observe_surjective : Function.Surjective observe := by
  intro y
  exact ⟨(y.1, y.2, 0, 0), Prod.eta _⟩

theorem observe_lift (j : Axis) (θ : ℝ) : observe (lift j θ) = axis j θ := by
  cases j <;> rfl

def Model (f : State) : Prop := stateSq f ≤ 1

def Noise (η : ℝ) (e : Report) : Prop := |e.1| + |e.2| ≤ η

def loss (D : Report → State) (f : State) (e : Report) : ℝ :=
  targetSq (f - D (observe f + e))

theorem loss_eq_target_error (D : Report → State) (f : State) (e : Report) :
    loss D f e = stateSq (target f - target (D (observe f + e))) := by
  rw [← target_sub, normSq_target]
  rfl

def objective (η c d : ℝ) : ℝ := c + η ^ 2 * d

/-- Feasibility for the source's zero-report program in direction 'j'. -/
def LowerFeasible (j : Axis) (c d : ℝ) : Prop :=
  0 ≤ c ∧ 0 ≤ d ∧ ∀ (h : State), observe h = 0 → ∀ (θ : ℝ),
    targetSq (h - lift j θ) ≤ c * stateSq (h - lift j θ) + d * θ ^ 2

theorem lowerFeasible_iff (j : Axis) (c d : ℝ) :
    LowerFeasible j c d ↔ 1 ≤ c ∧ 0 ≤ d ∧ weight j ≤ c + d := by
  constructor
  · rintro ⟨_, hd, h⟩
    have hc := h (0, 0, 1, 0) rfl 0
    have hs := h 0 rfl 1
    cases j <;>
      norm_num [stateSq, targetSq, lift, weight] at hc hs ⊢ <;>
      exact ⟨hc, hd, by linarith⟩
  · rintro ⟨hc, hd, hs⟩
    refine ⟨by linarith, hd, ?_⟩
    rintro ⟨x₁, x₂, z, w⟩ hx θ
    change (x₁, x₂) = (0, 0) at hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    have hz := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg z)
    have hw := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg w)
    have hθ := mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg θ)
    cases j <;>
      simp [weight] at hθ <;>
      simp [targetSq, stateSq, lift] <;>
      nlinarith only [hz, hw, hθ]

/-- The minimum has unique weights even when zero weights are allowed. -/
theorem lower_unique (j : Axis) {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    LowerFeasible j 1 (weight j - 1) ∧
      ∀ c d, LowerFeasible j c d →
        objective η 1 (weight j - 1) ≤ objective η c d ∧
          (objective η c d = objective η 1 (weight j - 1) ↔
            c = 1 ∧ d = weight j - 1) := by
  refine ⟨(lowerFeasible_iff j 1 _).2 ⟨le_rfl, ?_, by ring_nf; exact le_rfl⟩, ?_⟩
  · cases j <;> norm_num [weight]
  intro c d h
  obtain ⟨hc, _, hs⟩ := (lowerFeasible_iff j c d).1 h
  have hpos : 0 < η ^ 2 := by positivity
  have hrem : 0 < 1 - η ^ 2 := by nlinarith only [hη, hη₁, mul_pos hη (sub_pos.mpr hη₁)]
  have hc₀ := mul_nonneg hrem.le (sub_nonneg.mpr hc)
  have hs₀ := mul_nonneg hpos.le (sub_nonneg.mpr hs)
  have hdif : objective η c d - objective η 1 (weight j - 1) =
      (1 - η ^ 2) * (c - 1) + η ^ 2 * (c + d - weight j) := by
    unfold objective
    ring
  refine ⟨by linarith, ?_⟩
  constructor
  · intro he
    have h₁ : (1 - η ^ 2) * (c - 1) = 0 := by linarith
    have h₂ : η ^ 2 * (c + d - weight j) = 0 := by linarith
    have hc' := (mul_eq_zero.mp h₁).resolve_left hrem.ne'
    have hs' := (mul_eq_zero.mp h₂).resolve_left hpos.ne'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem first_selected {η : ℝ} (hη : 0 < η) :
    objective η 1 (weight .first - 1) - objective η 1 (weight .second - 1) =
      η ^ 2 / 4 ∧
    objective η 1 (weight .second - 1) < objective η 1 (weight .first - 1) := by
  have he : objective η 1 (weight .first - 1) - objective η 1 (weight .second - 1) =
      η ^ 2 / 4 := by unfold objective weight; ring
  exact ⟨he, sub_pos.mp (he ▸ by positivity)⟩

def regularizer (j : Axis) (y : Report) : State :=
  match j with
  | .first => (y.1 / 3, y.2, 0, 0)
  | .second => (y.1, y.2 / 5, 0, 0)

def RegularizerConstraint (j : Axis) (f : State) (y : Report) : Prop :=
  match j with
  | .first => f.2.1 = y.2
  | .second => f.1 = y.1

def regularizerObjective (j : Axis) (y : Report) (f : State) : ℝ :=
  stateSq f + (weight j - 1) * reportSq (y - observe f)

theorem regularizer_unique (j : Axis) (y : Report) :
    RegularizerConstraint j (regularizer j y) y ∧
      ∀ f, RegularizerConstraint j f y →
        regularizerObjective j y (regularizer j y) ≤ regularizerObjective j y f ∧
        (regularizerObjective j y (regularizer j y) = regularizerObjective j y f ↔
          f = regularizer j y) := by
  rcases y with ⟨u, v⟩
  cases j
  · refine ⟨rfl, ?_⟩
    rintro ⟨x₁, x₂, z, w⟩ hx
    change x₂ = v at hx
    subst x₂
    have he : regularizerObjective .first (u, v) (x₁, v, z, w) -
        regularizerObjective .first (u, v) (regularizer .first (u, v)) =
        (3 / 2) * (x₁ - u / 3) ^ 2 + z ^ 2 + w ^ 2 := by
      simp [regularizerObjective, stateSq, reportSq, observe, weight, regularizer]
      ring
    refine ⟨by nlinarith only [he, sq_nonneg (x₁ - u / 3), sq_nonneg z, sq_nonneg w], ?_⟩
    constructor
    · intro h
      have h₁ : (x₁ - u / 3) ^ 2 = 0 := by
        nlinarith only [he, h, sq_nonneg (x₁ - u / 3), sq_nonneg z, sq_nonneg w]
      have hz : z ^ 2 = 0 := by
        nlinarith only [he, h, sq_nonneg (x₁ - u / 3), sq_nonneg z, sq_nonneg w]
      have hw : w ^ 2 = 0 := by
        nlinarith only [he, h, sq_nonneg (x₁ - u / 3), sq_nonneg z, sq_nonneg w]
      simp [regularizer, sub_eq_zero.mp (sq_eq_zero_iff.mp h₁),
        sq_eq_zero_iff.mp hz, sq_eq_zero_iff.mp hw]
    · intro h
      rw [h]
  · refine ⟨rfl, ?_⟩
    rintro ⟨x₁, x₂, z, w⟩ hx
    change x₁ = u at hx
    subst x₁
    have he : regularizerObjective .second (u, v) (u, x₂, z, w) -
        regularizerObjective .second (u, v) (regularizer .second (u, v)) =
        (5 / 4) * (x₂ - v / 5) ^ 2 + z ^ 2 + w ^ 2 := by
      simp [regularizerObjective, stateSq, reportSq, observe, weight, regularizer]
      ring
    refine ⟨by nlinarith only [he, sq_nonneg (x₂ - v / 5), sq_nonneg z, sq_nonneg w], ?_⟩
    constructor
    · intro h
      have h₂ : (x₂ - v / 5) ^ 2 = 0 := by
        nlinarith only [he, h, sq_nonneg (x₂ - v / 5), sq_nonneg z, sq_nonneg w]
      have hz : z ^ 2 = 0 := by
        nlinarith only [he, h, sq_nonneg (x₂ - v / 5), sq_nonneg z, sq_nonneg w]
      have hw : w ^ 2 = 0 := by
        nlinarith only [he, h, sq_nonneg (x₂ - v / 5), sq_nonneg z, sq_nonneg w]
      simp [regularizer, sub_eq_zero.mp (sq_eq_zero_iff.mp h₂),
        sq_eq_zero_iff.mp hz, sq_eq_zero_iff.mp hw]
    · intro h
      rw [h]

/-- A source domination program evaluated at the fixed first regularizer. -/
def DirectionFeasible (i : Axis) (c d : ℝ) : Prop :=
  0 ≤ c ∧ 0 ≤ d ∧ ∀ (h : State) (θ : ℝ),
    targetSq (h - lift i θ - regularizer .first (observe h)) ≤
      c * stateSq (h - lift i θ) + d * θ ^ 2

theorem directionFeasible_iff (i : Axis) (c d : ℝ) :
    DirectionFeasible i c d ↔ 0 ≤ c ∧ 0 ≤ d ∧ ∀ (f : State) (θ : ℝ),
      loss (regularizer .first) f (axis i θ) ≤ c * stateSq f + d * θ ^ 2 := by
  have hObs (f g : State) : observe (f + g) = observe f + observe g := rfl
  constructor
  · rintro ⟨hc, hd, h⟩
    refine ⟨hc, hd, fun f θ => ?_⟩
    simpa only [hObs, observe_lift, add_sub_cancel_right, loss] using h (f + lift i θ) θ
  · rintro ⟨hc, hd, h⟩
    refine ⟨hc, hd, fun f θ => ?_⟩
    have he : observe (f - lift i θ) + axis i θ = observe f := by
      rw [← observe_lift, ← hObs, sub_add_cancel]
    simpa only [loss, he] using h (f - lift i θ) θ

/-- Exact completion of a square for the coordinatewise shrinkage. -/
theorem shrinkage (a x θ : ℝ) (ha : 1 ≤ a) :
    a * (x - (1 - 1 / a) * (x + θ)) ^ 2 ≤ x ^ 2 + (a - 1) * θ ^ 2 := by
  have ha₀ : 0 < a := by linarith
  have he : x ^ 2 + (a - 1) * θ ^ 2 - a * (x - (1 - 1 / a) * (x + θ)) ^ 2 =
      ((a - 1) / a) * (x + θ) ^ 2 := by
    field_simp
    ring
  linarith only [he, mul_nonneg (div_nonneg (sub_nonneg.mpr ha) ha₀.le) (sq_nonneg (x + θ))]

theorem selected_loss_bound (f : State) (e : Report) :
    loss (regularizer .first) f e ≤ stateSq f + (1 / 2) * e.1 ^ 2 + (5 / 4) * e.2 ^ 2 := by
  rcases f with ⟨x₁, x₂, z, w⟩
  rcases e with ⟨e₁, e₂⟩
  have h := shrinkage (3 / 2) x₁ e₁ (by norm_num)
  norm_num at h
  simp [loss, targetSq, stateSq, regularizer, observe]
  nlinarith only [h, sq_nonneg x₂]

def firstWitness (η : ℝ) : State := (-η, 0, Real.sqrt (1 - η ^ 2), 0)

def secondWitness : State := (0, 0, 1, 0)

def selectedWitness (i : Axis) (η : ℝ) : State :=
  match i with
  | .first => firstWitness η
  | .second => secondWitness

def selectedNoiseWeight (i : Axis) : ℝ :=
  match i with
  | .first => 1 / 2
  | .second => 5 / 4

theorem firstWitness_unit {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    stateSq (firstWitness η) = 1 := by
  have hs : 0 ≤ 1 - η ^ 2 := by nlinarith only [hη₁, mul_nonneg hη (sub_nonneg.mpr hη₁)]
  simp [stateSq, firstWitness, Real.sq_sqrt hs]

theorem selectedWitness_unit (i : Axis) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    stateSq (selectedWitness i η) = 1 := by
  cases i
  · exact firstWitness_unit hη hη₁
  · norm_num [selectedWitness, stateSq, secondWitness]

theorem selectedWitness_exact (i : Axis) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    loss (regularizer .first) (selectedWitness i η) (axis i η) =
      objective η 1 (selectedNoiseWeight i) := by
  have hs : 0 ≤ 1 - η ^ 2 := by nlinarith only [hη₁, mul_nonneg hη (sub_nonneg.mpr hη₁)]
  cases i <;>
    simp [loss, targetSq, regularizer, observe, axis, selectedWitness, firstWitness, secondWitness,
      selectedNoiseWeight, objective, Real.sq_sqrt hs] <;> ring

/-- The infimum defining each 'M_{i,1}' is an attained minimum. -/
theorem selected_program_exact (i : Axis) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    DirectionFeasible i 1 (selectedNoiseWeight i) ∧
      IsLeast {b : ℝ | ∃ c d, DirectionFeasible i c d ∧ objective η c d = b}
        (objective η 1 (selectedNoiseWeight i)) := by
  have hf : DirectionFeasible i 1 (selectedNoiseWeight i) := by
    apply (directionFeasible_iff i 1 _).2
    refine ⟨by norm_num, ?_, ?_⟩
    · cases i <;> norm_num [selectedNoiseWeight]
    · intro f θ
      have hb := selected_loss_bound f (axis i θ)
      cases i <;> simpa [axis, selectedNoiseWeight, mul_comm] using hb
  refine ⟨hf, ⟨⟨1, selectedNoiseWeight i, hf, rfl⟩, ?_⟩⟩
  rintro b ⟨c, d, hd, rfl⟩
  have hw := (directionFeasible_iff i c d).1 hd |>.2.2 (selectedWitness i η) η
  rw [selectedWitness_unit i hη hη₁, selectedWitness_exact i hη hη₁] at hw
  simpa [objective, mul_comm] using hw

theorem off_diagonal_gap {η : ℝ} (hη : 0 < η) :
    objective η 1 (selectedNoiseWeight .second) -
      objective η 1 (selectedNoiseWeight .first) = 3 * η ^ 2 / 4 ∧
    objective η 1 (selectedNoiseWeight .first) <
      objective η 1 (selectedNoiseWeight .second) := by
  have he : objective η 1 (selectedNoiseWeight .second) -
      objective η 1 (selectedNoiseWeight .first) = 3 * η ^ 2 / 4 := by
    unfold objective selectedNoiseWeight
    ring
  exact ⟨he, sub_pos.mp (he ▸ by positivity)⟩

def optimal (y : Report) : State := (y.1 / 3, y.2 / 5, 0, 0)

theorem optimal_linear : ∃ T : Report →ₗ[ℝ] State, ∀ y, T y = optimal y := by
  refine ⟨{ toFun := optimal, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · rintro ⟨x, y⟩ ⟨u, v⟩
    simp [optimal, add_div]
  · rintro t ⟨x, y⟩
    simp [optimal, mul_div_assoc]

theorem optimal_loss_bound (f : State) (e : Report) :
    loss optimal f e ≤ stateSq f + (1 / 2) * e.1 ^ 2 + (1 / 4) * e.2 ^ 2 := by
  rcases f with ⟨x₁, x₂, z, w⟩
  rcases e with ⟨e₁, e₂⟩
  have h₁ := shrinkage (3 / 2) x₁ e₁ (by norm_num)
  have h₂ := shrinkage (5 / 4) x₂ e₂ (by norm_num)
  norm_num at h₁ h₂
  simp [loss, targetSq, stateSq, optimal, observe]
  nlinarith only [h₁, h₂]

theorem noise_sq_bound {η : ℝ} {e : Report} (h : Noise η e) :
    e.1 ^ 2 + e.2 ^ 2 ≤ η ^ 2 := by
  have hn := add_nonneg (abs_nonneg e.1) (abs_nonneg e.2)
  have hs : (|e.1| + |e.2|) ^ 2 ≤ η ^ 2 := by
    exact (sq_le_sq₀ hn (hn.trans h)).mpr h
  nlinarith only [hs, sq_abs e.1, sq_abs e.2, mul_nonneg (abs_nonneg e.1) (abs_nonneg e.2)]

/-- A uniform bound over the full ℓ₁ noise ball. -/
def Bounds (η : ℝ) (D : Report → State) (b : ℝ) : Prop :=
  ∀ f e, Model f → Noise η e → loss D f e ≤ b

theorem selected_bound {η : ℝ} : Bounds η (regularizer .first) (1 + (5 / 4) * η ^ 2) := by
  intro f e hf he
  change stateSq f ≤ 1 at hf
  nlinarith only [selected_loss_bound f e, hf, noise_sq_bound he, sq_nonneg e.1]

theorem optimal_bound {η : ℝ} : Bounds η optimal (1 + η ^ 2 / 2) := by
  intro f e hf he
  change stateSq f ≤ 1 at hf
  nlinarith only [optimal_loss_bound f e, hf, noise_sq_bound he, sq_nonneg e.2]

theorem axis_noise (i : Axis) {η : ℝ} (hη : 0 ≤ η) : Noise η (axis i η) := by
  cases i <;> simp [Noise, axis, abs_of_nonneg hη]

theorem selected_worst_case {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    IsGreatest {b : ℝ | ∃ f e, Model f ∧ Noise η e ∧ loss (regularizer .first) f e = b}
      (1 + (5 / 4) * η ^ 2) := by
  refine ⟨⟨selectedWitness .second η, axis .second η,
      (selectedWitness_unit .second hη hη₁).le, axis_noise .second hη, ?_⟩, ?_⟩
  · rw [selectedWitness_exact .second hη hη₁]
    unfold objective selectedNoiseWeight
    ring
  · rintro b ⟨f, e, hf, he, rfl⟩
    exact selected_bound f e hf he

theorem optimal_fiber_witness {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    Model (firstWitness η) ∧ Model (-firstWitness η) ∧
      Noise η (axis .first η) ∧ Noise η (-axis .first η) ∧
      observe (firstWitness η) + axis .first η = 0 ∧
      observe (-firstWitness η) - axis .first η = 0 ∧
      targetSq (firstWitness η) = 1 + η ^ 2 / 2 := by
  have hu := firstWitness_unit hη hη₁
  have hv : stateSq (-firstWitness η) = stateSq (firstWitness η) := by
    simp [stateSq]
  have hn : Noise η (-axis .first η) := by
    simp [Noise, axis, abs_of_nonneg hη]
  refine ⟨hu.le, (hv.trans hu).le, axis_noise .first hη, hn, ?_, ?_, ?_⟩
  · simp [observe, firstWitness, axis]
  · simp [observe, firstWitness, axis]
  · have hs : 0 ≤ 1 - η ^ 2 := by
      nlinarith only [hη₁, mul_nonneg hη (sub_nonneg.mpr hη₁)]
    simp [targetSq, firstWitness, Real.sq_sqrt hs]
    ring

theorem opposite_loss_identity (f u : State) :
    targetSq (f - u) + targetSq (-f - u) = 2 * targetSq f + 2 * targetSq u := by
  rcases f with ⟨x₁, x₂, z, w⟩
  rcases u with ⟨u₁, u₂, v, t⟩
  simp [targetSq]
  ring

theorem every_decoder_bound {η b : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (D : Report → State) (hD : Bounds η D b) :
    1 + η ^ 2 / 2 ≤ b := by
  obtain ⟨hm₁, hm₂, hn₁, hn₂, hr₁, hr₂, hw⟩ := optimal_fiber_witness hη hη₁
  have h₁ := hD (firstWitness η) (axis .first η) hm₁ hn₁
  have h₂ := hD (-firstWitness η) (-axis .first η) hm₂ hn₂
  rw [loss, hr₁] at h₁
  rw [loss, ← sub_eq_add_neg, hr₂] at h₂
  have he := opposite_loss_identity (firstWitness η) (D 0)
  rw [hw] at he
  linarith only [h₁, h₂, he, targetSq_nonneg (D 0)]

theorem minimax_exact {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    IsLeast {b : ℝ | ∃ D, Bounds η D b} (1 + η ^ 2 / 2) :=
  ⟨⟨optimal, optimal_bound⟩, fun _ ⟨D, hD⟩ => every_decoder_bound hη hη₁ D hD⟩

theorem optimal_worst_case {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    IsGreatest {b : ℝ | ∃ f e, Model f ∧ Noise η e ∧ loss optimal f e = b}
      (1 + η ^ 2 / 2) := by
  obtain ⟨hm, _, hn, _, hr, _, hw⟩ := optimal_fiber_witness hη hη₁
  refine ⟨⟨firstWitness η, axis .first η, hm, hn, ?_⟩, ?_⟩
  · rw [loss, hr]
    have h : optimal 0 = 0 := by simp [optimal]
    rwa [h, sub_zero]
  · rintro b ⟨f, e, hf, he, rfl⟩
    exact optimal_bound f e hf he

/-- Bounds for a decoder whose output is already in target coordinates. -/
def TargetBounds (η : ℝ) (D : Report → State) (b : ℝ) : Prop :=
  ∀ f e, Model f → Noise η e → stateSq (target f - D (observe f + e)) ≤ b

theorem targetBounds_iff (η b : ℝ) (D : Report → State) :
    TargetBounds η (target ∘ D) b ↔ Bounds η D b := by
  simp only [TargetBounds, Bounds, Function.comp_apply, loss_eq_target_error]

/-- Minimization among all target-space decoders, attained by the explicit linear map. -/
theorem target_minimax_exact {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    TargetBounds η (target ∘ optimal) (1 + η ^ 2 / 2) ∧
      IsLeast {b : ℝ | ∃ D, TargetBounds η D b} (1 + η ^ 2 / 2) := by
  have ht := (targetBounds_iff η _ optimal).2 optimal_bound
  refine ⟨ht, ⟨⟨target ∘ optimal, ht⟩, ?_⟩⟩
  rintro b ⟨D, hD⟩
  obtain ⟨C, hC⟩ := every_target_decoder D
  have he : target ∘ C = D := funext hC
  rw [← he] at hD
  exact every_decoder_bound hη hη₁ C ((targetBounds_iff η b C).1 hD)

/-- The first direction is the unique choice, but its fixed decoder fails the
off-diagonal test. The exact minimax value remains the first lower bound. -/
theorem small_noise_failure_and_recovery {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    IsLeast {b : ℝ | ∃ c d, LowerFeasible .first c d ∧ objective η c d = b}
      (1 + η ^ 2 / 2) ∧
    IsLeast {b : ℝ | ∃ c d, LowerFeasible .second c d ∧ objective η c d = b}
      (1 + η ^ 2 / 4) ∧
    IsLeast {b : ℝ | ∃ c d, DirectionFeasible .first c d ∧ objective η c d = b}
      (1 + η ^ 2 / 2) ∧
    IsLeast {b : ℝ | ∃ c d, DirectionFeasible .second c d ∧ objective η c d = b}
      (1 + (5 / 4) * η ^ 2) ∧
    1 + η ^ 2 / 4 < 1 + η ^ 2 / 2 ∧
    1 + η ^ 2 / 2 < 1 + (5 / 4) * η ^ 2 ∧
    IsGreatest {b : ℝ | ∃ f e, Model f ∧ Noise η e ∧ loss (regularizer .first) f e = b}
      (1 + (5 / 4) * η ^ 2) ∧
    Bounds η optimal (1 + η ^ 2 / 2) ∧
    IsLeast {b : ℝ | ∃ D, Bounds η D b} (1 + η ^ 2 / 2) := by
  have lower_least (j : Axis) :
      IsLeast {b : ℝ | ∃ c d, LowerFeasible j c d ∧ objective η c d = b}
        (objective η 1 (weight j - 1)) := by
    obtain ⟨hf, hb⟩ := lower_unique j hη hη₁
    refine ⟨⟨1, weight j - 1, hf, rfl⟩, ?_⟩
    rintro b ⟨c, d, hd, rfl⟩
    exact (hb c d hd).1
  have hL₁ : objective η 1 (weight .first - 1) = 1 + η ^ 2 / 2 := by
    unfold objective weight
    ring
  have hL₂ : objective η 1 (weight .second - 1) = 1 + η ^ 2 / 4 := by
    unfold objective weight
    ring
  have hM₁ : objective η 1 (selectedNoiseWeight .first) = 1 + η ^ 2 / 2 := by
    unfold objective selectedNoiseWeight
    ring
  have hM₂ : objective η 1 (selectedNoiseWeight .second) = 1 + (5 / 4) * η ^ 2 := by
    unfold objective selectedNoiseWeight
    ring
  refine ⟨hL₁ ▸ lower_least .first, hL₂ ▸ lower_least .second,
    hM₁ ▸ (selected_program_exact .first hη.le hη₁.le).2,
    hM₂ ▸ (selected_program_exact .second hη.le hη₁.le).2,
    ?_, ?_, selected_worst_case hη.le hη₁.le, optimal_bound, minimax_exact hη.le hη₁.le⟩
  · exact hL₁ ▸ hL₂ ▸ (first_selected hη).2
  · exact hM₂ ▸ hM₁ ▸ (off_diagonal_gap hη).2

end

end SmallNoiseRecovery

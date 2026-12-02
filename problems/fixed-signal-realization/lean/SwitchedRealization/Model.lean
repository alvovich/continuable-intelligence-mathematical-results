import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open scoped Matrix.Norms.Operator
open Matrix MeasureTheory Set

namespace SwitchedRealization

/-- The four endpoints of a fixed three-mode switching signal. -/
structure Signal where
  t₀ : ℝ
  s₁ : ℝ
  s₂ : ℝ
  t_f : ℝ
  first : t₀ < s₁
  middle : s₁ < s₂
  last : s₂ < t_f

abbrev State (n : ℕ) := Fin n → ℝ

/-- Single-input single-output mode. -/
structure Mode (n : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  B : State n
  C : State n

/-- Three consecutive modes with linear resets at the two switches. -/
structure System (n₀ n₁ n₂ : ℕ) where
  mode₀ : Mode n₀
  mode₁ : Mode n₁
  mode₂ : Mode n₂
  J₁ : Matrix (Fin n₁) (Fin n₀) ℝ
  J₂ : Matrix (Fin n₂) (Fin n₁) ℝ

noncomputable section

def Signal.cosine (s : Signal) : ℝ := Real.cos (s.s₂ - s.s₁)

/-- Variation of constants, as in Hossain–Trenn equation (6). -/
def Mode.flow {n : ℕ} (m : Mode n) (a t : ℝ) (x : State n) (u : ℝ → ℝ) :
    State n :=
  NormedSpace.exp ((t - a) • m.A) *ᵥ x +
    ∫ r in a..t, u r • (NormedSpace.exp ((t - r) • m.A) *ᵥ m.B)

variable {n₀ n₁ n₂ : ℕ}

def System.x₀ (S : System n₀ n₁ n₂) (s : Signal) (u : ℝ → ℝ) (t : ℝ) : State n₀ :=
  S.mode₀.flow s.t₀ t 0 u

def System.x₁ (S : System n₀ n₁ n₂) (s : Signal) (u : ℝ → ℝ) (t : ℝ) : State n₁ :=
  S.mode₁.flow s.s₁ t (S.J₁ *ᵥ S.x₀ s u s.s₁) u

def System.x₂ (S : System n₀ n₁ n₂) (s : Signal) (u : ℝ → ℝ) (t : ℝ) : State n₂ :=
  S.mode₂.flow s.s₂ t (S.J₂ *ᵥ S.x₁ s u s.s₂) u

def System.y₀ (S : System n₀ n₁ n₂) (s : Signal) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  S.mode₀.C ⬝ᵥ S.x₀ s u t

def System.y₁ (S : System n₀ n₁ n₂) (s : Signal) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  S.mode₁.C ⬝ᵥ S.x₁ s u t

def System.y₂ (S : System n₀ n₁ n₂) (s : Signal) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  S.mode₂.C ⬝ᵥ S.x₂ s u t

/-- The right-hand output, as in equation (7), on the half-open observation interval. -/
def System.output (S : System n₀ n₁ n₂) (s : Signal) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < s.s₁ then S.y₀ s u t else if t < s.s₂ then S.y₁ s u t else S.y₂ s u t

def original : System 3 3 3 where
  mode₀ := ⟨0, ![1, 1, 0], ![1, 0, 0]⟩
  mode₁ := ⟨!![0, 0, 0; 0, 0, -1; 0, 1, 0], ![1, 0, 0], ![1, 0, 0]⟩
  mode₂ := ⟨0, ![1, 0, 0], ![1, 1, 0]⟩
  J₁ := 1
  J₂ := 1

def reduced (s : Signal) : System 1 2 1 where
  mode₀ := ⟨0, ![1], ![1]⟩
  mode₁ := ⟨0, ![1, 0], ![1, 0]⟩
  mode₂ := ⟨0, ![1], ![1]⟩
  J₁ := !![1; 1]
  J₂ := !![1, s.cosine]

def scalar : System 1 1 1 where
  mode₀ := ⟨0, ![1], ![1]⟩
  mode₁ := ⟨0, ![1], ![1]⟩
  mode₂ := ⟨0, ![1], ![1]⟩
  J₁ := 1
  J₂ := 1

private def rotation₀ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
private def rotation₁ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 1, 0; 0, 0, 1]

private def rotation (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotation₀ + Real.cos t • rotation₁ + Real.sin t • original.mode₁.A

private theorem rotation_zero : rotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotation, rotation₀, rotation₁, original]

private theorem rotation_deriv (t : ℝ) :
    HasDerivAt rotation (original.mode₁.A * rotation t) t := by
  have h := ((hasDerivAt_const t rotation₀).add
    ((Real.hasDerivAt_cos t).smul_const rotation₁)).add
    ((Real.hasDerivAt_sin t).smul_const original.mode₁.A)
  change HasDerivAt rotation _ t at h
  convert h using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, rotation₀, rotation₁, original, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem exp_rotation (t : ℝ) :
    NormedSpace.exp (t • original.mode₁.A) = rotation t := by
  let f := fun r : ℝ => NormedSpace.exp (r • (-original.mode₁.A)) * rotation r
  have hd (r : ℝ) :=
    (hasDerivAt_exp_smul_const (-original.mode₁.A) r).mul (rotation_deriv r)
  simp only [mul_neg, neg_mul, mul_assoc, neg_add_cancel] at hd
  have he : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) t 0
  have he' : NormedSpace.exp (-(t • original.mode₁.A)) * rotation t = 1 := by
    simpa [f, smul_neg, rotation_zero] using he
  calc
    NormedSpace.exp (t • original.mode₁.A) =
        NormedSpace.exp (t • original.mode₁.A) *
          (NormedSpace.exp (-(t • original.mode₁.A)) * rotation t) := by rw [he', mul_one]
    _ = rotation t := by
      have hc := NormedSpace.exp_add_of_commute (Commute.refl (t • original.mode₁.A)).neg_right
      rw [add_neg_cancel, NormedSpace.exp_zero] at hc
      calc
        _ = (NormedSpace.exp (t • original.mode₁.A) *
          NormedSpace.exp (-(t • original.mode₁.A))) * rotation t := (mul_assoc _ _ _).symm
        _ = 1 * rotation t := congrArg (· * rotation t) hc.symm
        _ = rotation t := one_mul _

private theorem rotation_vec (t a b c : ℝ) :
    rotation t *ᵥ ![a, b, c] = ![a, Real.cos t * b - Real.sin t * c,
      Real.sin t * b + Real.cos t * c] := by
  ext i
  fin_cases i <;>
    simp [rotation, rotation₀, rotation₁, original, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, sub_eq_add_neg]

/-- A single interval of the applied input. -/
def inputIntegral (u : ℝ → ℝ) (a t : ℝ) : ℝ := ∫ r in a..t, u r

theorem flow_zero {n : ℕ} (m : Mode n) (h : m.A = 0) (a t : ℝ) (x : State n)
    (u : ℝ → ℝ) : m.flow a t x u = x + inputIntegral u a t • m.B := by
  simp [Mode.flow, h, inputIntegral]

private theorem flow_rotation (a t : ℝ) (x : State 3) (u : ℝ → ℝ) :
    original.mode₁.flow a t x u = rotation (t - a) *ᵥ x +
      inputIntegral u a t • original.mode₁.B := by
  have hb (r : ℝ) : rotation r *ᵥ original.mode₁.B = original.mode₁.B := by
    change rotation r *ᵥ ![1, 0, 0] = ![1, 0, 0]
    rw [rotation_vec]
    simp
  simp [Mode.flow, exp_rotation, hb, inputIntegral]

/-- The three output pieces, including their continuations to switch endpoints. -/
def expected₀ (s : Signal) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  inputIntegral u s.t₀ t

def expected₁ (s : Signal) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  inputIntegral u s.t₀ s.s₁ + inputIntegral u s.s₁ t

def expected₂ (s : Signal) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  inputIntegral u s.t₀ s.s₁ + inputIntegral u s.s₁ s.s₂ + inputIntegral u s.s₂ t +
    s.cosine * inputIntegral u s.t₀ s.s₁

private theorem original_x₀ (s : Signal) (u : ℝ → ℝ) (t : ℝ) :
    original.x₀ s u t = ![inputIntegral u s.t₀ t, inputIntegral u s.t₀ t, 0] := by
  rw [System.x₀, flow_zero _ rfl]
  ext i
  fin_cases i <;> simp [original]

private theorem original_x₁ (s : Signal) (u : ℝ → ℝ) (t : ℝ) :
    original.x₁ s u t = ![expected₁ s u t,
      Real.cos (t - s.s₁) * inputIntegral u s.t₀ s.s₁,
      Real.sin (t - s.s₁) * inputIntegral u s.t₀ s.s₁] := by
  rw [System.x₁, flow_rotation, original_x₀]
  rw [show original.J₁ = 1 from rfl, one_mulVec, rotation_vec]
  ext i
  fin_cases i <;> simp [original, expected₁]

private theorem original_x₂ (s : Signal) (u : ℝ → ℝ) (t : ℝ) :
    original.x₂ s u t =
      ![expected₁ s u s.s₂ + inputIntegral u s.s₂ t,
        s.cosine * inputIntegral u s.t₀ s.s₁,
        Real.sin (s.s₂ - s.s₁) * inputIntegral u s.t₀ s.s₁] := by
  rw [System.x₂, flow_zero _ rfl, original_x₁]
  rw [show original.J₂ = 1 from rfl, one_mulVec]
  ext i
  fin_cases i <;> simp [original, Signal.cosine]

/-- Example 19 has exactly these three outputs for the variation-of-constants flow. -/
theorem original_pieces (s : Signal) (u : ℝ → ℝ) (t : ℝ) :
    original.y₀ s u t = expected₀ s u t ∧
    original.y₁ s u t = expected₁ s u t ∧
    original.y₂ s u t = expected₂ s u t := by
  simp only [System.y₀, System.y₁, System.y₂, original_x₀, original_x₁, original_x₂]
  simp [original, expected₀, expected₁, expected₂, dotProduct, Fin.sum_univ_succ]

private theorem reduced_x₀ (s : Signal) (u : ℝ → ℝ) (t : ℝ) :
    (reduced s).x₀ s u t = ![inputIntegral u s.t₀ t] := by
  rw [System.x₀, flow_zero _ rfl]
  ext i
  fin_cases i
  simp [reduced]

private theorem reduced_x₁ (s : Signal) (u : ℝ → ℝ) (t : ℝ) :
    (reduced s).x₁ s u t = ![expected₁ s u t, inputIntegral u s.t₀ s.s₁] := by
  rw [System.x₁, flow_zero _ rfl, reduced_x₀]
  ext i
  fin_cases i <;> simp [reduced, expected₁]

private theorem reduced_x₂ (s : Signal) (u : ℝ → ℝ) (t : ℝ) :
    (reduced s).x₂ s u t = ![expected₂ s u t] := by
  rw [System.x₂, flow_zero _ rfl, reduced_x₁]
  ext i
  fin_cases i
  simp [reduced, expected₁, expected₂]
  ring

/-- The middle memory coordinate and the dwell-dependent reset preserve every output piece. -/
theorem reduced_pieces (s : Signal) (u : ℝ → ℝ) (t : ℝ) :
    (reduced s).y₀ s u t = expected₀ s u t ∧
    (reduced s).y₁ s u t = expected₁ s u t ∧
    (reduced s).y₂ s u t = expected₂ s u t := by
  simp only [System.y₀, System.y₁, System.y₂, reduced_x₀, reduced_x₁, reduced_x₂]
  simp [reduced, expected₀, dotProduct, Fin.sum_univ_succ]

/-- When the cosine vanishes, the same three pieces use just one scalar in each mode. -/
theorem scalar_pieces (s : Signal) (h : s.cosine = 0) (u : ℝ → ℝ) (t : ℝ) :
    scalar.y₀ s u t = expected₀ s u t ∧
    scalar.y₁ s u t = expected₁ s u t ∧
    scalar.y₂ s u t = expected₂ s u t := by
  have hx₀ (r : ℝ) : scalar.x₀ s u r = ![inputIntegral u s.t₀ r] := by
    rw [System.x₀, flow_zero _ rfl]
    ext i
    fin_cases i
    simp [scalar]
  have hx₁ (r : ℝ) : scalar.x₁ s u r = ![expected₁ s u r] := by
    rw [System.x₁, flow_zero _ rfl, hx₀]
    rw [show scalar.J₁ = 1 from rfl, one_mulVec]
    ext i
    fin_cases i
    simp [scalar, expected₁]
  have hx₂ (r : ℝ) : scalar.x₂ s u r = ![expected₂ s u r] := by
    rw [System.x₂, flow_zero _ rfl, hx₁]
    rw [show scalar.J₂ = 1 from rfl, one_mulVec]
    ext i
    fin_cases i
    simp [scalar, expected₂, expected₁, h]
  simp only [System.y₀, System.y₁, System.y₂, hx₀, hx₁, hx₂]
  simp [scalar, expected₀, dotProduct]

/-- The exact jump and the agreement at the first switch for Example 19. -/
theorem original_switch_values (s : Signal) (u : ℝ → ℝ) :
    original.y₁ s u s.s₁ = original.y₀ s u s.s₁ ∧
    original.y₂ s u s.s₂ - original.y₁ s u s.s₂ =
      s.cosine * inputIntegral u s.t₀ s.s₁ := by
  obtain ⟨o₀, o₁, _⟩ := original_pieces s u s.s₁
  obtain ⟨_, p₁, p₂⟩ := original_pieces s u s.s₂
  rw [o₀, o₁, p₁, p₂]
  simp [expected₀, expected₁, expected₂, inputIntegral]

/-- The formula for each original output piece is continuous on its closed dwell. -/
theorem original_piece_continuity (s : Signal) (u : ℝ → ℝ)
    (hu : IntegrableOn u (Icc s.t₀ s.t_f)) :
    ContinuousOn (original.y₀ s u) (Icc s.t₀ s.s₁) ∧
    ContinuousOn (original.y₁ s u) (Icc s.s₁ s.s₂) ∧
    ContinuousOn (original.y₂ s u) (Icc s.s₂ s.t_f) := by
  have hi (a b : ℝ) (hab : a ≤ b) (hs : Icc a b ⊆ Icc s.t₀ s.t_f) :
      ContinuousOn (inputIntegral u a) (Icc a b) := by
    change ContinuousOn (fun x => ∫ t in a..x, u t) (Icc a b)
    simpa only [uIcc_of_le hab] using
      (intervalIntegral.continuousOn_primitive_interval
        (show IntegrableOn u (uIcc a b) from uIcc_of_le hab ▸ hu.mono_set hs))
  have h₀ := hi s.t₀ s.s₁ s.first.le (Icc_subset_Icc le_rfl (s.middle.trans s.last).le)
  have h₁ := hi s.s₁ s.s₂ s.middle.le (Icc_subset_Icc s.first.le s.last.le)
  have h₂ := hi s.s₂ s.t_f s.last.le (Icc_subset_Icc (s.first.trans s.middle).le le_rfl)
  refine ⟨?_, ?_, ?_⟩
  · exact h₀.congr (fun t _ => (original_pieces s u t).1)
  · exact (continuousOn_const.add h₁).congr (fun t _ => (original_pieces s u t).2.1)
  · exact ((continuousOn_const.add h₂).add continuousOn_const).congr
      (fun t _ => (original_pieces s u t).2.2)

/-- The paper's equality of zero-state input-output maps for this fixed signal. -/
def Realizes (S : System n₀ n₁ n₂) (s : Signal) : Prop :=
  ∀ u : ℝ → ℝ, IntegrableOn u (Icc s.t₀ s.t_f) →
    ∀ t ∈ Ico s.t₀ s.t_f, S.output s u t = original.output s u t

private theorem output_of_pieces (S : System n₀ n₁ n₂) (s : Signal)
    (h : ∀ u t, S.y₀ s u t = expected₀ s u t ∧ S.y₁ s u t = expected₁ s u t ∧
      S.y₂ s u t = expected₂ s u t) : Realizes S s := by
  intro u _ t _
  obtain ⟨h₀, h₁, h₂⟩ := h u t
  obtain ⟨o₀, o₁, o₂⟩ := original_pieces s u t
  simp [System.output, h₀, h₁, h₂, o₀, o₁, o₂]

theorem reduced_realizes (s : Signal) : Realizes (reduced s) s :=
  output_of_pieces (reduced s) s (reduced_pieces s)

theorem scalar_realizes (s : Signal) (h : s.cosine = 0) : Realizes scalar s :=
  output_of_pieces scalar s (scalar_pieces s h)

end

end SwitchedRealization

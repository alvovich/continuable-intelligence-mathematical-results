import LowRankFiltering.Dynamics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The literal two-exponential fundamental transition of the rotating plant -/

namespace LowRankFiltering

open Matrix

def rotatingDrift : Mat3 := frozenDrift - rotationGenerator

noncomputable def growingProjection : Mat3 := !![1,0,0; 0,4/5,2/5; 0,2/5,1/5]

noncomputable def contractingProjection : Mat3 := !![0,0,0; 0,1/5,-(2/5); 0,-(2/5),4/5]

theorem spectral_projector_operators :
    growingProjection + contractingProjection = (1 : Mat3) ∧
    growingProjection * growingProjection = growingProjection ∧
    contractingProjection * contractingProjection = contractingProjection ∧
    growingProjection * contractingProjection = 0 ∧
    contractingProjection * growingProjection = 0 ∧
    rotatingDrift = growingProjection - (9 : ℝ) • contractingProjection := by
  let P := growingProjection
  let Q := contractingProjection
  have hs : rotatingDrift = P - (9 : ℝ) • Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rotatingDrift, frozenDrift, rotationGenerator, P, Q, growingProjection,
        contractingProjection, cons_val_two]
  refine ⟨?_,?_,?_,?_,?_,hs⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [growingProjection, contractingProjection, Matrix.mul_apply, Fin.sum_univ_three,
        cons_val_two]

noncomputable def rotatingTransition (t : ℝ) : Mat3 :=
  Real.exp t • growingProjection + Real.exp (-9 * t) • contractingProjection

noncomputable def witnessTransition (t s : ℝ) : Mat3 :=
  rotation t * rotatingTransition (t - s) * (rotation s)ᵀ

theorem rotatingTransition_zero : rotatingTransition 0 = 1 := by
  simp [rotatingTransition, spectral_projector_operators.1]

theorem rotatingTransition_add (t s : ℝ) :
    rotatingTransition (t + s) = rotatingTransition t * rotatingTransition s := by
  obtain ⟨_,hp,hq,hpq,hqp,_⟩ := spectral_projector_operators
  have h : -9 * (t + s) = -9 * t + -9 * s := by ring
  simp only [rotatingTransition, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc,
    Matrix.mul_smul, hp, hq, hpq, hqp, smul_zero, add_zero, zero_add, smul_smul,
    h, Real.exp_add]
  rw [mul_comm (Real.exp s) (Real.exp t), mul_comm (Real.exp (-9*s)) (Real.exp (-9*t))]

theorem witnessTransition_self (t : ℝ) : witnessTransition t t = 1 := by
  simp [witnessTransition, rotatingTransition_zero, rotation_mul_transpose]

theorem witnessTransition_comp (t s z : ℝ) :
    witnessTransition t s * witnessTransition s z = witnessTransition t z := by
  unfold witnessTransition
  calc
    _ = rotation t * (rotatingTransition (t-s) * ((rotation s)ᵀ * rotation s) *
          rotatingTransition (s-z)) * (rotation z)ᵀ := by noncomm_ring
    _ = _ := by
      rw [rotation_transpose_mul, Matrix.mul_one, ← rotatingTransition_add,
        show t - s + (s - z) = t - z by ring]

theorem witnessTransition_periodic (t s : ℝ) :
    witnessTransition (t + Real.pi / 2) (s + Real.pi / 2) = witnessTransition t s := by
  rw [witnessTransition, rotation_periodic, rotation_periodic,
    show t + Real.pi / 2 - (s + Real.pi / 2) = t - s by ring]
  rfl

theorem rotation_entry_analytic (i j : Fin 3) (t : ℝ) :
    AnalyticAt ℝ (fun s => rotation s i j) t := by
  have hc := (Real.analyticAt_cos (x := 4 * t)).comp
    ((analyticAt_const (v := (4 : ℝ))).mul (analyticAt_id (z := t)))
  have hs := (Real.analyticAt_sin (x := 4 * t)).comp
    ((analyticAt_const (v := (4 : ℝ))).mul (analyticAt_id (z := t)))
  fin_cases i <;> fin_cases j
  all_goals
    first
    | simpa [rotation] using (analyticAt_const (v := (0 : ℝ)) (x := t))
    | simpa [rotation] using (analyticAt_const (v := (1 : ℝ)) (x := t))
    | simpa [rotation, Function.comp_def] using hc
    | simpa [rotation, Function.comp_def] using hs
    | exact hs.neg

theorem rotatingTransition_entry_analytic (i j : Fin 3) (t : ℝ) :
    AnalyticAt ℝ (fun s => rotatingTransition s i j) t := by
  change AnalyticAt ℝ (fun s =>
    Real.exp s * growingProjection i j + Real.exp (-9 * s) * contractingProjection i j) t
  have he : AnalyticAt ℝ Real.exp t := analyticAt_rexp
  have hF : AnalyticAt ℝ (fun s => -9 * s) t :=
    (analyticAt_const (v := (-9 : ℝ))).mul (analyticAt_id (z := t))
  have he' : AnalyticAt ℝ (fun s => Real.exp (-9 * s)) t := analyticAt_rexp.comp hF
  exact (he.mul analyticAt_const).add (he'.mul analyticAt_const)

private theorem entryAnalytic_mul {m n p : Type*} [Fintype n] {F : ℝ → Matrix m n ℝ}
    {G : ℝ → Matrix n p ℝ} {t : ℝ}
    (hF : ∀ i j, AnalyticAt ℝ (fun s => F s i j) t)
    (hG : ∀ i j, AnalyticAt ℝ (fun s => G s i j) t) :
    ∀ i j, AnalyticAt ℝ (fun s => (F s * G s) i j) t := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hF i k).mul (hG k j)

theorem witnessTransition_entry_analytic_left (s t : ℝ) (i j : Fin 3) :
    AnalyticAt ℝ (fun x => witnessTransition x s i j) t := by
  unfold witnessTransition
  refine entryAnalytic_mul (F := fun x => rotation x * rotatingTransition (x-s))
    (G := fun _ => (rotation s)ᵀ) (t := t) ?_ (fun _ _ => analyticAt_const) i j
  refine entryAnalytic_mul (F := rotation) (G := fun x => rotatingTransition (x-s)) (t := t)
    (fun a b => rotation_entry_analytic a b t) ?_
  intro a b
  have hh : AnalyticAt ℝ (fun x : ℝ => x - s) t := by fun_prop
  exact (rotatingTransition_entry_analytic a b (t-s)).comp (f := fun x => x-s) (x := t) hh

theorem witnessTransition_entry_analytic_right (t s : ℝ) (i j : Fin 3) :
    AnalyticAt ℝ (fun x => witnessTransition t x i j) s := by
  apply entryAnalytic_mul
  · apply entryAnalytic_mul (F := fun _ => rotation t) (G := fun x => rotatingTransition (t-x))
    · intro _ _
      exact analyticAt_const
    intro i j
    have hh : AnalyticAt ℝ (fun x : ℝ => t - x) s := by fun_prop
    exact (rotatingTransition_entry_analytic i j (t-s)).comp hh
  · intro i j
    exact rotation_entry_analytic j i s

end LowRankFiltering

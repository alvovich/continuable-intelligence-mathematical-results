import Isoholonomic.Frames.ExactMinimum.CompletionPath
import Isoholonomic.Frames.ExactMinimum.NormalRegularity
import Isoholonomic.Frames.ExactMinimum.VolterraControlPath
import Isoholonomic.Frames.ExactMinimum.ControlModel

/-!
# Existence of the ambient completion of a horizontal loop

The adjoint trajectory is a body equation with control equal to the
negative ambient generator on the unit interval.
-/

noncomputable section

namespace Isoholonomic.AmbientCompletion

open Matrix Set MeasureTheory Filter
open CompletionPath
open Isoholonomic.Frames.IsoholonomicBridge
open scoped Matrix.Norms.L2Operator Interval

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A continuous skew-adjoint coefficient on the unit interval has a unitary
solution of the left equation with any prescribed unitary initial value. -/
theorem exists_unitary_left_equation (K : ℝ → Matrix ι ι ℂ) (Q₀ : Matrix ι ι ℂ)
    (hK : ContinuousOn K (Icc (0 : ℝ) 1))
    (hskew : ∀ t ∈ Icc (0 : ℝ) 1, (K t)ᴴ = -K t)
    (hQ₀ : Q₀ ∈ unitary (Matrix ι ι ℂ)) :
    ∃ Q : ℝ → Matrix ι ι ℂ, Q 0 = Q₀ ∧ LeftEquation K Q ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ unitary (Matrix ι ι ℂ) := by
  let I := Icc (0 : ℝ) 1
  let f : ℝ → Matrix ι ι ℂ := I.indicator (fun t => -K t)
  have hf : MemLp f 1 volume :=
    memLp_one_iff_integrable.mpr
      ((hK.neg.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc)
  let u := hf.toLp f
  have hu : ∀ᵐ t : ℝ, t ∈ I → u t = -K t := by
    filter_upwards [MemLp.coeFn_toLp hf] with t ht htI
    exact ht.trans (indicator_of_mem htI _)
  have hsu : ∀ᵐ t : ℝ, t ∈ uIcc (0 : ℝ) 1 → star (u t) = -u t := by
    filter_upwards [hu] with t ht htI
    have ht' : t ∈ I := by simpa only [I, uIcc_of_le zero_le_one] using htI
    rw [ht ht', star_neg, show star (K t) = -K t from hskew t ht']
  let R := VolterraControlPath.extendedSolution u Q₀ᴴ
  have hinit : R 0 = Q₀ᴴ := VolterraControlPath.extendedSolution_initial u _
  have hQ₀' : Q₀ᴴ ∈ unitary (Matrix ι ι ℂ) := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mem hQ₀
  have hR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : R t ∈ unitary (Matrix ι ι ℂ) :=
    VolterraControlPath.matrix_solution_unitary u Q₀ᴴ hsu hQ₀' t
      (by simpa only [uIcc_of_le zero_le_one] using ht)
  obtain ⟨hAC, hD⟩ := VolterraControlPath.solution_ac_ae u Q₀ᴴ
  refine ⟨fun t => (R t)ᴴ, ?_, ?_, ?_⟩
  · change (R 0)ᴴ = Q₀
    rw [hinit, conjTranspose_conjTranspose]
  · intro t ht i j
    have h := hasDerivWithinAt_conjTranspose
      (NormalRegularity.matrix_entry_hasDerivWithinAt_of_ae_control hAC hD hu hK.neg t ht) i j
    have hEq : (R t * -K t)ᴴ = K t * (R t)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_neg, hskew t ht, neg_neg]
    rwa [hEq] at h
  · intro t ht
    simpa only [star_eq_conjTranspose] using Unitary.star_mem (hR t ht)

/-- Two unitary solutions of the same skew body equation agree on the unit
interval if they agree at the initial time. -/
theorem eq_of_unitary_right_equation (G Q R : ℝ → Matrix ι ι ℂ)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, (G t)ᴴ = -G t)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun s => Q s i j) ((Q t * G t) i j) (Icc 0 1) t)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun s => R s i j) ((R t * G t) i j) (Icc 0 1) t)
    (hRuni : ∀ t ∈ Icc (0 : ℝ) 1, R t ∈ unitary (Matrix ι ι ℂ))
    (h₀ : Q 0 = R 0) (t : ℝ) (ht : t ∈ Icc 0 1) : Q t = R t := by
  have hleft (U : ℝ → Matrix ι ι ℂ)
      (hU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j,
        HasDerivWithinAt (fun v => U v i j) ((U s * G s) i j) (Icc 0 1) s) :
      LeftEquation (fun s => (G s)ᴴ) (fun s => (U s)ᴴ) := by
    intro s hs i j
    simpa only [conjTranspose_mul] using hasDerivWithinAt_conjTranspose (hU s hs) i j
  have hskew (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ((G s)ᴴ)ᴴ = -(G s)ᴴ := by
    rw [conjTranspose_conjTranspose, hG s hs, neg_neg]
  have h := mixed_gram_constant (fun s => (G s)ᴴ) (fun s => (Q s)ᴴ) (fun s => (R s)ᴴ)
    hskew (hleft Q hQ) (hleft R hR) t ht
  simp only [conjTranspose_conjTranspose] at h
  have hR₀r : R 0 * (R 0)ᴴ = 1 :=
    (Unitary.mem_iff.mp (hRuni 0 (left_mem_Icc.mpr zero_le_one))).2
  have hRtl : (R t)ᴴ * R t = 1 := (Unitary.mem_iff.mp (hRuni t ht)).1
  rw [h₀, hR₀r] at h
  calc
    Q t = (Q t * (R t)ᴴ) * R t := by rw [Matrix.mul_assoc, hRtl, Matrix.mul_one]
    _ = R t := by rw [h, Matrix.one_mul]

section HorizontalLoop

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {P V : ℝ → Matrix ι ι ℂ} {F D : ℝ → Matrix ι κ ℂ}

omit [DecidableEq ι] in
/-- The horizontal-loop hypotheses imply continuity of the Kato generator because it equals
the commutator of the projector velocity and the projector. -/
theorem continuousOn_horizontal_generator (hL : HorizontalLoop P V F D) :
    ContinuousOn (ambientGenerator F D) (Icc (0 : ℝ) 1) := by
  have hP : ContinuousOn P (Icc (0 : ℝ) 1) := by
    exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j t ht =>
      (hL.hasDeriv_Q t ht i j).continuousWithinAt
  have hV : ContinuousOn V (Icc (0 : ℝ) 1) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr (hL.continuous_Q' i)
  apply ((hV.mul hP).sub (hP.mul hV)).congr
  intro t ht
  change ambientGenerator F D t = V t * P t - P t * V t
  rw [hL.lift t ht, hL.deriv_Q_eq ht]
  exact (Completion.horizontal_generator (F t) (D t) (hL.frame t ht)
    (hL.horizontal t ht)).1.symm

/-- Each horizontal loop has an ambient unitary completion. The ambient
equation is horizontal in body coordinates and its endpoint has the prescribed
holonomy as first diagonal block. -/
theorem exists_horizontal_completion (hL : HorizontalLoop P V F D)
    (hcard : Fintype.card κ ≤ Fintype.card ι) :
    ∃ U : ℝ → Matrix ι (κ ⊕ Fin (Fintype.card ι - Fintype.card κ)) ℂ,
      LeftEquation (ambientGenerator F D) U ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (U t).toCols₁ = F t ∧ U t * (U t)ᴴ = 1 ∧ (U t)ᴴ * U t = 1 ∧
        ((U t)ᴴ * ambientGenerator F D t * U t).toBlocks₁₁ = 0 ∧
        ((U t)ᴴ * ambientGenerator F D t * U t).toBlocks₂₂ = 0) ∧
      ((U 0)ᴴ * U 1).toBlocks₁₁ = holonomy F ∧
      ((U 0)ᴴ * U 1).toBlocks₁₂ = 0 ∧ ((U 0)ᴴ * U 1).toBlocks₂₁ = 0 := by
  let K := ambientGenerator F D
  let ρ := κ ⊕ Fin (Fintype.card ι - Fintype.card κ)
  have ht₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have ht₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨C, hCright, hCleft⟩ := Completion.exists_unitary_completion (F 0)
    (hL.frame 0 ht₀) hcard
  let U₀ : Matrix ι ρ ℂ := fromCols (F 0) C
  obtain ⟨Q, hQ₀, hQ, hQuni⟩ := exists_unitary_left_equation K 1
    (continuousOn_horizontal_generator hL) (horizontal_generator_path hL).1 (by simp)
  let U := fun t => Q t * U₀
  have hU₀ : U 0 = U₀ := by simp [U, hQ₀]
  have hcols₀ : (U 0).toCols₁ = F 0 := by
    rw [hU₀]
    rfl
  have hU : LeftEquation K U := by
    intro t ht i j
    have h := hasDerivWithinAt_mul (A := Q) (B := fun _ => U₀) (B' := 0)
      (hQ t ht) (fun i j => (hasDerivAt_const t (U₀ i j)).hasDerivWithinAt) i j
    simpa only [Matrix.mul_zero, add_zero, Matrix.mul_assoc] using h
  have hright (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : U t * (U t)ᴴ = 1 := by
    have hQright : Q t * (Q t)ᴴ = 1 := (Unitary.mem_iff.mp (hQuni t ht)).2
    change U₀ * U₀ᴴ = 1 at hCright
    rw [show U t = Q t * U₀ from rfl, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U₀, hCright, Matrix.one_mul, hQright]
  have hleft (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (U t)ᴴ * U t = 1 := by
    have hQleft : (Q t)ᴴ * Q t = 1 := (Unitary.mem_iff.mp (hQuni t ht)).1
    change U₀ᴴ * U₀ = 1 at hCleft
    rw [show U t = Q t * U₀ from rfl, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Q t)ᴴ, hQleft, Matrix.one_mul, hCleft]
  have hblocks t ht := horizontal_completion_body_blocks hL U hU hright hleft hcols₀ t ht
  refine ⟨U, hU, ?_, ?_⟩
  · intro t ht
    exact ⟨(hblocks t ht).1, hright t ht, hleft t ht, (hblocks t ht).2⟩
  · exact horizontal_completion_endpoint_blocks hL (U 0) (U 1) hcols₀
      (hblocks 1 ht₁).1 (hleft 0 ht₀) (hleft 1 ht₁)

omit [DecidableEq ι] in
/-- A horizontal loop gives a normalized unitary body trajectory with
continuous Euclidean control, its exact speed density, and the original gate. -/
theorem exists_horizontal_body_trajectory (hL : HorizontalLoop P V F D)
    (hcard : Fintype.card κ ≤ Fintype.card ι) :
    let ν := Fin (Fintype.card ι - Fintype.card κ)
    ∃ (Q : ℝ → Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ) (x : ℝ → ControlModel.Coupling κ ν),
      Q 0 = 1 ∧ ContinuousOn x (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ unitary (Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, HasDerivWithinAt (fun s => Q s i j)
        ((Q t * ControlModel.body (x t)) i j) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖x t‖ ^ 2 = (1 / 2 : ℝ) * (V t * V t).trace.re) ∧
      (Q 1).toBlocks₁₁ = holonomy F ∧ (Q 1).toBlocks₁₂ = 0 ∧
      (Q 1).toBlocks₂₁ = 0 := by
  classical
  dsimp only
  let ν := Fin (Fintype.card ι - Fintype.card κ)
  let K := ambientGenerator F D
  obtain ⟨U, hU, hdata, hend⟩ := exists_horizontal_completion hL hcard
  have hK := (horizontal_generator_path hL).1
  have ht₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  let Q := fun t => (U 0)ᴴ * U t
  let A := fun t => (U t)ᴴ * K t * U t
  let x := fun t => ControlModel.couplingCoordinates (A t).toBlocks₁₂
  have hbody (t : ℝ) (ht : t ∈ Icc 0 1) : ControlModel.body (x t) = A t := by
    have hKt : (K t)ᴴ = -K t := hK t ht
    have hs : (A t)ᴴ = -A t := by
      simp only [A, conjTranspose_mul, conjTranspose_conjTranspose, hKt,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    exact ControlModel.body_of_horizontal (A t) hs (hdata t ht).2.2.2.1
      (hdata t ht).2.2.2.2
  have hUc : ContinuousOn U (Icc (0 : ℝ) 1) := by
    exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j t ht =>
      (hU t ht i j).continuousWithinAt
  have hAc : ContinuousOn A (Icc (0 : ℝ) 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hUc.domRestrict.matrix_conjTranspose.matrix_mul
      (continuousOn_horizontal_generator hL).domRestrict).matrix_mul hUc.domRestrict
  have hBc : ContinuousOn (fun t => (A t).toBlocks₁₂) (Icc (0 : ℝ) 1) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      continuousOn_pi.mp (continuousOn_pi.mp hAc (Sum.inl i)) (Sum.inr j)
  have hxc : ContinuousOn x (Icc (0 : ℝ) 1) :=
    (ControlModel.coordinatesCLM (κ := κ) (ν := ν)).continuous.comp_continuousOn hBc
  refine ⟨Q, x, (hdata 0 ht₀).2.2.1, hxc, ?_, ?_, ?_, hend⟩
  · intro t ht
    obtain ⟨_, hUr, hUl, _, _⟩ := hdata t ht
    obtain ⟨_, hU₀r, hU₀l, _, _⟩ := hdata 0 ht₀
    apply Unitary.mem_iff.mpr
    change (Q t)ᴴ * Q t = 1 ∧ Q t * (Q t)ᴴ = 1
    constructor <;> simp only [Q, conjTranspose_mul, conjTranspose_conjTranspose]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U 0), hU₀r, Matrix.one_mul, hUl]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U t), hUr, Matrix.one_mul, hU₀l]
  · intro t ht i j
    have h := hasDerivWithinAt_mul (A := fun _ => (U 0)ᴴ) (A' := 0) (B := U)
      (fun i j => (hasDerivAt_const t ((U 0)ᴴ i j)).hasDerivWithinAt)
      (right_equation_of_left K U hU (fun s hs => (hdata s hs).2.1) t ht) i j
    rw [hbody t ht]
    simpa only [A, Q, Matrix.zero_mul, zero_add, Matrix.mul_assoc] using h
  · intro t ht
    let B := ControlModel.couplingMatrix (x t)
    have hAcol : (A t).toCols₁ = (U t)ᴴ * D t := by
      change ((U t)ᴴ * K t * U t).toCols₁ = _
      rw [Matrix.mul_assoc]
      change (U t)ᴴ * (K t * (U t).toCols₁) = _
      rw [(hdata t ht).1]
      obtain ⟨hKeq, _, _, hKF⟩ :=
        Completion.horizontal_generator (F t) (D t) (hL.frame t ht) (hL.horizontal t ht)
      rw [hKeq] at hKF
      rw [show K t * F t = D t from hKF]
    have hgram : ((A t).toCols₁)ᴴ * (A t).toCols₁ = (D t)ᴴ * D t := by
      rw [hAcol, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (U t), (hdata t ht).2.1, Matrix.one_mul]
    have hcol : (A t).toCols₁ = fromRows (0 : Matrix κ κ ℂ) (-Bᴴ) := by
      rw [← hbody t ht]
      ext (i | i) j <;> rfl
    rw [hL.speed_eq ht, ← hgram, hcol, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows, conjTranspose_zero, Matrix.zero_mul, zero_add,
      conjTranspose_neg, conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, Matrix.trace_mul_comm, ControlModel.coordinates_pairing,
      show B = ControlModel.couplingMatrix (x t) from rfl, ControlModel.couplingCoordinates_matrix,
      real_inner_self_eq_norm_sq]

end HorizontalLoop

#print axioms exists_unitary_left_equation
#print axioms eq_of_unitary_right_equation
#print axioms continuousOn_horizontal_generator
#print axioms exists_horizontal_completion
#print axioms exists_horizontal_body_trajectory

end Isoholonomic.AmbientCompletion

import PositiveObservableReduction.Dynamics
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

open Matrix
open scoped BigOperators

namespace PositiveObservableReduction

/-- The four-state output matrix. -/
def exampleC : Matrix (Fin 3) (Fin 4) ℝ := !![1, 0, 1, 2; 0, 1, 2, 1; 1, 1, 1, 1]

/-- The inclusion of the first three coordinates. -/
def complementJ : Matrix (Fin 4) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0]

/-- Coordinate projection onto the first three coordinates. -/
def complementE : Matrix (Fin 3) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0]

/-- A generator of the unobservable kernel. -/
def kernelVector : Fin 4 → ℝ := ![-1, 1, -1, 1]

/-- Basis change used in the positive definite weight. -/
def metricL : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 1; 0, 1, 0, -1; 0, 0, 1, 1; 0, 0, 0, 1]

/-- Inverse of the basis change used in the weight. -/
def metricS : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, -1; 0, 1, 0, 1; 0, 0, 1, -1; 0, 0, 0, 1]

/-- The positive definite weight. -/
def exampleQ : Matrix (Fin 4) (Fin 4) ℝ := metricLᵀ * metricL

/-- Four exposing linear forms for the output columns. -/
def exposure : Matrix (Fin 4) (Fin 3) ℝ := !![1, 2, -1; 2, 1, -1; -1, -2, 5; -2, -1, 5]

theorem exampleC_nonnegative : Nonnegative exampleC := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [exampleC]

theorem exposure_values :
    exposure * exampleC = !![0, 1, 4, 3; 1, 0, 3, 4; 4, 3, 0, 1; 3, 4, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exposure, exampleC, Matrix.mul_apply, Fin.sum_univ_succ]

theorem example_projector_identity {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : Nonnegative P) (hCP : exampleC * P = exampleC) : P = 1 := by
  let D := exposure * exampleC
  have hD : D * P = D := by
    dsimp [D]
    rw [Matrix.mul_assoc, hCP]
  have hdiag (i : Fin 4) : D i i = 0 := by
    dsimp [D]
    rw [exposure_values]
    fin_cases i <;> rfl
  have hpos (i j : Fin 4) (hij : i ≠ j) : 0 < D i j := by
    dsimp [D]
    rw [exposure_values]
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num
  have hoff (j i : Fin 4) (hji : j ≠ i) : P j i = 0 := by
    have hs : (∑ l, D i l * P l i) = 0 := by
      change (D * P) i i = 0
      rw [hD, hdiag]
    have hn (l : Fin 4) : 0 ≤ D i l := by
      by_cases hl : i = l
      · subst l
        rw [hdiag]
      · exact (hpos i l hl).le
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => mul_nonneg (hn l) (hP l i))).mp hs j (Finset.mem_univ _)
    exact (mul_eq_zero.mp hz).resolve_left (hpos i j (Ne.symm hji)).ne'
  have hrow (j : Fin 4) : exampleC 2 j = 1 := by fin_cases j <;> rfl
  have hself (i : Fin 4) : P i i = 1 := by
    have hsum : (∑ j, P j i) = 1 := by
      have h := congrFun (congrFun hCP (2 : Fin 3)) i
      simpa only [Matrix.mul_apply, hrow, one_mul] using h
    rwa [Finset.sum_eq_single i (fun j _ hji => hoff j i hji)
      (fun h => (h (Finset.mem_univ i)).elim)] at hsum
  ext j i
  by_cases hji : j = i
  · subst j
    rw [hself, Matrix.one_apply_eq]
  · rw [hoff j i hji, Matrix.one_apply_ne hji]

theorem no_four_to_three_factors (E : Matrix (Fin 3) (Fin 4) ℝ)
    (J : Matrix (Fin 4) (Fin 3) ℝ) (hE : Nonnegative E) (hJ : Nonnegative J) :
    exampleC * J * E ≠ exampleC := by
  intro h
  have hP := example_projector_identity (nonnegative_mul hJ hE)
    (by rwa [← Matrix.mul_assoc])
  have hr := (Matrix.rank_mul_le_left J E).trans J.rank_le_width
  rw [hP, Matrix.rank_one, Fintype.card_fin] at hr
  omega

theorem complement_left_inverse : complementE * complementJ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complementE, complementJ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem complement_positive :
    Nonnegative complementE ∧ Nonnegative complementJ ∧
    Nonnegative (complementJ * complementE) := by
  have hE : Nonnegative complementE := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [complementE]
  have hJ : Nonnegative complementJ := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [complementJ]
  exact ⟨hE, hJ, nonnegative_mul hJ hE⟩

theorem complement_range (x : Fin 4 → ℝ) :
    x ∈ LinearMap.range complementJ.mulVecLin ↔ x 3 = 0 := by
  have hJ (y : Fin 3 → ℝ) : complementJ *ᵥ y = ![y 0, y 1, y 2, 0] := by
    ext i
    fin_cases i <;> norm_num [complementJ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  constructor
  · rintro ⟨y, rfl⟩
    change (complementJ *ᵥ y) 3 = 0
    rw [hJ]
    rfl
  · intro h
    refine ⟨![x 0, x 1, x 2], ?_⟩
    change complementJ *ᵥ _ = x
    rw [hJ]
    ext i
    fin_cases i <;> first | rfl | exact h.symm

theorem coordinate_projector :
    (complementJ * complementE) * (complementJ * complementE) = complementJ * complementE ∧
      LinearMap.range (complementJ * complementE).mulVecLin =
        LinearMap.range complementJ.mulVecLin := by
  constructor
  · rw [Matrix.mul_assoc complementJ complementE (complementJ * complementE),
      ← Matrix.mul_assoc complementE complementJ complementE,
      complement_left_inverse, Matrix.one_mul]
  · apply le_antisymm
    · rintro x ⟨y, rfl⟩
      exact ⟨complementE *ᵥ y, by simp [mulVec_mulVec]⟩
    · rintro x ⟨y, rfl⟩
      refine ⟨complementJ *ᵥ y, ?_⟩
      change (complementJ * complementE) *ᵥ (complementJ *ᵥ y) = complementJ *ᵥ y
      rw [← mulVec_mulVec, mulVec_mulVec y complementE complementJ, complement_left_inverse,
        one_mulVec]

theorem example_kernel (x : Fin 4 → ℝ) :
    exampleC *ᵥ x = 0 ↔ x = x 3 • kernelVector := by
  have hCx : exampleC *ᵥ x =
      ![x 0 + x 2 + 2 * x 3, x 1 + 2 * x 2 + x 3, x 0 + x 1 + x 2 + x 3] := by
    ext i
    fin_cases i <;>
      (norm_num [exampleC, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_assoc]; rfl)
  rw [hCx]
  constructor
  · intro h
    have h0 := congrFun h (0 : Fin 3)
    have h1 := congrFun h (1 : Fin 3)
    have h2 := congrFun h (2 : Fin 3)
    change x 0 + x 2 + 2 * x 3 = 0 at h0
    change x 1 + 2 * x 2 + x 3 = 0 at h1
    change x 0 + x 1 + x 2 + x 3 = 0 at h2
    ext i
    fin_cases i
    · change x 0 = x 3 * (-1)
      linarith
    · change x 1 = x 3 * 1
      linarith
    · change x 2 = x 3 * (-1)
      linarith
    · change x 3 = x 3 * 1
      exact (mul_one _).symm
  · intro h
    have h0 := congrFun h (0 : Fin 4)
    have h1 := congrFun h (1 : Fin 4)
    have h2 := congrFun h (2 : Fin 4)
    change x 0 = x 3 * (-1) at h0
    change x 1 = x 3 * 1 at h1
    change x 2 = x 3 * (-1) at h2
    ext i
    fin_cases i
    · change x 0 + x 2 + 2 * x 3 = 0
      linarith
    · change x 1 + 2 * x 2 + x 3 = 0
      linarith
    · change x 0 + x 1 + x 2 + x 3 = 0
      linarith

theorem exampleC_rank : exampleC.rank = 3 := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := !![1/2, -1/2, 1/2; -1, 0, 1; 1/2, 1/2, -1/2]
  have h : exampleC * (complementJ * D) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [exampleC, complementJ, D, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have hl := Matrix.rank_mul_le_left exampleC (complementJ * D)
  rw [h, Matrix.rank_one, Fintype.card_fin] at hl
  exact le_antisymm (by simpa using exampleC.rank_le_card_height) hl

theorem metric_pos_def : exampleQ.PosDef := by
  have h : metricS * metricL = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [metricS, metricL, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have hinj : Function.Injective metricL.mulVec := by
    intro x y heq
    have hxy := congrArg (metricS *ᵥ ·) heq
    simpa only [mulVec_mulVec, h, one_mulVec] using hxy
  simpa [exampleQ, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.one (R := ℝ) (n := Fin 4)).conjTranspose_mul_mul_same hinj

theorem weighted_complement (x : Fin 4 → ℝ) :
    x ∈ LinearMap.range complementJ.mulVecLin ↔
      ∀ z : Fin 4 → ℝ, exampleC *ᵥ z = 0 →
        (metricL *ᵥ x) ⬝ᵥ (metricL *ᵥ z) = 0 := by
  have hLx (y : Fin 4 → ℝ) : (metricL *ᵥ y) 3 = y 3 := by
    change 0 * y 0 + (0 * y 1 + (0 * y 2 + (1 * y 3 + 0))) = y 3
    ring
  have hLk : metricL *ᵥ kernelVector = Pi.single (3 : Fin 4) 1 := by
    ext i
    fin_cases i <;>
      (norm_num [metricL, kernelVector, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        Pi.single_apply]; decide)
  have hk3 : kernelVector 3 = 1 := rfl
  have hk : exampleC *ᵥ kernelVector = 0 := (example_kernel _).mpr (by rw [hk3, one_smul])
  rw [complement_range]
  constructor
  · intro hx z hz
    conv_lhs => rw [(example_kernel z).mp hz]
    rw [mulVec_smul, hLk, dotProduct_smul, dotProduct_single, mul_one, hLx, hx, smul_zero]
  · intro h
    simpa only [hLk, dotProduct_single, mul_one, hLx] using h kernelVector hk

theorem weighted_observable_complement (x : Fin 4 → ℝ) :
    x ∈ LinearMap.range (complementJ * complementE).mulVecLin ↔
      ∀ z ∈ LinearMap.ker (observability (0 : Matrix (Fin 4) (Fin 4) ℝ) exampleC).mulVecLin,
        x ⬝ᵥ (exampleQ *ᵥ z) = 0 := by
  rw [coordinate_projector.2, observability_zero_ker, weighted_complement]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, exampleQ, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

/-- Initial state transition matrix in the five-state example. -/
def exampleA₅ : Matrix (Fin 5) (Fin 5) ℝ := 0

/-- The four inputs, included in the first four states. -/
def exampleB₅ : Matrix (Fin 5) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]

/-- The output ignores the fifth state. -/
def exampleC₅ : Matrix (Fin 3) (Fin 5) ℝ := !![1, 0, 1, 2, 0; 0, 1, 2, 1, 0; 1, 1, 1, 1, 0]

/-- Coordinate restriction for the proper reachable reduction. -/
def exampleE₅ : Matrix (Fin 4) (Fin 5) ℝ := exampleB₅ᵀ

theorem five_state_positive :
    Nonnegative exampleA₅ ∧ Nonnegative exampleB₅ ∧
      Nonnegative exampleC₅ ∧ Nonnegative exampleE₅ := by
  refine ⟨fun _ _ => le_rfl, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [exampleB₅]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [exampleC₅]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [exampleE₅, exampleB₅]

theorem five_state_coordinate_identities :
    exampleE₅ * exampleB₅ = 1 ∧
    exampleC₅ * exampleB₅ = exampleC ∧
    exampleC * exampleE₅ = exampleC₅ := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [exampleE₅, exampleB₅, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [exampleC₅, exampleB₅, exampleC, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [exampleC₅, exampleE₅, exampleB₅, exampleC, Matrix.mul_apply, Fin.sum_univ_succ]

theorem five_state_reachable_range (x : Fin 5 → ℝ) :
    x ∈ LinearMap.range exampleB₅.mulVecLin ↔ x 4 = 0 := by
  have hB (y : Fin 4 → ℝ) : exampleB₅ *ᵥ y = ![y 0, y 1, y 2, y 3, 0] := by
    ext i
    fin_cases i <;> first | norm_num [exampleB₅, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl]
  constructor
  · rintro ⟨y, rfl⟩
    change (exampleB₅ *ᵥ y) 4 = 0
    rw [hB]
    rfl
  · intro h
    refine ⟨![x 0, x 1, x 2, x 3], ?_⟩
    change exampleB₅ *ᵥ _ = x
    rw [hB]
    ext i
    fin_cases i <;> first | rfl | exact h.symm

theorem five_state_reachable (x : Fin 5 → ℝ) :
    x ∈ Submodule.span ℝ {v | ∃ (k : ℕ) (u : Fin 4 → ℝ),
      v = (exampleA₅ ^ k * exampleB₅) *ᵥ u} ↔ x 4 = 0 := by
  rw [← five_state_reachable_range]
  constructor
  · apply Submodule.span_le.mpr
    rintro v ⟨k, u, rfl⟩
    cases k with
    | zero => exact ⟨u, by simp⟩
    | succ k => simp [exampleA₅, zero_pow (Nat.succ_ne_zero _)]
  · rintro ⟨u, rfl⟩
    exact Submodule.subset_span ⟨0, u, by simp⟩

theorem five_state_reduction (k : ℕ) :
    exampleC₅ * exampleA₅ ^ k * exampleB₅ =
      exampleC * (0 : Matrix (Fin 4) (Fin 4) ℝ) ^ k * (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  cases k with
  | zero => simpa using five_state_coordinate_identities.2.1
  | succ k => simp [exampleA₅, zero_pow (Nat.succ_ne_zero _)]

theorem no_five_to_three_factors (E : Matrix (Fin 3) (Fin 5) ℝ)
    (J : Matrix (Fin 5) (Fin 3) ℝ) (hE : Nonnegative E) (hJ : Nonnegative J) :
    (exampleC₅ * J) * (E * exampleB₅) ≠ exampleC₅ * exampleB₅ := by
  intro heq
  have h := no_four_to_three_factors (E * exampleB₅) (exampleE₅ * J)
    (nonnegative_mul hE five_state_positive.2.1)
    (nonnegative_mul five_state_positive.2.2.2 hJ)
  apply h
  rw [← Matrix.mul_assoc exampleC exampleE₅ J,
    five_state_coordinate_identities.2.2, heq, five_state_coordinate_identities.2.1]

theorem alternative_three_state_realization (k : ℕ) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) * (0 : Matrix (Fin 3) (Fin 3) ℝ) ^ k * exampleC =
      exampleC₅ * exampleA₅ ^ k * exampleB₅ := by
  cases k with
  | zero => simpa using five_state_coordinate_identities.2.1.symm
  | succ k => simp [exampleA₅, zero_pow (Nat.succ_ne_zero _)]

/-- Every system matching the zeroth Markov parameter needs at least three states. -/
theorem example_realization_dim_lower {d : Type*} [Fintype d]
    (B : Matrix d (Fin 4) ℝ) (C : Matrix (Fin 3) d ℝ)
    (h : C * B = exampleC₅ * exampleB₅) : 3 ≤ Fintype.card d := by
  rw [five_state_coordinate_identities.2.1] at h
  rw [← exampleC_rank, ← h]
  exact (Matrix.rank_mul_le_left C B).trans (Matrix.rank_le_card_width C)

end PositiveObservableReduction

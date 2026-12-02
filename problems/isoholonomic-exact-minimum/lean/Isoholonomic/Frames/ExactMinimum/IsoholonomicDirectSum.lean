import Isoholonomic.Frames.IsoholonomicWitnessLength
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Simultaneous orthogonal sums of horizontal loops -/

namespace Isoholonomic.Frames.IsoholonomicHomogeneous

open Matrix Set IsoholonomicBridge
open scoped BigOperators Matrix

noncomputable section

variable {b : Type*} [Fintype b] [DecidableEq b]
  {ι κ : b → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
  [∀ i, DecidableEq (κ i)]

/-- A family of matrix paths run simultaneously on mutually orthogonal coordinate blocks. -/
def simultaneousBlocks (G : ∀ i, ℝ → Matrix (ι i) (κ i) ℂ) (t : ℝ) :
    Matrix (Σ i, ι i) (Σ i, κ i) ℂ :=
  blockDiagonal' fun i => G i t

omit [Fintype b] [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
private theorem hasDerivWithinAt_simultaneousBlocks
    {G G' : ∀ i, ℝ → Matrix (ι i) (κ i) ℂ} {S : Set ℝ} {t : ℝ}
    (hG : ∀ i r s, HasDerivWithinAt (fun u => G i u r s) (G' i t r s) S t)
    (r : Σ i, ι i) (s : Σ i, κ i) :
    HasDerivWithinAt (fun u => simultaneousBlocks G u r s) (simultaneousBlocks G' t r s) S t := by
  rcases r with ⟨i, r⟩
  rcases s with ⟨j, s⟩
  by_cases hij : i = j
  · subst j
    simpa only [simultaneousBlocks, blockDiagonal'_apply_eq] using hG i r s
  · simpa only [simultaneousBlocks, blockDiagonal'_apply_ne _ _ _ hij] using
      (hasDerivWithinAt_const t S (0 : ℂ))

omit [Fintype b] [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
private theorem continuousOn_simultaneousBlocks
    {G : ∀ i, ℝ → Matrix (ι i) (κ i) ℂ} {S : Set ℝ}
    (hG : ∀ i r s, ContinuousOn (fun t => G i t r s) S)
    (r : Σ i, ι i) (s : Σ i, κ i) :
    ContinuousOn (fun t => simultaneousBlocks G t r s) S := by
  rcases r with ⟨i, r⟩
  rcases s with ⟨j, s⟩
  by_cases hij : i = j
  · subst j
    simpa only [simultaneousBlocks, blockDiagonal'_apply_eq] using hG i r s
  · simp only [simultaneousBlocks, blockDiagonal'_apply_ne _ _ _ hij]
    exact continuousOn_const

/-- Simultaneous sums preserve horizontality, including the projection loop and chosen lift. -/
theorem horizontalLoop_simultaneousBlocks
    {Q Q' : ∀ i, ℝ → Matrix (ι i) (ι i) ℂ}
    {F F' : ∀ i, ℝ → Matrix (ι i) (κ i) ℂ}
    (h : ∀ i, HorizontalLoop (Q i) (Q' i) (F i) (F' i)) :
    HorizontalLoop (simultaneousBlocks Q) (simultaneousBlocks Q')
      (simultaneousBlocks F) (simultaneousBlocks F') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht r s
    exact hasDerivWithinAt_simultaneousBlocks (fun i => (h i).hasDeriv_Q t ht) r s
  · intro r s
    exact continuousOn_simultaneousBlocks (fun i => (h i).continuous_Q') r s
  · intro t ht r s
    exact hasDerivWithinAt_simultaneousBlocks (fun i => (h i).hasDeriv_F t ht) r s
  · intro t ht
    simp only [simultaneousBlocks, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
    exact congrArg blockDiagonal' (funext fun i => (h i).lift t ht)
  · intro t ht
    simp only [simultaneousBlocks, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
    rw [show (fun i => (F i t)ᴴ * F i t) = 1 from funext fun i => (h i).frame t ht,
      blockDiagonal'_one]
  · intro t ht
    simp only [simultaneousBlocks, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
    rw [show (fun i => (F i t)ᴴ * F' i t) = 0 from funext fun i => (h i).horizontal t ht,
      blockDiagonal'_zero]
  · exact congrArg blockDiagonal' (funext fun i => (h i).closed)

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- The holonomy of a simultaneous sum is the direct sum of its component holonomies. -/
theorem holonomy_simultaneousBlocks (F : ∀ i, ℝ → Matrix (ι i) (κ i) ℂ) :
    holonomy (simultaneousBlocks F) = blockDiagonal' (fun i => holonomy (F i)) := by
  simp only [holonomy, simultaneousBlocks, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]

/-- The squared Grassmannian speed of a simultaneous sum is the sum of squared speeds. -/
theorem speedSq_simultaneousBlocks (Q' : ∀ i, ℝ → Matrix (ι i) (ι i) ℂ) (t : ℝ) :
    (1 / 2 : ℝ) * ((simultaneousBlocks Q' t) * simultaneousBlocks Q' t).trace.re =
      ∑ i, (1 / 2 : ℝ) * (Q' i t * Q' i t).trace.re := by
  unfold simultaneousBlocks
  rw [← blockDiagonal'_mul,
    Matrix.trace_blockDiagonal', Complex.re_sum, Finset.mul_sum]

/-- Constant-speed blocks run simultaneously with squared length equal to the sum of their
individual squared speeds over the unit interval. -/
theorem lengthSq_simultaneousBlocks (Q' : ∀ i, ℝ → Matrix (ι i) (ι i) ℂ)
    (cost : b → ℝ) (hnonneg : ∀ i, 0 ≤ cost i)
    (hspeed : ∀ i t, t ∈ Icc (0 : ℝ) 1 →
      (1 / 2 : ℝ) * (Q' i t * Q' i t).trace.re = cost i) :
    length (simultaneousBlocks Q') ^ 2 = ∑ i, cost i := by
  have hs : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * ((simultaneousBlocks Q' t) * simultaneousBlocks Q' t).trace.re =
        ∑ i, cost i := by
    intro t ht
    rw [speedSq_simultaneousBlocks]
    exact Finset.sum_congr rfl fun i _ => hspeed i t ht
  rw [length, intervalIntegral.integral_congr
      (g := fun _ => Real.sqrt (∑ i, cost i))
      (fun t ht => congrArg Real.sqrt (hs t (by rwa [uIcc_of_le zero_le_one] at ht))),
    intervalIntegral.integral_const, sub_zero, one_smul,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => hnonneg i)]

#print axioms horizontalLoop_simultaneousBlocks
#print axioms lengthSq_simultaneousBlocks

end

end Isoholonomic.Frames.IsoholonomicHomogeneous

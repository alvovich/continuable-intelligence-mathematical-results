import OjaSubspaceTracking.Energy
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Matrix Set
open scoped Matrix.Norms.Frobenius

namespace OjaSubspaceTracking

variable {m n r s : Type*} [Fintype m] [Fintype n] [Fintype r] [Fintype s]

omit [Fintype m] [Fintype n] in
/-- The entry derivative is the actual derivative in the Frobenius norm. -/
theorem EntryDerivative.hasDerivAt_frobenius [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℂ} {v : Matrix m n ℂ}
    {t : ℝ} (hf : EntryDerivative f v t) : HasDerivAt f v t := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  let pack : (m → n → ℂ) →L[ℝ] Matrix m n ℂ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have h : HasDerivAt (fun u (i : m) (j : n) ↦ f u i j) (fun i j ↦ v i j) t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr (hf i)
  exact pack.hasFDerivAt.comp_hasDerivAt t h

/-- Uniqueness for a homogeneous two-sided linear matrix equation on a compact time interval. -/
theorem homogeneous_linear_zero {F : ℝ → Matrix m n ℂ} {L : ℝ → Matrix m m ℂ}
    {N : ℝ → Matrix n n ℂ} {a t c : ℝ}
    (h0 : F a = 0)
    (hL : ∀ u ∈ Icc a t, ‖L u‖ + ‖N u‖ ≤ c)
    (hF : ∀ u ∈ Icc a t, EntryDerivative F (L u * F u + F u * N u) u) :
    ∀ u ∈ Icc a t, F u = 0 := by
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f' := fun u ↦ L u * F u + F u * N u) (K := c)
    (fun u hu ↦ (hF u hu).hasDerivAt_frobenius.continuousAt.continuousWithinAt)
    (fun u hu ↦ (hF u ⟨hu.1, hu.2.le⟩).hasDerivAt_frobenius.hasDerivWithinAt) h0
  intro u hu
  calc
    ‖L u * F u + F u * N u‖ ≤ ‖L u * F u‖ + ‖F u * N u‖ := norm_add_le _ _
    _ ≤ (‖L u‖ + ‖N u‖) * ‖F u‖ := by
      rw [add_mul, mul_comm ‖N u‖]
      exact add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
    _ ≤ c * ‖F u‖ := mul_le_mul_of_nonneg_right
      (hL u ⟨hu.1, hu.2.le⟩) (norm_nonneg _)

omit [Fintype n] in
/-- Two solutions with the same initial matrix coincide on a compact time interval. -/
theorem linear_flow_unique {X Y : ℝ → Matrix m n ℂ} {L : ℝ → Matrix m m ℂ}
    {a t c : ℝ} (h0 : X a = Y a) (hL : ∀ u ∈ Icc a t, ‖L u‖ ≤ c)
    (hX : ∀ u ∈ Icc a t, EntryDerivative X (L u * X u) u)
    (hY : ∀ u ∈ Icc a t, EntryDerivative Y (L u * Y u) u) :
    ∀ u ∈ Icc a t, X u = Y u := by
  intro u hu
  ext i j
  let Xcol := fun v ↦ Matrix.of (fun p (_ : Unit) ↦ X v p j)
  let Ycol := fun v ↦ Matrix.of (fun p (_ : Unit) ↦ Y v p j)
  have hz : Xcol a - Ycol a = 0 := by ext p e; exact sub_eq_zero.mpr (congrFun₂ h0 p j)
  have hd (v : ℝ) (hv : v ∈ Icc a t) :
      EntryDerivative (fun w ↦ Xcol w - Ycol w) (L v * (Xcol v - Ycol v) +
        (Xcol v - Ycol v) * (0 : Matrix Unit Unit ℂ)) v := by
    intro p e
    rw [Matrix.mul_zero, add_zero, Matrix.mul_sub, Matrix.sub_apply]
    change HasDerivAt (fun w ↦ X w p j - Y w p j)
      ((L v * X v) p j - (L v * Y v) p j) v
    exact ((hX v hv) p j).sub ((hY v hv) p j)
  have hh := homogeneous_linear_zero (F := fun v ↦ Xcol v - Ycol v)
    (N := fun _ ↦ 0) hz (fun v hv ↦ by simpa using hL v hv) hd u hu
  exact sub_eq_zero.mp (congrFun₂ hh i ())

/-- The Oja solution preserves the initial Stiefel constraint on its interval of existence. -/
theorem oja_stiefel [DecidableEq m] [DecidableEq n]
    {U : ℝ → Matrix m n ℂ} {A : ℝ → Matrix m m ℂ} {a t c : ℝ}
    (h0 : (U a)ᴴ * U a = 1)
    (hc : ∀ u ∈ Icc a t,
      ‖((U u)ᴴ * A u * U u)ᴴ‖ + ‖(U u)ᴴ * A u * U u‖ ≤ c)
    (hU : ∀ u ∈ Icc a t, EntryDerivative U ((1 - U u * (U u)ᴴ) * A u * U u) u) :
    ∀ u ∈ Icc a t, (U u)ᴴ * U u = 1 := by
  intro u hu
  apply sub_eq_zero.mp
  let H := fun v ↦ (U v)ᴴ * A v * U v
  apply homogeneous_linear_zero (L := fun v ↦ -(H v)ᴴ) (N := fun v ↦ -H v)
    (sub_eq_zero.mpr h0) (fun v hv ↦ by simpa only [norm_neg, H] using hc v hv) _ u hu
  intro v hv
  have hd := oja_gram_defect (hU v hv)
  dsimp only at hd
  convert hd using 1
  simp only [H, Matrix.neg_mul, Matrix.mul_neg]
  abel

/-- Place the leading and trailing matrix blocks in their original row order. -/
def stack (T : Matrix r n ℂ) (V : Matrix s n ℂ) : Matrix (r ⊕ s) n ℂ :=
  Matrix.of (fun i j ↦ Sum.elim (fun k ↦ T k j) (fun k ↦ V k j) i)

omit [Fintype n] in
theorem stack_mul (A : Matrix r r ℂ) (B : Matrix r s ℂ) (C : Matrix s r ℂ) (D : Matrix s s ℂ)
    (T : Matrix r n ℂ) (V : Matrix s n ℂ) :
    Matrix.fromBlocks A B C D * stack T V = stack (A * T + B * V) (C * T + D * V) := by
  ext i j
  rcases i with i | i <;>
    simp only [stack, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply]

omit [Fintype n] [Fintype r] [Fintype s] in
theorem EntryDerivative.stack {T : ℝ → Matrix r n ℂ} {V : ℝ → Matrix s n ℂ}
    {M : Matrix r n ℂ} {N : Matrix s n ℂ} {t : ℝ}
    (hT : EntryDerivative T M t) (hV : EntryDerivative V N t) :
    EntryDerivative (fun u ↦ stack (T u) (V u)) (stack M N) t := by
  intro i j
  rcases i with i | i
  · exact hT i j
  · exact hV i j

/-- Reconstructed graph coordinates agree with the original block flow, and its leading
block has a two-sided inverse. Existence of the component flows is a separate ODE step. -/
theorem graph_chart_persistence [DecidableEq r]
    {A : ℝ → Matrix r r ℂ} {B : ℝ → Matrix r s ℂ} {C : ℝ → Matrix s r ℂ}
    {D : ℝ → Matrix s s ℂ} {W : ℝ → Matrix (r ⊕ s) r ℂ}
    {T H : ℝ → Matrix r r ℂ} {Z : ℝ → Matrix s r ℂ} {a t c : ℝ}
    (hW0 : W a = stack (T a) (Z a * T a)) (hH0 : H a * T a = 1)
    (hc : ∀ u ∈ Icc a t, ‖Matrix.fromBlocks (A u) (B u) (C u) (D u)‖ ≤ c)
    (hW : ∀ u ∈ Icc a t, EntryDerivative W
      (Matrix.fromBlocks (A u) (B u) (C u) (D u) * W u) u)
    (hT : ∀ u ∈ Icc a t, EntryDerivative T ((A u + B u * Z u) * T u) u)
    (hH : ∀ u ∈ Icc a t, EntryDerivative H (-(H u * (A u + B u * Z u))) u)
    (hZ : ∀ u ∈ Icc a t, EntryDerivative Z (graphField (A u) (B u) (C u) (D u) (Z u)) u) :
    ∀ u ∈ Icc a t, W u = stack (T u) (Z u * T u) ∧
      H u * T u = 1 ∧ T u * H u = 1 := by
  have hp (u : ℝ) (hu : u ∈ Icc a t) :
      EntryDerivative (fun v ↦ stack (T v) (Z v * T v))
        (Matrix.fromBlocks (A u) (B u) (C u) (D u) * stack (T u) (Z u * T u)) u := by
    rw [stack_mul, ← Matrix.mul_assoc (B u), ← Matrix.add_mul]
    exact (hT u hu).stack (graph_reconstruct (hT u hu) (hZ u hu))
  intro u hu
  exact ⟨linear_flow_unique hW0 hc hW hp u hu,
    leading_two_sided_inverse (fun v ↦ A v + B v * Z v) hH0 hT hH hu⟩

end OjaSubspaceTracking

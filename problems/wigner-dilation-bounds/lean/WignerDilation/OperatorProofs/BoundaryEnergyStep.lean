import WignerDilation.OperatorProofs.BoundaryEnergy

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The quadratic form of a one-link block is the two diagonal contributions plus the
two conjugate-direction link contributions. -/
theorem firstLinkedBlock_quadratic
    (z e : ℂ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (x : Unit ⊕ Fin (n + 1) → ℂ) :
    let u := x (.inl ())
    let v (i : Fin (n + 1)) := x (.inr i)
    let w : Fin (n + 1) → ℂ := Pi.single 0 e
    star x ⬝ᵥ ((fromBlocks (Matrix.of fun _ _ : Unit ↦ z) (unitColumn w)ᴴ (unitColumn w) A) *ᵥ x) =
      star u * (z * u) + star u * (star e * v 0) + star (v 0) * (e * u) +
        (star v ⬝ᵥ (A *ᵥ v)) := by
  dsimp only
  let u := x (.inl ())
  let v (i : Fin (n + 1)) := x (.inr i)
  let w : Fin (n + 1) → ℂ := Pi.single 0 e
  let F := Matrix.of fun _ _ : Unit ↦ z
  have h1 : (F *ᵥ (x ∘ Sum.inl)) () = z * u := by
    simp [Matrix.mulVec, dotProduct, F, u]
  have h2 : ((unitColumn w)ᴴ *ᵥ (x ∘ Sum.inr)) () = star e * v 0 := by
    simp only [Matrix.mulVec, unitColumn, Matrix.conjTranspose_apply, Matrix.of_apply]
    change (star w) ⬝ᵥ v = _
    rw [Pi.star_single, single_dotProduct]
  have h3 : unitColumn w *ᵥ (x ∘ Sum.inl) = Pi.single 0 (e * u) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, unitColumn, Matrix.of_apply, Fintype.sum_unique,
      show (default : Unit) = () from rfl, Function.comp_apply]
    change (Pi.single 0 e : Fin (n + 1) → ℂ) i * u =
      (Pi.single 0 (e * u) : Fin (n + 1) → ℂ) i
    rw [Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    show (default : Unit) = () from rfl, Pi.star_apply, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    mul_add, Finset.sum_add_distrib]
  change star u * (F *ᵥ (x ∘ Sum.inl)) () +
    star u * ((unitColumn w)ᴴ *ᵥ (x ∘ Sum.inr)) () +
      ((∑ i, star (v i) * (unitColumn w *ᵥ (x ∘ Sum.inl)) i) +
        (∑ i, star (v i) * (A *ᵥ v) i)) =
    star u * (z * u) + star u * (star e * v 0) + star (v 0) * (e * u) +
      (∑ i, star (v i) * (A *ᵥ v) i)
  rw [h1, h2, h3]
  have h4 : (∑ i, star (x (.inr i)) * (Pi.single 0 (e * u) : Fin (n + 1) → ℂ) i) =
      star (v 0) * (e * u) := by
    change (star v) ⬝ᵥ Pi.single 0 (e * u) = _
    rw [dotProduct_single]
    rfl
  rw [h4]
  ring

/-- A new scalar coordinate and one link preserve the uniform operator bound and
the one-coordinate reserve of the trailing block. -/
theorem firstLinkedBlock_boundaryEnergy
    (z e : ℂ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    {a b : ℝ} (hb : 0 ≤ b) (hz : ‖z‖ ≤ a) (he : ‖e‖ ≤ b)
    (hA : boundaryEnergyBound A a b) (x : Unit ⊕ Fin (n + 1) → ℂ) :
    let w : Fin (n + 1) → ℂ := Pi.single 0 e
    let M := fromBlocks (Matrix.of fun _ _ : Unit ↦ z) (unitColumn w)ᴴ (unitColumn w) A
    ‖star x ⬝ᵥ (M *ᵥ x)‖ ≤
      (a + 2 * b) * (∑ i, ‖x i‖ ^ 2) - b * ‖x (.inl ())‖ ^ 2 := by
  dsimp only
  rw [firstLinkedBlock_quadratic, Fintype.sum_sum_type, Fintype.sum_unique,
    show (default : Unit) = () from rfl]
  let u := x (.inl ())
  let v (i : Fin (n + 1)) := x (.inr i)
  have hQ := hA v
  have hDi : ‖star u * (z * u)‖ ≤ a * ‖u‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_star]
    nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg ‖u‖)]
  have hCr1 : ‖star u * (star e * v 0)‖ ≤ b * (‖u‖ * ‖v 0‖) := by
    rw [norm_mul, norm_mul, norm_star, norm_star]
    nlinarith [mul_le_mul_of_nonneg_right he (mul_nonneg (norm_nonneg u) (norm_nonneg (v 0)))]
  have hCr2 : ‖star (v 0) * (e * u)‖ ≤ b * (‖u‖ * ‖v 0‖) := by
    rw [norm_mul, norm_mul, norm_star]
    nlinarith [mul_le_mul_of_nonneg_right he (mul_nonneg (norm_nonneg u) (norm_nonneg (v 0)))]
  have hSquare := mul_nonneg hb (sq_nonneg (‖u‖ - ‖v 0‖))
  change ‖star u * (z * u) + star u * (star e * v 0) + star (v 0) * (e * u) +
      (star v ⬝ᵥ (A *ᵥ v))‖ ≤
    (a + 2 * b) * (‖u‖ ^ 2 + ∑ i, ‖v i‖ ^ 2) - b * ‖u‖ ^ 2
  refine (norm_add_le _ _).trans ?_
  have h12 := norm_add_le (star u * (z * u)) (star u * (star e * v 0))
  have h123 := norm_add_le (star u * (z * u) + star u * (star e * v 0)) (star (v 0) * (e * u))
  nlinarith

end WignerDilation.OperatorProofs

import WignerDilation.OperatorProofs.GUESweep

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The same Hermitian Gaussian matrix in units with variance one on its diagonal.
The Gaussian coordinates and independent-block conditioning remain unchanged. -/
def unnormalizedGUE (g : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Real.sqrt n • gueMatrix g

theorem unnormalizedGUE_isHermitian (g : Fin n × Fin n → ℝ) : (unnormalizedGUE g).IsHermitian := by
  change (Real.sqrt n • gueMatrix g)ᴴ = _
  rw [Matrix.conjTranspose_smul, (gueMatrix_isHermitian g).eq, star_trivial]
  rfl

theorem unnormalizedGUE_topDiag (g : Fin (n + 1) × Fin (n + 1) → ℝ) :
    unnormalizedGUE g 0 0 = (g (0, 0) : ℂ) := by
  have hPos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := by positivity
  rw [unnormalizedGUE, Matrix.smul_apply, gueMatrix_topDiag, Complex.real_smul,
    ← Complex.ofReal_mul]
  congr 1
  field_simp

/-- Length of the surviving link in the unnormalized matrix, exactly in its
standard Gaussian coordinates. -/
theorem unnormalizedGUE_link_normSq
    (g : GUEBoundary (n + 1) → ℝ) :
    ‖-(Real.sqrt (n + 2 : ℕ) • complexColumnAnchor 0 (gueBoundaryColumn g))‖ ^ 2 =
      (∑ p : Fin (n + 1) × Bool, g (gueEdgeIndex p) ^ 2) / 2 := by
  have hp : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
  rw [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp.le,
    norm_complexColumnAnchor, norm_sq_gueBoundaryColumn]
  have h : ((n + 2 : ℕ) : ℝ) = ((n + 1 + 1 : ℕ) : ℝ) := rfl
  rw [h]
  field_simp

private theorem smul_unitColumn (r : ℝ) (v : Fin n → ℂ) :
    r • unitColumn v = unitColumn (r • v) := by
  ext i j
  rfl

/-- In variance-one units the exact sweeps have no change of scale in the trailing block. -/
theorem unnormalizedGUE_singleSweep (g : Fin (n + 2) × Fin (n + 2) → ℝ) :
    let b : GUEBoundary (n + 1) → ℝ := fun p ↦ g p.val
    let Q := gueSweepUnitary b
    let U := extendColumnRotation Q
    let w := -(Real.sqrt (n + 2 : ℕ) • complexColumnAnchor 0 (gueBoundaryColumn b))
    let v : Fin (n + 1) → ℂ := Pi.single 0 w
    U * (unnormalizedGUE g).submatrix (firstIndexEquiv (n + 1)) (firstIndexEquiv (n + 1)) * Uᴴ =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ (g (0, 0) : ℂ)) (unitColumn v)ᴴ
        (unitColumn v) (unnormalizedGUE (gueSweepTail b (gueTailCoordinates g))) := by
  dsimp only
  let b : GUEBoundary (n + 1) → ℝ := fun p ↦ g p.val
  let Q := gueSweepUnitary b
  let U := extendColumnRotation Q
  let e := firstIndexEquiv (n + 1)
  let a := complexColumnAnchor 0 (gueBoundaryColumn b)
  let v : Fin (n + 1) → ℂ := -Pi.single 0 a
  let t := Real.sqrt (n + 2 : ℕ)
  let r := Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 1 + 1))
  let A := gueMatrix (gueSweepTail b (gueTailCoordinates g))
  change U * (t • gueMatrix g).submatrix e e * Uᴴ =
    fromBlocks (Matrix.of fun _ _ : Unit ↦ (g (0,0) : ℂ))
      (unitColumn (Pi.single 0 (-(t • a))))ᴴ (unitColumn (Pi.single 0 (-(t • a))))
      (unnormalizedGUE (gueSweepTail b (gueTailCoordinates g)))
  have hs : (t • gueMatrix g).submatrix e e = t • (gueMatrix g).submatrix e e := rfl
  have hsw : U * (gueMatrix g).submatrix e e * Uᴴ =
      fromBlocks (Matrix.of fun _ _ : Unit ↦ gueMatrix g 0 0) (unitColumn v)ᴴ (unitColumn v)
        (r • A) := gueSingleSweep_matrix g
  have hTop : t • (Matrix.of fun _ _ : Unit ↦ gueMatrix g 0 0) =
      Matrix.of fun _ _ : Unit ↦ (g (0, 0) : ℂ) := by
    ext i j
    exact unnormalizedGUE_topDiag g
  have hRight : t • v = Pi.single 0 (-(t • a)) := by
    ext i
    simp only [v, Pi.smul_apply, Pi.neg_apply, smul_neg, Pi.single_apply]
    split_ifs <;> simp
  have hScale : t * r = Real.sqrt (n + 1 : ℕ) := by
    have hn : 0 < (n : ℝ) + 1 + 1 := by positivity
    dsimp [t, r]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [show (n : ℝ) + 2 = (n : ℝ) + 1 + 1 from by ring]
    rw [Real.sqrt_div (by positivity)]
    field_simp
  have hLeft : t • (unitColumn v)ᴴ = (unitColumn (Pi.single 0 (-(t • a))))ᴴ := by
    calc
      _ = (t • unitColumn v)ᴴ := by rw [Matrix.conjTranspose_smul, star_trivial]
      _ = _ := by rw [smul_unitColumn, hRight]
  rw [hs, Matrix.mul_smul, Matrix.smul_mul, hsw, Matrix.fromBlocks_smul, hTop, hLeft,
    smul_unitColumn, hRight, smul_smul, hScale]
  rfl

end

end WignerDilation.OperatorProofs

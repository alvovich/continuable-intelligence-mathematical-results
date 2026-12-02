import VolumeSamplingGap.Optimization
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace

open Matrix
open scoped Matrix

namespace VolumeSamplingGap

abbrev Vec4 := Fin 4 → ℝ
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- The determinant of the two coordinate rows of the given two-frame. -/
def minor (x y : Vec4) (i j : Fin 4) : ℝ := x i * y j - x j * y i

def coordinates (x y : Vec4) : Coordinates :=
  ⟨minor x y 0 1, minor x y 0 2, minor x y 0 3,
    minor x y 1 2, minor x y 1 3, minor x y 2 3⟩

theorem coordinates_normSq (x y : Vec4) :
    (coordinates x y).normSq = (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2 := by
  simp only [Coordinates.normSq, coordinates, minor, dotProduct, Fin.sum_univ_four]
  ring

theorem coordinates_plucker (x y : Vec4) :
    (coordinates x y).p01 * (coordinates x y).p23 +
      (coordinates x y).p03 * (coordinates x y).p12 =
        (coordinates x y).p02 * (coordinates x y).p13 := by
  simp only [coordinates, minor]
  ring

theorem coordinates_unitSimple {x y : Vec4}
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0) :
    (coordinates x y).IsUnitSimple := by
  exact ⟨by rw [coordinates_normSq, hx, hy, hxy]; norm_num, coordinates_plucker x y⟩

def RealOrthogonal (V : Mat4) : Prop := V * Vᵀ = 1

theorem row_orthonormal {V : Mat4} (hV : RealOrthogonal V) :
    V 0 ⬝ᵥ V 0 = 1 ∧ V 1 ⬝ᵥ V 1 = 1 ∧ V 0 ⬝ᵥ V 1 = 0 := by
  unfold RealOrthogonal at hV
  refine ⟨?_, ?_, ?_⟩
  · simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hV 0) 0
  · simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hV 1) 1
  · simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hV 0) 1

def gram (x y : Vec4) : Mat4 := vecMulVec x x + vecMulVec y y

@[simp] theorem gram_apply (x y : Vec4) (i j : Fin 4) :
    gram x y i j = x i * x j + y i * y j := rfl

noncomputable def orbit (q : ℝ) (V : Mat4) : Mat4 :=
  Vᵀ * diagonal ![(1 + q)⁻¹, (1 + q)⁻¹, 1, 1] * V

noncomputable def inverseOrbit (q : ℝ) (V : Mat4) : Mat4 :=
  Vᵀ * diagonal ![1 + q, 1 + q, 1, 1] * V

theorem inverseOrbit_eq (q : ℝ) {V : Mat4} (hV : RealOrthogonal V) :
    inverseOrbit q V = 1 + q • gram (V 0) (V 1) := by
  have hh : Vᵀ * V = 1 := mul_eq_one_comm.mp hV
  ext i j
  have hh' := congrFun (congrFun hh i) j
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_four] at hh'
  rw [inverseOrbit, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply, Fin.sum_univ_four, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, gram_apply]
  change V 0 i * (1 + q) * V 0 j + V 1 i * (1 + q) * V 1 j +
    V 2 i * 1 * V 2 j + V 3 i * 1 * V 3 j =
      (1 : Mat4) i j + q * (V 0 i * V 0 j + V 1 i * V 1 j)
  linear_combination hh'

theorem orbit_inv {q : ℝ} (hq : 0 < q) {V : Mat4} (hV : RealOrthogonal V) :
    (orbit q V)⁻¹ = inverseOrbit q V := by
  have hd : diagonal (![1 + q, 1 + q, 1, 1] : Vec4) *
      diagonal (![ (1 + q)⁻¹, (1 + q)⁻¹, 1, 1] : Vec4) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp [show 1 + q ≠ 0 by positivity]
  have hVo : Vᵀ * V = 1 := mul_eq_one_comm.mp hV
  apply Matrix.inv_eq_left_inv
  unfold orbit inverseOrbit
  calc
    _ = Vᵀ * diagonal ![1 + q, 1 + q, 1, 1] * (V * Vᵀ) *
        diagonal ![(1 + q)⁻¹, (1 + q)⁻¹, 1, 1] * V := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hV, Matrix.mul_one, Matrix.mul_assoc Vᵀ, hd, Matrix.mul_one, hVo]

theorem orbit_posDef {q : ℝ} (hq : 0 < q) {V : Mat4} (hV : RealOrthogonal V) :
    (orbit q V).PosDef := by
  have hD : (diagonal (![ (1 + q)⁻¹, (1 + q)⁻¹, 1, 1] : Vec4)).PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> simp [show 0 < 1 + q by positivity]
  have hv : Function.Injective (V *ᵥ ·) := by
    intro x y hxy
    have h := congrArg (Vᵀ *ᵥ ·) hxy
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hV,
      Matrix.one_mulVec, Matrix.one_mulVec] at h
  simpa only [orbit, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.conjTranspose_mul_mul_same hv

theorem trace_inv_two (A : Mat2) : A⁻¹.trace = A.trace / A.det := by
  rw [Matrix.inv_def, Matrix.trace_smul, Matrix.adjugate_fin_two, Matrix.trace_fin_two_of,
    Matrix.trace_fin_two, Ring.inverse_eq_inv, smul_eq_mul, div_eq_mul_inv]
  ring

theorem schur_eq_inverse_block {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (K : Matrix (m ⊕ n) (m ⊕ n) ℝ) (hK : K.PosDef) :
    K.toBlocks₂₂ - K.toBlocks₂₁ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂ =
      (K⁻¹.toBlocks₂₂)⁻¹ := by
  let A := K.toBlocks₁₁
  let B := K.toBlocks₁₂
  let C := K.toBlocks₂₁
  let D := K.toBlocks₂₂
  have hA : A.PosDef := hK.submatrix Sum.inl_injective
  let : Invertible A := hA.isUnit.invertible
  have hB : (fromBlocks A B C D).PosDef := by
    simpa only [A, B, C, D, Matrix.fromBlocks_toBlocks] using hK
  let : Invertible (fromBlocks A B C D) := hB.isUnit.invertible
  let : Invertible (D - C * ⅟A * B) := Matrix.invertibleOfFromBlocks₁₁Invertible A B C D
  have hS := Matrix.invOf_fromBlocks₁₁_eq A B C D
  simp only [Matrix.invOf_eq_nonsing_inv] at hS
  have hb := congrArg Matrix.toBlocks₂₂ hS
  simp only [A, B, C, D, Matrix.fromBlocks_toBlocks, Matrix.toBlocks_fromBlocks₂₂] at hb
  have hdet : IsUnit (D - C * A⁻¹ * B).det := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using
      (Matrix.isUnit_iff_isUnit_det (D - C * ⅟A * B)).mp
        (isUnit_of_invertible (D - C * ⅟A * B))
  rw [hb]
  exact (Matrix.nonsing_inv_nonsing_inv _ hdet).symm

theorem nystromTrace_eq_trace_schur {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (K : Matrix (m ⊕ n) (m ⊕ n) ℝ)
    (hK : K.PosDef) :
    (K - K.submatrix id Sum.inl * K.toBlocks₁₁⁻¹ * K.submatrix Sum.inl id).trace =
      (K.toBlocks₂₂ - K.toBlocks₂₁ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂).trace := by
  let A := K.toBlocks₁₁
  have hA : A.PosDef := hK.submatrix Sum.inl_injective
  have hdet := Matrix.isUnit_iff_isUnit_det A |>.mp hA.isUnit
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  have hleft (i : m) : (K - K.submatrix id Sum.inl * A⁻¹ * K.submatrix Sum.inl id)
      (Sum.inl i) (Sum.inl i) = 0 := by
    have hm := congrFun (congrFun (show A * A⁻¹ * A = A by rw [hAA, Matrix.one_mul]) i) i
    change K (Sum.inl i) (Sum.inl i) - (A * A⁻¹ * A) i i = 0
    exact sub_eq_zero.mpr hm.symm
  have hright (j : n) : (K - K.submatrix id Sum.inl * A⁻¹ * K.submatrix Sum.inl id)
      (Sum.inr j) (Sum.inr j) =
      (K.toBlocks₂₂ - K.toBlocks₂₁ * A⁻¹ * K.toBlocks₁₂) j j := rfl
  change (∑ i : m, (K - K.submatrix id Sum.inl * A⁻¹ * K.submatrix Sum.inl id)
      (Sum.inl i) (Sum.inl i)) +
    (∑ j : n, (K - K.submatrix id Sum.inl * A⁻¹ * K.submatrix Sum.inl id)
      (Sum.inr j) (Sum.inr j)) = ∑ j : n, (K.toBlocks₂₂ - K.toBlocks₂₁ * A⁻¹ * K.toBlocks₁₂) j j
  simp only [hleft, hright, Finset.sum_const_zero, zero_add]

/-- The six possible pairs of unselected columns, with the remaining pair selected. -/
inductive ColumnPair
  | p01 | p02 | p03 | p12 | p13 | p23

/-- Place the selected columns first and the unselected columns last. -/
def pairOrder : ColumnPair → Fin 4 ≃ Fin 4
  | .p01 => (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  | .p02 => (Equiv.swap 0 2).trans (Equiv.swap 2 3)
  | .p03 => Equiv.swap 0 2
  | .p12 => (Equiv.swap 1 3).trans (Equiv.swap 1 2)
  | .p13 => Equiv.swap 1 2
  | .p23 => Equiv.refl _

def pairSplit (pair : ColumnPair) : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
  (finSumFinEquiv (m := 2) (n := 2)).trans (pairOrder pair)

def ColumnPair.square (pair : ColumnPair) (p : Coordinates) : ℝ :=
  match pair with
  | .p01 => p.p01 ^ 2
  | .p02 => p.p02 ^ 2
  | .p03 => p.p03 ^ 2
  | .p12 => p.p12 ^ 2
  | .p13 => p.p13 ^ 2
  | .p23 => p.p23 ^ 2

def ColumnPair.complement : ColumnPair → ColumnPair
  | .p01 => .p23
  | .p02 => .p13
  | .p03 => .p12
  | .p12 => .p03
  | .p13 => .p02
  | .p23 => .p01

theorem minor_right_of_pair (pair : ColumnPair) (x y : Vec4) :
    minor x y (pairOrder pair 2) (pairOrder pair 3) ^ 2 = pair.square (coordinates x y) := by
  cases pair <;> norm_num [pairOrder, ColumnPair.square, coordinates, Equiv.swap_apply_def,
    minor, Equiv.trans_apply, Fin.ext_iff]

theorem minor_left_of_pair (pair : ColumnPair) (x y : Vec4) :
    minor x y (pairOrder pair 0) (pairOrder pair 1) ^ 2 =
      pair.complement.square (coordinates x y) := by
  cases pair <;>
    norm_num [pairOrder, ColumnPair.complement, ColumnPair.square, coordinates,
      Equiv.swap_apply_def, minor, Equiv.trans_apply, Fin.ext_iff] <;> ring

private theorem perm_dotProduct (e : Fin 4 ≃ Fin 4) (x y : Vec4) :
    ((x ∘ e) ⬝ᵥ (y ∘ e)) = x ⬝ᵥ y := by
  exact Equiv.sum_comp e (fun i ↦ x i * y i)

private def lastTwo : Fin 2 → Fin 4 := Fin.natAdd 2

private theorem gram_lastTwo_det (x y : Vec4) :
    ((gram x y).submatrix lastTwo lastTwo).det = minor x y 2 3 ^ 2 := by
  rw [Matrix.det_fin_two]
  change (x 2 * x 2 + y 2 * y 2) * (x 3 * x 3 + y 3 * y 3) -
    (x 2 * x 3 + y 2 * y 3) * (x 3 * x 2 + y 3 * y 2) = minor x y 2 3 ^ 2
  unfold minor
  ring

private theorem trace_gram_lastTwo {x y : Vec4}
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0) :
    ((gram x y).submatrix lastTwo lastTwo).trace =
      1 + minor x y 2 3 ^ 2 - minor x y 0 1 ^ 2 := by
  let sx := x 2 ^ 2 + x 3 ^ 2
  let sy := y 2 ^ 2 + y 3 ^ 2
  let t := x 2 * y 2 + x 3 * y 3
  have hSx : x 0 ^ 2 + x 1 ^ 2 = 1 - sx := by
    simp only [dotProduct, Fin.sum_univ_four] at hx
    dsimp [sx]
    nlinarith
  have hSy : y 0 ^ 2 + y 1 ^ 2 = 1 - sy := by
    simp only [dotProduct, Fin.sum_univ_four] at hy
    dsimp [sy]
    nlinarith
  have hT : x 0 * y 0 + x 1 * y 1 = -t := by
    simp only [dotProduct, Fin.sum_univ_four] at hxy
    dsimp [t]
    linarith
  have hu : minor x y 2 3 ^ 2 = sx * sy - t ^ 2 := by
    unfold minor sx sy t
    ring
  have hv : minor x y 0 1 ^ 2 = (1 - sx) * (1 - sy) - t ^ 2 := by
    rw [← hSx, ← hSy, ← neg_sq t, ← hT]
    unfold minor
    ring
  rw [Matrix.trace_fin_two, hu, hv]
  change x 2 * x 2 + y 2 * y 2 + (x 3 * x 3 + y 3 * y 3) =
    1 + (sx * sy - t ^ 2) - ((1 - sx) * (1 - sy) - t ^ 2)
  unfold sx sy
  ring

private theorem trace_det_identity (q : ℝ) (P : Mat2) :
    (1 + q • P).trace = 2 + q * P.trace ∧
      (1 + q • P).det = 1 + q * P.trace + q ^ 2 * P.det := by
  constructor
  · simp only [Matrix.trace_fin_two, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      smul_eq_mul]
    ring
  · simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), Matrix.smul_apply,
      smul_eq_mul, zero_add]
    ring


/-- The trace and determinant of the unselected inverse principal block. -/
theorem inverseBlock_trace_det (q : ℝ) {V : Mat4} (hV : RealOrthogonal V)
    (pair : ColumnPair) :
    let J := ((inverseOrbit q V).submatrix (pairSplit pair) (pairSplit pair)).toBlocks₂₂
    let p := coordinates (V 0) (V 1)
    J.trace = 2 + q + q * pair.square p - q * pair.complement.square p ∧
      J.det = 1 + q + q * (q + 1) * pair.square p - q * pair.complement.square p := by
  let e := pairSplit pair
  have hblock : ((inverseOrbit q V).submatrix e e).toBlocks₂₂ =
      1 + q • (gram (V 0 ∘ pairOrder pair) (V 1 ∘ pairOrder pair)).submatrix lastTwo lastTwo := by
    rw [inverseOrbit_eq q hV]
    ext i j
    change (1 + q • gram (V 0) (V 1)) (e (Sum.inr i)) (e (Sum.inr j)) = _
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, gram_apply,
      Function.comp_apply]
    have he (k : Fin 2) : e (Sum.inr k) = pairOrder pair (lastTwo k) := rfl
    rw [he i, he j]
    have hid : (1 : Mat4) (e (Sum.inr i)) (e (Sum.inr j)) = (1 : Mat2) i j := by
      simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]
    rw [← he i, ← he j, hid]
  have hrows := row_orthonormal hV
  have hx : (V 0 ∘ pairOrder pair) ⬝ᵥ (V 0 ∘ pairOrder pair) = 1 :=
    (perm_dotProduct _ _ _).trans hrows.1
  have hy : (V 1 ∘ pairOrder pair) ⬝ᵥ (V 1 ∘ pairOrder pair) = 1 :=
    (perm_dotProduct _ _ _).trans hrows.2.1
  have hxy : (V 0 ∘ pairOrder pair) ⬝ᵥ (V 1 ∘ pairOrder pair) = 0 :=
    (perm_dotProduct _ _ _).trans hrows.2.2
  have ht := trace_gram_lastTwo hx hy hxy
  have hd := gram_lastTwo_det (V 0 ∘ pairOrder pair) (V 1 ∘ pairOrder pair)
  change _ = 1 + minor (V 0) (V 1) (pairOrder pair 2) (pairOrder pair 3) ^ 2 -
    minor (V 0) (V 1) (pairOrder pair 0) (pairOrder pair 1) ^ 2 at ht
  change _ = minor (V 0) (V 1) (pairOrder pair 2) (pairOrder pair 3) ^ 2 at hd
  rw [minor_right_of_pair, minor_left_of_pair] at ht
  rw [minor_right_of_pair] at hd
  change _ = _ ∧ _ = _
  rw [hblock, (trace_det_identity _ _).1, (trace_det_identity _ _).2, ht, hd]
  constructor <;> ring

/-- The trace residual in Problem 4.7 with its columns reordered by the chosen pair. -/
noncomputable def pairError (q : ℝ) (V : Mat4) (pair : ColumnPair) : ℝ :=
  let K := (orbit q V).submatrix (pairSplit pair) (pairSplit pair)
  (K - K.submatrix id Sum.inl * K.toBlocks₁₁⁻¹ * K.submatrix Sum.inl id).trace

theorem pairError_eq_inv_reciprocal {q : ℝ} (hq : 0 < q) {V : Mat4} (hV : RealOrthogonal V)
    (pair : ColumnPair) :
    pairError q V pair =
      (reciprocalError q (pair.square (coordinates (V 0) (V 1)))
        (pair.complement.square (coordinates (V 0) (V 1))))⁻¹ := by
  let e := pairSplit pair
  let K := (orbit q V).submatrix e e
  have hK : K.PosDef := (orbit_posDef hq hV).submatrix e.injective
  have hKinv : K⁻¹ = (inverseOrbit q V).submatrix e e := by
    unfold K
    rw [Matrix.inv_submatrix_equiv _ e e, orbit_inv hq hV]
  have ⟨ht, hd⟩ := inverseBlock_trace_det q hV pair
  change (K - K.submatrix id Sum.inl * K.toBlocks₁₁⁻¹ * K.submatrix Sum.inl id).trace = _
  rw [nystromTrace_eq_trace_schur K hK, schur_eq_inverse_block K hK, hKinv, trace_inv_two,
    ht, hd, reciprocalError, inv_div]

end VolumeSamplingGap

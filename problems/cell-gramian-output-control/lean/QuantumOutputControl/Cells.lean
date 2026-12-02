import QuantumOutputControl.Radius
import QuantumOutputControl.Pseudoinverse
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open scoped BigOperators Matrix RealInnerProductSpace

namespace QuantumOutputControl

open Pseudoinverse Matrix

variable {m p : Type*} [Fintype p]

/-- Columns in the orthonormal control coordinates. -/
noncomputable def cellMatrix (length : p → ℝ) (avg : m → p → ℝ) : Matrix m p ℝ :=
  Matrix.of fun i c => Real.sqrt (length c) * avg i c

def gramian (K : Matrix m p ℝ) : Matrix m m ℝ := K * Kᵀ

theorem cell_gramian_entry (length : p → ℝ) (avg : m → p → ℝ)
    (h : ∀ c, 0 ≤ length c) (i j : m) :
    gramian (cellMatrix length avg) i j = ∑ c, length c * avg i c * avg j c := by
  simp only [gramian, cellMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro c _
  calc
    _ = (Real.sqrt (length c)) ^ 2 * avg i c * avg j c := by ring
    _ = _ := by rw [Real.sq_sqrt (h c)]

theorem gramian_symmetric (K : Matrix m p ℝ) :
    (gramian K)ᵀ = gramian K := by simp [gramian, Matrix.transpose_mul]

variable [Fintype m]

noncomputable def rightInverse [DecidableEq m] (K : Matrix m p ℝ) (z : m → ℝ) : p → ℝ :=
  Kᵀ *ᵥ ((gramian K)⁻¹ *ᵥ z)

theorem cell_right_inverse [DecidableEq m] (K : Matrix m p ℝ)
    (h : IsUnit (gramian K).det) (z : m → ℝ) :
    K *ᵥ rightInverse K z = z := by
  rw [rightInverse, Matrix.mulVec_mulVec, ← gramian, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]

theorem right_inverse_energy [DecidableEq m] (K : Matrix m p ℝ)
    (h : IsUnit (gramian K).det) (z : m → ℝ) :
    rightInverse K z ⬝ᵥ rightInverse K z = ((gramian K)⁻¹ *ᵥ z) ⬝ᵥ z := by
  conv_lhs => lhs; rw [rightInverse]
  rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec,
    cell_right_inverse K h, dotProduct_comm]

private theorem nonsingular_pinv {m : Type*} [Fintype m] [DecidableEq m]
    (G : Matrix m m ℝ) (h : IsUnit G.det) (x : EuclideanSpace ℝ m) :
    pinv (toEuclideanLin G) x = toEuclideanLin G⁻¹ x := by
  let A := toEuclideanLin G
  let N := toEuclideanLin G⁻¹
  have hl : N.comp A = LinearMap.id :=
    (Matrix.toLpLin_mul 2 2 2 G⁻¹ G).symm.trans
      (by rw [Matrix.nonsing_inv_mul _ h, Matrix.toLpLin_one])
  have hr : A.comp N = LinearMap.id :=
    (Matrix.toLpLin_mul 2 2 2 G G⁻¹).symm.trans
      (by rw [Matrix.mul_nonsing_inv _ h, Matrix.toLpLin_one])
  have hleft : Function.LeftInverse N A := fun y => LinearMap.congr_fun hl y
  have hright : Function.RightInverse N A := fun y => LinearMap.congr_fun hr y
  have hx : x ∈ A.range := ⟨N x, hright x⟩
  apply hleft.injective
  rw [map_pinv]
  exact (Submodule.starProjection_eq_self_iff.mpr hx).trans (hright x).symm

/-- The explicit cell right inverse is the canonical least-preimage operator. -/
theorem right_inverse_eq_pinv [DecidableEq m] [DecidableEq p] (K : Matrix m p ℝ)
    (h : IsUnit (gramian K).det) (z : m → ℝ) :
    (WithLp.toLp 2 (rightInverse K z) : EuclideanSpace ℝ p) =
      pinv (Matrix.toEuclideanLin K) (WithLp.toLp 2 z) := by
  have hg : (toEuclideanLin K).comp (toEuclideanLin K).adjoint = toEuclideanLin (gramian K) := by
    rw [gramian, ← toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.toLpLin_mul 2 2 2 K Kᵀ).symm
  rw [pinv_eq_adjoint_comp_pinv_gram, LinearMap.comp_apply, hg,
    nonsingular_pinv _ h]
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

theorem dot_self_norm {n : Type*} [Fintype n] (z : n → ℝ) :
    z ⬝ᵥ z = ‖(WithLp.toLp 2 z : EuclideanSpace ℝ n)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, pow_two]

theorem right_inverse_minimal [DecidableEq m] (K : Matrix m p ℝ)
    (h : IsUnit (gramian K).det) (z : m → ℝ) (a : p → ℝ) (ha : K *ᵥ a = z) :
    a ⬝ᵥ a = rightInverse K z ⬝ᵥ rightInverse K z +
      (a - rightInverse K z) ⬝ᵥ (a - rightInverse K z) := by
  classical
  let T := toEuclideanLin K
  have he : T (WithLp.toLp 2 a) = WithLp.toLp 2 z := by
    change WithLp.toLp 2 (K *ᵥ a) = _
    rw [ha]
  have htarget : WithLp.toLp 2 z ∈ T.range := ⟨WithLp.toLp 2 a, he⟩
  have hp := ((pinv_preimage T (WithLp.toLp 2 z)).2 htarget).2.2.2 _ he
  rw [← right_inverse_eq_pinv K h z] at hp
  simpa only [dot_self_norm, WithLp.toLp_sub] using hp

theorem right_inverse_component [DecidableEq m] (K : Matrix m p ℝ) (z : m → ℝ) (c : p) :
    rightInverse K z c = z ⬝ᵥ ((gramian K)⁻¹ *ᵥ fun i => K i c) := by
  change (fun i => K i c) ⬝ᵥ ((gramian K)⁻¹ *ᵥ z) = _
  have hs : ((gramian K)⁻¹)ᵀ = (gramian K)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gramian_symmetric]
  rw [← Matrix.dotProduct_transpose_mulVec, hs]

omit [Fintype p] in
theorem dot_as_inner (x y : m → ℝ) :
    x ⬝ᵥ y = inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ m) (WithLp.toLp 2 y) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

theorem component_bound [DecidableEq m] (K : Matrix m p ℝ) (z : m → ℝ) (c : p) :
    |rightInverse K z c| ≤ ‖(WithLp.toLp 2 z : EuclideanSpace ℝ m)‖ *
      ‖(WithLp.toLp 2 ((gramian K)⁻¹ *ᵥ fun i => K i c) : EuclideanSpace ℝ m)‖ := by
  rw [right_inverse_component, dot_as_inner]
  exact abs_real_inner_le_norm _ _

theorem right_inverse_norm_bound [DecidableEq m] (K : Matrix m p ℝ)
    (h : IsUnit (gramian K).det) (w : ℝ) (hw : 0 < w)
    (hG : ∀ x : m → ℝ, w * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (gramian K *ᵥ x)) (z : m → ℝ) :
    ‖(WithLp.toLp 2 (rightInverse K z) : EuclideanSpace ℝ p)‖ ^ 2 ≤
      ‖(WithLp.toLp 2 z : EuclideanSpace ℝ m)‖ ^ 2 / w := by
  let y := (gramian K)⁻¹ *ᵥ z
  have hy : gramian K *ᵥ y = z := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]
  let ny := ‖(WithLp.toLp 2 y : EuclideanSpace ℝ m)‖
  let nz := ‖(WithLp.toLp 2 z : EuclideanSpace ℝ m)‖
  have hup : y ⬝ᵥ z ≤ ny * nz := by
    rw [dot_as_inner]
    exact real_inner_le_norm _ _
  have hG' (x : EuclideanSpace ℝ m) :
      w * ‖x‖ ^ 2 ≤ RCLike.re (inner ℝ x (toEuclideanLin (gramian K) x)) := by
    change w * ‖x‖ ^ 2 ≤ inner ℝ x (toEuclideanLin (gramian K) x)
    simpa only [dot_as_inner, WithLp.toLp_ofLp, Matrix.toLpLin_apply] using hG x.ofLp
  have hny := lower_norm (toEuclideanLin (gramian K)) hG' (WithLp.toLp 2 y)
  change w * ny ≤ ‖(WithLp.toLp 2 (gramian K *ᵥ y) : EuclideanSpace ℝ m)‖ at hny
  rw [hy] at hny
  rw [← dot_self_norm, right_inverse_energy K h z]
  apply (le_div_iff₀ hw).mpr
  exact calc
    (y ⬝ᵥ z) * w ≤ (ny * nz) * w := mul_le_mul_of_nonneg_right hup hw.le
    _ = (w * ny) * nz := by ring
    _ ≤ nz ^ 2 := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hny (show 0 ≤ nz from norm_nonneg _)

/-- Removing the orthonormal cell scale gives the exact physical amplitude row. -/
theorem cell_amplitude_exact [DecidableEq m] (length : p → ℝ) (avg : m → p → ℝ)
    (z : m → ℝ) (c : p) (hc : 0 < length c) :
    rightInverse (cellMatrix length avg) z c / Real.sqrt (length c) =
      z ⬝ᵥ ((gramian (cellMatrix length avg))⁻¹ *ᵥ fun i => avg i c) := by
  have hs := Real.sqrt_pos.2 hc
  rw [right_inverse_component]
  let G := gramian (cellMatrix length avg)
  have hscale : (fun i => cellMatrix length avg i c) = Real.sqrt (length c) • (fun i => avg i c) :=
    rfl
  change (z ⬝ᵥ (G⁻¹ *ᵥ fun i => cellMatrix length avg i c)) / √(length c) = _
  rw [hscale, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_div_cancel_left₀ _ hs.ne']

theorem cell_amplitude_bound [DecidableEq m] (length : p → ℝ) (avg : m → p → ℝ)
    (z : m → ℝ) (c : p) (hc : 0 < length c) :
    |rightInverse (cellMatrix length avg) z c / Real.sqrt (length c)| ≤
      ‖(WithLp.toLp 2 z : EuclideanSpace ℝ m)‖ *
        ‖(WithLp.toLp 2 ((gramian (cellMatrix length avg))⁻¹ *ᵥ fun i => avg i c) :
          EuclideanSpace ℝ m)‖ := by
  rw [cell_amplitude_exact length avg z c hc, dot_as_inner]
  exact abs_real_inner_le_norm _ _

theorem gramian_det_unit_of_lower_bound [DecidableEq m] (K : Matrix m p ℝ)
    (w : ℝ) (hw : 0 < w)
    (hG : ∀ x : m → ℝ, w * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (gramian K *ᵥ x)) :
    IsUnit (gramian K).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.PosDef.isUnit
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsHermitian
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact congrFun (congrFun (gramian_symmetric K) i) j
  · intro x hx
    have hnorm : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖ := by
      apply norm_pos_iff.mpr
      intro hz
      apply hx
      exact congrArg WithLp.ofLp hz
    have h := (mul_pos hw (pow_pos hnorm 2)).trans_le (hG x)
    simpa using h

/-- The correction has a preimage in the physical amplitude box. -/
theorem cell_box_reachable [DecidableEq m] (length : p → ℝ) (avg : m → p → ℝ)
    (F : EuclideanSpace ℝ p → EuclideanSpace ℝ m) (cap : p → ℝ) (C w r : ℝ)
    (hlength : ∀ c, 0 < length c) (hC : 0 ≤ C) (hw : 0 < w) (hr : 0 ≤ r)
    (hG : ∀ x : m → ℝ, w * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (gramian (cellMatrix length avg) *ᵥ x))
    (hF : ∀ a : EuclideanSpace ℝ p, ‖F a -
      WithLp.toLp 2 (cellMatrix length avg *ᵥ a.ofLp)‖ ≤ C * ‖a‖ ^ 2)
    (hcont : Continuous (fun z : EuclideanSpace ℝ m =>
      F (WithLp.toLp 2 (rightInverse (cellMatrix length avg) z.ofLp))))
    (hB : ∀ g : EuclideanSpace ℝ m → EuclideanSpace ℝ m, Continuous g →
      (∀ z, ‖z‖ ≤ r → ‖g z‖ ≤ r) → ∃ z, ‖z‖ ≤ r ∧ g z = z)
    (hcap : ∀ c, r * ‖(WithLp.toLp 2 ((gramian (cellMatrix length avg))⁻¹ *ᵥ
      fun i => avg i c) : EuclideanSpace ℝ m)‖ ≤ cap c)
    (y : EuclideanSpace ℝ m) (hy : ‖y‖ ≤ r - C * r ^ 2 / w) :
    ∃ a : EuclideanSpace ℝ p, F a = y ∧
      ∀ c, |a c / Real.sqrt (length c)| ≤ cap c := by
  let K := cellMatrix length avg
  have hdet := gramian_det_unit_of_lower_bound K w hw hG
  let R (z : EuclideanSpace ℝ m) : EuclideanSpace ℝ p := WithLp.toLp 2 (rightInverse K z.ofLp)
  have hR (z : EuclideanSpace ℝ m) : ‖R z‖ ^ 2 ≤ ‖z‖ ^ 2 / w :=
    right_inverse_norm_bound K hdet w hw hG z.ofLp
  have hFR (z : EuclideanSpace ℝ m) : ‖F (R z) - z‖ ≤ C * ‖R z‖ ^ 2 := by
    have hh := hF (R z)
    change ‖F (R z) - WithLp.toLp 2 (K *ᵥ rightInverse K z.ofLp)‖ ≤ C * ‖R z‖ ^ 2 at hh
    rwa [cell_right_inverse K hdet, WithLp.toLp_ofLp] at hh
  obtain ⟨z, hz, hreach⟩ := reachable_of_ball_fixed_point F R C w r hC hw hr hR hFR hB hcont y hy
  refine ⟨R z, hreach, fun c => ?_⟩
  exact (cell_amplitude_bound length avg z.ofLp c (hlength c)).trans
    ((mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (hcap c))

end QuantumOutputControl

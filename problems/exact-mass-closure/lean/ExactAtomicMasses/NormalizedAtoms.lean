import OrderConvexMasses.DensityTransport
import Mathlib.Analysis.Convex.Combination

/-! # The actual rank-one atoms of the normalized lifted moment sets -/

open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder

namespace ExactAtomicMasses

open OrderConvexMasses

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

abbrev MatrixMass := Matrix n n ℂ

/-- The usual complex Euclidean unit vectors, written by their coordinates. -/
def IsUnitVector (u : n → ℂ) : Prop := (∑ i, ‖u i‖ ^ 2) = 1

omit [Nonempty n] in
theorem trace_outer (u : n → ℂ) : pair (1 : MatrixMass (n := n)) (outer u) =
    ∑ i, ‖u i‖ ^ 2 := by
  simp only [pair, one_mul, trace, outer, diag_apply, vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.sq_norm]

omit [DecidableEq n] in
private theorem unitVector_nonempty : ∃ u : n → ℂ, IsUnitVector u := by
  classical
  let i : n := Classical.choice ‹Nonempty n›
  refine ⟨Pi.single i 1, ?_⟩
  unfold IsUnitVector
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype n] [DecidableEq n] [Nonempty n] in
private theorem outer_smul (r : ℝ) (u : n → ℂ) :
    outer (r • u) = r ^ 2 • outer u := by
  ext i j
  simp only [outer, vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, Pi.star_apply,
    star_smul, star_trivial, Complex.real_smul, Complex.ofReal_pow]
  ring

omit [DecidableEq n] in
theorem exists_unit_outer (v : n → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ u : n → ℂ, IsUnitVector u ∧ outer v = r • outer u := by
  by_cases h : v = 0
  · obtain ⟨u, hu⟩ := unitVector_nonempty (n := n)
    exact ⟨0, le_rfl, u, hu, by simp [h, outer]⟩
  have hi : ∃ i, v i ≠ 0 := by
    by_contra! h0
    exact h (funext h0)
  obtain ⟨i, hi⟩ := hi
  let m := ∑ j, ‖v j‖ ^ 2
  have hm : 0 < m := (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))
  let r := Real.sqrt m
  have hr : 0 < r := Real.sqrt_pos.mpr hm
  let u : n → ℂ := r⁻¹ • v
  have hu : IsUnitVector u := by
    change (∑ j, ‖r⁻¹ • v j‖ ^ 2) = 1
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), mul_pow]
    rw [← Finset.mul_sum, show (∑ j, ‖v j‖ ^ 2) = m from rfl, ← Real.sq_sqrt hm.le,
      ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  have hv : r • u = v := by simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
  refine ⟨r ^ 2, sq_nonneg r, u, hu, ?_⟩
  rw [← outer_smul, hv]

omit [Nonempty n] in
theorem positive_test_lower_bound {e A : MatrixMass (n := n)} {ε : ℝ}
    (he : ε • (1 : MatrixMass (n := n)) ≤ e) (hA : A.PosSemidef) :
    ε * pair (1 : MatrixMass (n := n)) A ≤ pair e A := by
  have hd := pair_nonneg_of_nonneg (Matrix.le_iff.mp he) hA
  rw [pair, sub_mul, trace_sub, Complex.sub_re, ← pair] at hd
  simp only [smul_mul_assoc, one_mul, trace_smul, Complex.smul_re, smul_eq_mul] at hd
  exact sub_nonneg.mp (by simpa only [pair, one_mul] using hd)

omit [Nonempty n] in
/-- A uniformly positive normalization test strictly charges every unit rank-one atom. -/
theorem pair_outer_positive {e : MatrixMass (n := n)} {ε : ℝ} (hε : 0 < ε)
    (he : ε • (1 : MatrixMass (n := n)) ≤ e) {u : n → ℂ} (hu : IsUnitVector u) :
    0 < pair e (outer u) := by
  have h := positive_test_lower_bound (A := outer u) he (posSemidef_vecMulVec_self_star u)
  rw [trace_outer, hu, mul_one] at h
  exact hε.trans_le h

variable {J : Type*}

/-- Moment coordinates and the full marked mass are recorded by the same linear map. -/
noncomputable def liftedValue (H : J → MatrixMass (n := n)) (marked : Bool) :
    MatrixMass (n := n) →ₗ[ℝ] ((J → ℝ) × MatrixMass (n := n)) where
  toFun A := (fun j => pair (H j) A, if marked then A else 0)
  map_add' A B := by
    apply Prod.ext
    · funext j
      exact pair_add _ _ _
    · cases marked <;> simp
  map_smul' r A := by
    apply Prod.ext
    · funext j
      exact pair_smul _ _ _
    · cases marked <;> simp

/-- The original normalization by the positive test, for either a whole matrix or a rank-one
matrix at the same site. -/
noncomputable def normalLift (e : MatrixMass (n := n)) (H : J → MatrixMass (n := n))
    (marked : Bool) (A : MatrixMass (n := n)) : (J → ℝ) × MatrixMass (n := n) :=
  (pair e A)⁻¹ • liftedValue H marked A

omit [DecidableEq n] [Nonempty n] in
theorem sum_pair (e : MatrixMass (n := n)) {m : ℕ} (A : Fin m → MatrixMass (n := n)) :
    pair e (∑ j, A j) = ∑ j, pair e (A j) := by
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, OrderConvexMasses.pair_add, ih]

/-- A PSD matrix of positive normalization value yields a convex combination of normalized
unit rank-one atoms, with the marked matrix component carried along exactly. -/
theorem normalLift_mem_localAtomHull {e A : MatrixMass (n := n)}
    (H : J → MatrixMass (n := n)) (marked : Bool) {ε : ℝ} (hε : 0 < ε)
    (he : ε • (1 : MatrixMass (n := n)) ≤ e) (hA : A.PosSemidef) (hc : 0 < pair e A) :
    normalLift e H marked A ∈ convexHull ℝ
      ((fun u => normalLift e H marked (outer u)) '' {u | IsUnitVector u}) := by
  classical
  obtain ⟨m, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hA
  choose w hw u hu houter using fun k => exists_unit_outer (v k)
  have hrep : A = ∑ k, w k • outer (u k) := by
    change A = ∑ k, outer (v k) at hv
    simpa only [houter] using hv
  let c := pair e A
  let g (k : Fin m) := pair e (outer (u k))
  have hpos (k : Fin m) : 0 < g k := pair_outer_positive hε he (hu k)
  let θ (k : Fin m) := c⁻¹ * (w k * g k)
  have hθ (k : Fin m) : 0 ≤ θ k :=
    mul_nonneg (inv_nonneg.mpr hc.le) (mul_nonneg (hw k) (hpos k).le)
  have hsum : (∑ k, θ k) = 1 := by
    have ht : ∑ k, w k * g k = c := by
      dsimp [g, c]
      rw [hrep, sum_pair]
      simp only [pair_smul]
    rw [show (∑ k, θ k) = ∑ k, c⁻¹ * (w k * g k) from rfl,
      ← Finset.mul_sum, ht, inv_mul_cancel₀ hc.ne']
  let S := (fun u => normalLift e H marked (outer u)) '' {u | IsUnitVector u}
  have hmem : (∑ k, θ k • normalLift e H marked (outer (u k))) ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).sum_mem (fun i _ => hθ i) hsum
      (fun i _ => subset_convexHull ℝ S ⟨u i, hu i, rfl⟩)
  have hx : (∑ k, θ k • normalLift e H marked (outer (u k))) = normalLift e H marked A := by
    change _ = c⁻¹ • liftedValue H marked A
    rw [hrep, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (c⁻¹ * (w k * g k)) • (g k)⁻¹ • liftedValue H marked (outer (u k)) = _
    rw [map_smul, smul_smul, smul_smul, mul_assoc c⁻¹, mul_assoc (w k),
      mul_inv_cancel₀ (hpos k).ne', mul_one]
  exact hx ▸ hmem

end ExactAtomicMasses

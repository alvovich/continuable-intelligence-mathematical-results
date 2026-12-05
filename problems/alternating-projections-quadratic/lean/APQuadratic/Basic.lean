import APQuadratic.Statement
import APQuadratic.Poly

/-!
# The classes of sets and nearest points

Sets defined by convex quadratic functions or by convex polynomials of degree at most `d` are
solution sets of finitely many inequalities `f ≤ 0` with functions as in `IsCP` (`IsCPSet`); such
sets are closed and convex.
-/

set_option autoImplicit false

namespace APQuadratic

open Finset
open scoped InnerProductSpace Polynomial

/-- The solution set of finitely many inequalities `f ≤ 0` with convex functions that are
polynomials of degree at most `d` on lines. -/
def IsCPSet (d : ℕ) {n : ℕ} (S : Set (E n)) : Prop :=
  ∃ (m : ℕ) (f : Fin m → E n → ℝ), (∀ j, IsCP d (f j)) ∧ S = {x : E n | ∀ j, f j x ≤ 0}

theorem IsCPSet.even {d n : ℕ} (hd : 2 ≤ d) {S : Set (E n)} (hS : IsCPSet d S) :
    IsCPSet (2 * (d / 2)) S := by
  obtain ⟨m, f, hf, hSf⟩ := hS
  exact ⟨m, f, fun j => (hf j).even hd, hSf⟩

/-- Sets defined by convex quadratic functions. -/
theorem IsConvexQuadraticSet.isCPSet {n : ℕ} {S : Set (E n)} (hS : IsConvexQuadraticSet S) :
    IsCPSet 2 S := by
  obtain ⟨m, Q, c, d, hQ, rfl⟩ := hS
  refine ⟨m, fun j x => (∑ i, ∑ i', x i * Q j i i' * x i') + (∑ i, c j i * x i) + d j,
    fun j => ⟨?_, ?_, ?_⟩, rfl⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h := (hQ j).dotProduct_mulVec_nonneg ((x - y : E n) : Fin n → ℝ)
    have e : star ((x - y : E n) : Fin n → ℝ) ⬝ᵥ (Q j).mulVec ((x - y : E n) : Fin n → ℝ) =
        ∑ i, ∑ i', (x i - y i) * Q j i i' * (x i' - y i') := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, mul_sum, mul_assoc,
        PiLp.sub_apply]
    rw [e] at h
    have hab' : b = 1 - a := by linarith
    subst hab'
    have hquad : a * (∑ i, ∑ i', x i * Q j i i' * x i') +
        (1 - a) * (∑ i, ∑ i', y i * Q j i i' * y i') -
        ∑ i, ∑ i', (a * x i + (1 - a) * y i) * Q j i i' * (a * x i' + (1 - a) * y i') =
        a * (1 - a) * ∑ i, ∑ i', (x i - y i) * Q j i i' * (x i' - y i') := by
      simp only [mul_sum]
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i' _ => ?_
      ring
    have hlin : ∑ i, c j i * (a * x i + (1 - a) * y i) =
        a * ∑ i, c j i * x i + (1 - a) * ∑ i, c j i * y i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hlin]
    have hnn := mul_nonneg (mul_nonneg ha hb) h
    linarith
  · fun_prop
  · intro u v
    set q₂ := ∑ i, ∑ i', v i * Q j i i' * v i' with hq₂
    set q₁ := (∑ i, ∑ i', (u i * Q j i i' * v i' + v i * Q j i i' * u i')) + ∑ i, c j i * v i
      with hq₁
    set q₀ := (∑ i, ∑ i', u i * Q j i i' * u i') + (∑ i, c j i * u i) + d j with hq₀
    refine ⟨Polynomial.C q₂ * Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀,
      Polynomial.natDegree_quadratic_le, fun t => ?_⟩
    have hquad : ∑ i, ∑ i', (u i + t * v i) * Q j i i' * (u i' + t * v i') =
        (∑ i, ∑ i', u i * Q j i i' * u i') +
        t * (∑ i, ∑ i', (u i * Q j i i' * v i' + v i * Q j i i' * u i')) + t ^ 2 * q₂ := by
      rw [hq₂]
      simp only [mul_sum]
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i' _ => ?_
      ring
    have hlin : ∑ i, c j i * (u i + t * v i) = (∑ i, c j i * u i) + t * ∑ i, c j i * v i := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hquad, hlin, hq₁, hq₀]
    ring

/-- Convex polynomials of degree at most `d`. -/
theorem isCP_eval {d n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hdeg : p.totalDegree ≤ d)
    (hconv : ConvexOn ℝ Set.univ fun x : E n => MvPolynomial.eval (fun i => x i) p) :
    IsCP d fun x : E n => MvPolynomial.eval (fun i => x i) p := by
  refine ⟨hconv, ?_, ?_⟩
  · have e : (fun x : E n => MvPolynomial.eval (fun i => x i) p) =
        fun x : E n => ∑ e ∈ p.support, p.coeff e * ∏ i, x i ^ e i :=
      funext fun x => MvPolynomial.eval_eq' _ _
    rw [e]
    refine ContDiff.sum fun e _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
    fun_prop
  · intro u v
    set g : Fin n → ℝ[X] := fun i => Polynomial.C (v i) * Polynomial.X + Polynomial.C (u i) with hg
    refine ⟨MvPolynomial.aeval g p, ?_, fun t => ?_⟩
    · have h := MvPolynomial.aeval_natDegree_le p hdeg g (n := 1)
        fun i => Polynomial.natDegree_linear_le
      rwa [mul_one] at h
    · have h := MvPolynomial.map_aeval g (Polynomial.evalRingHom t) p
      rw [Polynomial.coe_evalRingHom] at h
      rw [h]
      have e1 : (Polynomial.evalRingHom t).comp (algebraMap ℝ ℝ[X]) = RingHom.id ℝ := by
        ext x
        simp
      have e2 : (fun i => Polynomial.eval t (g i)) = fun i => (u + t • v) i := by
        funext i
        simp only [hg, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [e1, e2]
      rfl

/-- Sets defined by convex polynomials. -/
theorem IsConvexPolynomialSet.isCPSet {d n : ℕ} {S : Set (E n)} (hS : IsConvexPolynomialSet d S) :
    IsCPSet d S := by
  obtain ⟨m, p, hdeg, hconv, rfl⟩ := hS
  exact ⟨m, fun j x => MvPolynomial.eval (fun i => x i) (p j),
    fun j => isCP_eval (p j) (hdeg j) (hconv j), rfl⟩

/-- Sets of this kind are convex. -/
theorem IsCPSet.convex {d n : ℕ} {S : Set (E n)} (hS : IsCPSet d S) : Convex ℝ S := by
  obtain ⟨m, f, hf, rfl⟩ := hS
  intro x hx y hy s t hs ht hst
  rw [Set.mem_ofPred_eq] at hx hy ⊢
  intro j
  have h := (hf j).le_combo x y hs ht hst
  have h1 := mul_nonpos_of_nonneg_of_nonpos hs (hx j)
  have h2 := mul_nonpos_of_nonneg_of_nonpos ht (hy j)
  linarith

/-- Sets of this kind are closed. -/
theorem IsCPSet.isClosed {d n : ℕ} {S : Set (E n)} (hS : IsCPSet d S) : IsClosed S := by
  obtain ⟨m, f, hf, rfl⟩ := hS
  have e : {x : E n | ∀ j, f j x ≤ 0} = ⋂ j, {x : E n | f j x ≤ 0} := by
    ext x; simp
  rw [e]
  exact isClosed_iInter fun j => isClosed_le (hf j).2.1.continuous continuous_const

/-- The variational inequality of a nearest point of a convex set. -/
theorem IsNearest.inner_le {n : ℕ} {S : Set (E n)} (hS : Convex ℝ S) {x y z : E n}
    (h : IsNearest S x y) (hz : z ∈ S) : ⟪x - y, z - y⟫_ℝ ≤ 0 := by
  by_contra hcon
  push Not at hcon
  set p := ⟪x - y, z - y⟫_ℝ with hp
  set q := ‖z - y‖ ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  set t := min 1 (p / (q + 1)) with ht
  have ht0 : 0 < t := by
    have : 0 < p / (q + 1) := by positivity
    exact lt_min one_pos this
  have ht1 : t ≤ 1 := min_le_left _ _
  have htp : t * (q + 1) ≤ p := by
    have := min_le_right 1 (p / (q + 1))
    rw [← ht, le_div_iff₀ (by positivity)] at this
    exact this
  have hmem : (1 - t) • y + t • z ∈ S := hS h.1 hz (by linarith) ht0.le (by ring)
  have h1 := h.2 _ hmem
  have e : x - ((1 - t) • y + t • z) = (x - y) - t • (z - y) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  have h2 : ‖x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - 2 * (t * p) + t ^ 2 * q := by
    calc ‖x - y‖ ^ 2 ≤ ‖x - ((1 - t) • y + t • z)‖ ^ 2 := by gcongr
      _ = ‖x - y‖ ^ 2 - 2 * (t * p) + t ^ 2 * q := by
        rw [e, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs]
  nlinarith

/-- A projection moves towards every point of the set. -/
theorem IsNearest.fejer {n : ℕ} {S : Set (E n)} (hS : Convex ℝ S) {x y z : E n}
    (h : IsNearest S x y) (hz : z ∈ S) : ‖y - z‖ ^ 2 + ‖x - y‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  have h1 := h.inner_le hS hz
  have e : x - z = (x - y) - (z - y) := by abel
  rw [e, norm_sub_sq_real (x - y) (z - y), norm_sub_rev y z]
  linarith

/-- Nearest points of a convex set are unique. -/
theorem IsNearest.unique {n : ℕ} {S : Set (E n)} (hS : Convex ℝ S) {x y y' : E n}
    (h : IsNearest S x y) (h' : IsNearest S x y') : y = y' := by
  have h1 := h.inner_le hS h'.1
  have h2 := h'.inner_le hS h.1
  have e : ⟪x - y, y' - y⟫_ℝ + ⟪x - y', y - y'⟫_ℝ = ‖y' - y‖ ^ 2 := by
    have e1 : y - y' = -(y' - y) := by abel
    rw [e1, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
    have e2 : x - y - (x - y') = y' - y := by abel
    rw [e2, real_inner_self_eq_norm_sq]
  have h3 : ‖y' - y‖ ^ 2 ≤ 0 := by linarith
  have h4 : ‖y' - y‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (by positivity))
  exact (sub_eq_zero.1 (norm_eq_zero.1 h4)).symm

end APQuadratic

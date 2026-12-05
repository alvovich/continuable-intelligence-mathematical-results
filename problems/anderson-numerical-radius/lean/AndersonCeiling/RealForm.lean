import AndersonCeiling.Fourier

/-!
# The real form of the Fourier inequality

`Contr A` is the inequality for pairs of finitely supported real sequences; it holds for
`A = w(W)⁻¹ W` and for every other operator `c W` with `|c| w(W) ≤ 1`.
-/

set_option autoImplicit false

namespace AndersonCeiling

open Finset
open scoped InnerProductSpace ComplexConjugate

/-- The inequality `(B(u,u) + B(v,v))² + (B(u,v) - B(v,u))² ≤ (|u|² + |v|²)²` for finitely supported
sequences, `B(u,v) = ∑ ⟨u_{t+1}, A v_t⟩`. -/
def Contr {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →L[ℝ] V) : Prop :=
  ∀ (L : ℕ) (u v : ℕ → V), (∀ t, L ≤ t → u t = 0) → (∀ t, L ≤ t → v t = 0) →
    (∑ t ∈ range L, (⟪u (t + 1), A (u t)⟫_ℝ + ⟪v (t + 1), A (v t)⟫_ℝ)) ^ 2 +
      (∑ t ∈ range L, (⟪u (t + 1), A (v t)⟫_ℝ - ⟪v (t + 1), A (u t)⟫_ℝ)) ^ 2 ≤
    (∑ t ∈ range L, (‖u t‖ ^ 2 + ‖v t‖ ^ 2)) ^ 2

variable {n : ℕ}

/-- The vector `u + i v`. -/
noncomputable def toComplex (u v : E n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => (u i : ℂ) + Complex.I * (v i : ℂ)

theorem toComplex_apply (u v : E n) (i : Fin n) :
    toComplex u v i = (u i : ℂ) + Complex.I * (v i : ℂ) := rfl

theorem toComplex_zero : toComplex (0 : E n) 0 = 0 := by
  ext i
  simp [toComplex_apply]

theorem inner_eq_sum (u v : E n) : ⟪u, v⟫_ℝ = ∑ i, u i * v i := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem inner_toComplex (u v u' v' : E n) :
    ⟪toComplex u v, toComplex u' v'⟫_ℂ =
      ((⟪u, u'⟫_ℝ + ⟪v, v'⟫_ℝ : ℝ) : ℂ) + Complex.I * ((⟪u, v'⟫_ℝ - ⟪v, u'⟫_ℝ : ℝ) : ℂ) := by
  rw [PiLp.inner_apply]
  simp only [toComplex_apply, inner_eq_sum]
  push_cast
  rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination (-(v i : ℂ) * (v' i : ℂ)) * Complex.I_sq

theorem norm_toComplex_sq (u v : E n) : ‖toComplex u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have h := inner_toComplex u v u v
  rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm] at h
  rw [sub_self] at h
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at h
  have h' : ((‖toComplex u v‖ ^ 2 : ℝ) : ℂ) = ((‖u‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h]; push_cast; rfl
  exact Complex.ofReal_injective h'

theorem realOp_apply (W : Matrix (Fin n) (Fin n) ℝ) (u : E n) (i : Fin n) :
    realOp W u i = ∑ j, W i j * u j := by
  simp [realOp, Matrix.mulVec, dotProduct]

theorem complexOp_apply (W : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    complexOp W z i = ∑ j, (W i j : ℂ) * z j := by
  simp [complexOp, Matrix.mulVec, dotProduct]

theorem complexOp_toComplex (W : Matrix (Fin n) (Fin n) ℝ) (u v : E n) :
    complexOp W (toComplex u v) = toComplex (realOp W u) (realOp W v) := by
  ext i
  rw [complexOp_apply, toComplex_apply, realOp_apply, realOp_apply]
  simp only [toComplex_apply]
  push_cast
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

/-! ### The numerical radius -/

theorem bddAbove_numericalRadius (W : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {t : ℝ | ∃ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 ∧ t = ‖⟪z, complexOp W z⟫_ℂ‖} := by
  refine ⟨‖complexOp W‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  calc ‖⟪z, complexOp W z⟫_ℂ‖ ≤ ‖z‖ * ‖complexOp W z‖ := norm_inner_le_norm _ _
    _ ≤ ‖z‖ * (‖complexOp W‖ * ‖z‖) := by gcongr; exact (complexOp W).le_opNorm z
    _ = ‖complexOp W‖ := by rw [hz]; ring

theorem numericalRadius_nonneg (W : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ numericalRadius W := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  exact norm_nonneg _

theorem norm_inner_complexOp_le (W : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    ‖⟪z, complexOp W z⟫_ℂ‖ ≤ numericalRadius W * ‖z‖ ^ 2 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz
  set c : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) with hc
  have h1 : ‖c • z‖ = 1 := by
    rw [norm_smul, hc, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hz'.ne']
  have h2 : ‖⟪c • z, complexOp W (c • z)⟫_ℂ‖ ≤ numericalRadius W :=
    le_csSup (bddAbove_numericalRadius W) ⟨c • z, h1, rfl⟩
  rw [map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hc,
    Complex.norm_real, norm_inv, norm_norm] at h2
  have h3 : ‖⟪z, complexOp W z⟫_ℂ‖ =
      (‖z‖⁻¹ * (‖z‖⁻¹ * ‖⟪z, complexOp W z⟫_ℂ‖)) * ‖z‖ ^ 2 := by
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The inequality for `c W`, `0 ≤ c`, `c w(W) ≤ 1`. -/
theorem contr_smul_realOp (W : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hcw : c * numericalRadius W ≤ 1) : Contr (c • realOp W) := by
  intro L u v hu hv
  set x : ℕ → EuclideanSpace ℂ (Fin n) := fun t => toComplex (u t) (v t) with hx
  have hx0 : ∀ t, L ≤ t → x t = 0 := fun t ht => by
    simp only [hx, hu t ht, hv t ht, toComplex_zero]
  have hT : ∀ z, ‖⟪z, ((c : ℂ) • complexOp W) z⟫_ℂ‖ ≤ 1 * ‖z‖ ^ 2 := fun z => by
    rw [smul_apply, inner_smul_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc]
    calc c * ‖⟪z, complexOp W z⟫_ℂ‖ ≤ c * (numericalRadius W * ‖z‖ ^ 2) := by
          gcongr; exact norm_inner_complexOp_le W z
      _ = (c * numericalRadius W) * ‖z‖ ^ 2 := by ring
      _ ≤ 1 * ‖z‖ ^ 2 := by gcongr
  have h := norm_sum_inner_succ_le ((c : ℂ) • complexOp W) hT L x hx0
  have h1 : ∀ t, ⟪x (t + 1), ((c : ℂ) • complexOp W) (x t)⟫_ℂ =
      ((⟪u (t + 1), (c • realOp W) (u t)⟫_ℝ + ⟪v (t + 1), (c • realOp W) (v t)⟫_ℝ : ℝ) : ℂ) +
      Complex.I *
        ((⟪u (t + 1), (c • realOp W) (v t)⟫_ℝ - ⟪v (t + 1), (c • realOp W) (u t)⟫_ℝ : ℝ) : ℂ) := by
    intro t
    simp only [hx]
    rw [smul_apply, complexOp_toComplex, inner_smul_right, inner_toComplex]
    simp only [smul_apply, inner_smul_right]
    push_cast
    ring
  rw [sum_congr rfl fun t _ => h1 t] at h
  simp only [hx, norm_toComplex_sq, one_mul] at h
  rw [sum_add_distrib, ← mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum] at h
  set P : ℝ := ∑ t ∈ range L,
    (⟪u (t + 1), (c • realOp W) (u t)⟫_ℝ + ⟪v (t + 1), (c • realOp W) (v t)⟫_ℝ)
  set R : ℝ := ∑ t ∈ range L,
    (⟪u (t + 1), (c • realOp W) (v t)⟫_ℝ - ⟪v (t + 1), (c • realOp W) (u t)⟫_ℝ)
  have h2 : ‖(P : ℂ) + Complex.I * (R : ℂ)‖ ^ 2 = P ^ 2 + R ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.normSq_add_mul_I]
  rw [← h2]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end AndersonCeiling

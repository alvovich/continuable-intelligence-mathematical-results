import Isoholonomic.Frames.DimensionPenalty
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! # The isoholonomic bound, the unit-interval logarithm of a gate, and the dimension threshold

Spectral facts that translate Sönnerborn's quantities (arXiv 2404.05844v2) into the prescribed
connection `P`:

* `isoBoundSq Γ` is the source's bound `L(Γ)² = Σ |θ_j| (2π - |θ_j|)` (its eq. 1), the sum taken
  over the roots of the characteristic polynomial with multiplicity, `θ_j` the principal
  arguments;
* `spectralLog Γ` is a Hermitian logarithm with spectrum in `[0, 1)`, built by the continuous
  functional calculus from an explicit angle function, so that `exp (-(2πi) • P) = Γ` for every
  unitary `Γ` (the principal-branch logarithm of Mathlib is not used, since it fails at `-1`);
* `isoBoundSq_eq`: for every logarithm `P` with spectrum in `[0, 1]`,
  `isoBoundSq Γ = 4π² tr (P - P²)`, the energy floor;
* `sigma_pos_iff_of_log`: the excluded eigenvalue `σ` is positive exactly when
  `N < n + rank (1 - Γ)`, the source's threshold `2n - k` (`k` the number of unit eigenvalues). -/

namespace Isoholonomic.Frames.IsoholonomicSpectrum

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The source's squared isoholonomic bound (arXiv 2404.05844v2, eq. 1), with multiplicity. -/
def isoBoundSq (Γ : Matrix κ κ ℂ) : ℝ :=
  (Γ.charpoly.roots.map fun z => |Complex.arg z| * (2 * Real.pi - |Complex.arg z|)).sum

/-- The angle in `[0, 1)` of a unit complex number, read clockwise in turns. -/
def spectralAngle (z : ℂ) : ℂ := ((Int.fract (-(Complex.arg z) / (2 * Real.pi)) : ℝ) : ℂ)

/-- The unit-interval logarithm of a gate, by the continuous functional calculus. -/
def spectralLog (Γ : Matrix κ κ ℂ) : Matrix κ κ ℂ := cfc spectralAngle Γ

/-- `P` is a logarithm of `Γ` with spectrum in the closed unit interval. -/
def IsUnitLog (P Γ : Matrix κ κ ℂ) : Prop :=
  P.PosSemidef ∧ (1 - P).PosSemidef ∧
    NormedSpace.exp ((-(2 * Real.pi * Complex.I) : ℂ) • P) = Γ

/-! ### Diagonalization of a Hermitian logarithm -/

section Diagonal

variable {P : Matrix κ κ ℂ} (hP : P.IsHermitian)

/-- The eigenvector unitary of a Hermitian matrix as a unit. -/
def eigenUnit : (Matrix κ κ ℂ)ˣ :=
  ⟨(hP.eigenvectorUnitary : Matrix κ κ ℂ), star (hP.eigenvectorUnitary : Matrix κ κ ℂ),
    Unitary.mul_star_self_of_mem hP.eigenvectorUnitary.2,
    Unitary.star_mul_self_of_mem hP.eigenvectorUnitary.2⟩

theorem eigenUnit_conj (M : Matrix κ κ ℂ) :
    (eigenUnit hP : Matrix κ κ ℂ) * M * ((eigenUnit hP)⁻¹ : (Matrix κ κ ℂ)ˣ) =
      (hP.eigenvectorUnitary : Matrix κ κ ℂ) * M * star (hP.eigenvectorUnitary : Matrix κ κ ℂ) :=
  rfl

/-- The spectral theorem in unit form. -/
theorem eq_conj_diagonal :
    P = (eigenUnit hP : Matrix κ κ ℂ) * diagonal (fun j => (hP.eigenvalues j : ℂ)) *
      ((eigenUnit hP)⁻¹ : (Matrix κ κ ℂ)ˣ) := by
  rw [eigenUnit_conj]
  conv_lhs => rw [hP.spectral_theorem]
  rfl

/-- Conjugation by a unit preserves traces. -/
theorem trace_units_conj (u : (Matrix κ κ ℂ)ˣ) (M : Matrix κ κ ℂ) :
    ((u : Matrix κ κ ℂ) * M * ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ)).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Conjugation by a unit preserves ranks. -/
theorem rank_units_conj (u : (Matrix κ κ ℂ)ˣ) (M : Matrix κ κ ℂ) :
    ((u : Matrix κ κ ℂ) * M * ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ)).rank = M.rank := by
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnits_det_units u⁻¹),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnits_det_units u)]

theorem smul_conj_diagonal (c : ℂ) :
    c • P = (eigenUnit hP : Matrix κ κ ℂ) * diagonal (fun j => c * (hP.eigenvalues j : ℂ)) *
      ((eigenUnit hP)⁻¹ : (Matrix κ κ ℂ)ˣ) := by
  conv_lhs => rw [eq_conj_diagonal hP]
  rw [show (fun j => c * (hP.eigenvalues j : ℂ)) = c • fun j => (hP.eigenvalues j : ℂ) from rfl,
    Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The exponential of a multiple of a Hermitian matrix in its eigenbasis. -/
theorem exp_smul_conj_diagonal (c : ℂ) :
    NormedSpace.exp (c • P) = (eigenUnit hP : Matrix κ κ ℂ) *
      diagonal (fun j => Complex.exp (c * (hP.eigenvalues j : ℂ))) *
        ((eigenUnit hP)⁻¹ : (Matrix κ κ ℂ)ˣ) := by
  rw [smul_conj_diagonal hP c, Matrix.exp_units_conj, Matrix.exp_diagonal]
  congr 3
  funext j
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

theorem sub_mul_self_conj_diagonal :
    P - P * P = (eigenUnit hP : Matrix κ κ ℂ) *
      diagonal (fun j => (hP.eigenvalues j : ℂ) - (hP.eigenvalues j : ℂ) ^ 2) *
        ((eigenUnit hP)⁻¹ : (Matrix κ κ ℂ)ˣ) := by
  set u := eigenUnit hP
  set D := diagonal (fun j => (hP.eigenvalues j : ℂ))
  have hD : P = (u : Matrix κ κ ℂ) * D * ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) :=
    eq_conj_diagonal hP
  have hsq : diagonal (fun j => (hP.eigenvalues j : ℂ) - (hP.eigenvalues j : ℂ) ^ 2) =
      D - D * D := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
    congr 1; funext j; ring
  rw [hsq, hD]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ)) (u : Matrix κ κ ℂ),
    Units.inv_mul, Matrix.one_mul]

/-- The eigenvalues of a logarithm with `0 ≤ P ≤ 1` lie in the unit interval. -/
theorem eigenvalues_mem_unit (hP0 : P.PosSemidef) (hP1 : (1 - P).PosSemidef) (j : κ) :
    0 ≤ hP.eigenvalues j ∧ hP.eigenvalues j ≤ 1 := by
  refine ⟨hP0.eigenvalues_nonneg j, ?_⟩
  set u := eigenUnit hP
  have hc := hP1.conjTranspose_mul_mul_same (u : Matrix κ κ ℂ)
  set D := diagonal (fun j => (hP.eigenvalues j : ℂ))
  have hD : P = (u : Matrix κ κ ℂ) * D * ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) :=
    eq_conj_diagonal hP
  have hform : (u : Matrix κ κ ℂ)ᴴ * (1 - P) * (u : Matrix κ κ ℂ) = 1 - D := by
    have hs : (u : Matrix κ κ ℂ)ᴴ = ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) := rfl
    have h : ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) *
        (1 - (u : Matrix κ κ ℂ) * D * ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ)) *
          (u : Matrix κ κ ℂ) = 1 - D := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.inv_mul,
        ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ _ (u : Matrix κ κ ℂ), Units.inv_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hs]; rwa [← hD] at h
  rw [hform] at hc
  have h := hc.diag_nonneg (i := j)
  simp only [D, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq] at h
  have h' : ((hP.eigenvalues j : ℂ)) ≤ 1 := sub_nonneg.mp h
  exact_mod_cast h'

end Diagonal

/-! ### The bound as the energy floor -/

/-- The source's summand at `exp (-(2πi) p)` is `4π² p (1 - p)` on the closed unit interval. -/
theorem angle_term {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    |Complex.arg (Complex.exp (-(2 * Real.pi * Complex.I) * p))| *
        (2 * Real.pi - |Complex.arg (Complex.exp (-(2 * Real.pi * Complex.I) * p))|) =
      4 * Real.pi ^ 2 * (p - p ^ 2) := by
  have hz : -(2 * Real.pi * Complex.I) * (p : ℂ) = ((-(2 * Real.pi * p) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hz, Complex.arg_exp_mul_I]
  have hπ := Real.pi_pos
  rcases lt_or_ge p (1 / 2) with hp | hp
  · rw [(toIocMod_eq_self _).2 ⟨by nlinarith, by nlinarith⟩, abs_of_nonpos (by nlinarith)]
    ring
  · have hshift : toIocMod Real.two_pi_pos (-Real.pi) (-(2 * Real.pi * p)) =
        2 * Real.pi * (1 - p) := by
      have h := toIocMod_add_zsmul Real.two_pi_pos (-Real.pi) (-(2 * Real.pi * p)) 1
      rw [← h, (toIocMod_eq_self _).2 ⟨by simp; nlinarith, by simp; nlinarith⟩]
      simp; ring
    rw [hshift, abs_of_nonneg (by nlinarith)]
    ring

/-- The source's bound equals the floor `4π² tr (P - P²)` for every unit logarithm. -/
theorem isoBoundSq_eq {P Γ : Matrix κ κ ℂ} (hlog : IsUnitLog P Γ) :
    isoBoundSq Γ = 4 * Real.pi ^ 2 * (P - P * P).trace.re := by
  obtain ⟨hP0, hP1, hexp⟩ := hlog
  have hP := hP0.isHermitian
  set u := eigenUnit hP
  set e : κ → ℂ := fun j => Complex.exp (-(2 * Real.pi * Complex.I) * (hP.eigenvalues j : ℂ))
  have hΓ : Γ = (u : Matrix κ κ ℂ) * diagonal e * ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) := by
    rw [← hexp, exp_smul_conj_diagonal hP]
  have hroots : Γ.charpoly.roots = Finset.univ.val.map e := by
    rw [hΓ, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal,
      Finset.prod_eq_multiset_prod,
      show Multiset.map (fun i => X - C (e i)) Finset.univ.val =
        (Finset.univ.val.map e).map (fun a => X - C a) by rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  rw [isoBoundSq, hroots, Multiset.map_map, ← Finset.sum_eq_multiset_sum,
    sub_mul_self_conj_diagonal hP, trace_units_conj, Matrix.trace_diagonal, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h0, h1⟩ := eigenvalues_mem_unit hP hP0 hP1 j
  simp only [Function.comp_apply, e]
  rw [angle_term h0 h1]
  congr 1
  simp only [Complex.sub_re, Complex.ofReal_re]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-! ### The dimension threshold -/

omit [DecidableEq κ] in
/-- The rank of a block diagonal is the sum of the block ranks. -/
theorem rank_fromBlocks_zero (A B : Matrix κ κ ℂ) :
    (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  classical
  set b := Pi.basisFun ℂ κ
  have h := LinearMap.toMatrix_prodMap b b (Matrix.toLin b b A) (Matrix.toLin b b B)
  rw [LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin] at h
  rw [← h, Matrix.rank_eq_finrank_range_toLin _ (b.prod b) (b.prod b), Matrix.toLin_toMatrix,
    LinearMap.range_prodMap, Matrix.rank_eq_finrank_range_toLin A b b,
    Matrix.rank_eq_finrank_range_toLin B b b]
  set p := LinearMap.range (Matrix.toLin b b A)
  set q := LinearMap.range (Matrix.toLin b b B)
  let eq : p.prod q ≃ₗ[ℂ] p × q :=
    { toFun := fun x => (⟨x.1.1, (Submodule.mem_prod.1 x.2).1⟩,
        ⟨x.1.2, (Submodule.mem_prod.1 x.2).2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), Submodule.mem_prod.2 ⟨y.1.2, y.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eq.finrank_eq, Module.finrank_prod]

/-- For an antitone nonnegative sequence, positivity at `k` is `k` below the support count. -/
theorem antitone_pos_iff {d : ℕ} (f : Fin d → ℝ) (hf : Antitone f) (h0 : ∀ j, 0 ≤ f j)
    (k : Fin d) : 0 < f k ↔ (k : ℕ) < Fintype.card {j // f j ≠ 0} := by
  rw [Fintype.card_subtype]
  constructor
  · intro hk
    have hsub : Finset.Iic k ⊆ Finset.univ.filter fun j => f j ≠ 0 := by
      intro j hj
      simp only [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (lt_of_lt_of_le hk (hf hj)).ne'
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hk
    by_contra hneg
    have hz : f k = 0 := le_antisymm (not_lt.1 hneg) (h0 k)
    have hsub : (Finset.univ.filter fun j => f j ≠ 0) ⊆ Finset.Iio k := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Iio]
      by_contra hjk
      exact hj (le_antisymm (hz ▸ hf (not_lt.1 hjk)) (h0 j))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-- The excluded eigenvalue of a positive matrix is positive exactly below its rank. -/
theorem excluded_pos_iff {m : Type*} [Fintype m] [DecidableEq m] (D : Matrix m m ℂ)
    (hD : D.PosSemidef) (k : ℕ) :
    0 < MatrixRankShortage.excludedEigenvalue D hD.isHermitian k ↔ k < D.rank := by
  have hH := hD.isHermitian
  set e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm
  have hrank : D.rank = Fintype.card {j // hH.eigenvalues₀ j ≠ 0} := by
    rw [hH.rank_eq_card_non_zero_eigs]
    exact Fintype.card_congr (e.subtypeEquiv fun i => Iff.rfl)
  have hnn : ∀ j, 0 ≤ hH.eigenvalues₀ j := by
    intro j
    have h := hD.eigenvalues_nonneg (e.symm j)
    simpa [Matrix.IsHermitian.eigenvalues, e] using h
  unfold MatrixRankShortage.excludedEigenvalue
  split_ifs with hk
  · rw [hrank]
    exact antitone_pos_iff _ hH.eigenvalues₀_antitone hnn ⟨k, hk⟩
  · simp only [lt_self_iff_false, false_iff, not_lt]
    exact le_trans (Matrix.rank_le_card_width D) (not_lt.1 hk)

/-- Integer points of the clockwise unit circle: `exp (-(2πi) p) = 1` on `[0, 1]` exactly at
the end points. -/
theorem defect_iff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (p : ℂ) - (p : ℂ) ^ 2 ≠ 0 ↔ 1 - Complex.exp (-(2 * Real.pi * Complex.I) * p) ≠ 0 := by
  simp only [ne_eq, not_iff_not, sub_eq_zero]
  rw [eq_comm (a := (1 : ℂ)), Complex.exp_eq_one_iff]
  constructor
  · intro h
    have hr' : p = p ^ 2 := by exact_mod_cast h
    have hr : p - p ^ 2 = 0 := by linarith
    have hm : p * (1 - p) = 0 := by linear_combination hr
    rcases mul_eq_zero.1 hm with hp | hp
    · exact ⟨0, by simp [hp]⟩
    · have hp1 : p = 1 := by linarith
      exact ⟨-1, by simp [hp1]⟩
  · rintro ⟨n, hn⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hp : (p : ℂ) = -n := by
      have : (-(p : ℂ) - n) * (2 * Real.pi * Complex.I) = 0 := by linear_combination hn
      rcases mul_eq_zero.1 this with h | h
      · linear_combination -h
      · exact absurd h h2
    have hpr : p = -(n : ℝ) := by exact_mod_cast hp
    have hn0 : n ≤ 0 := by
      have : (n : ℝ) ≤ 0 := by linarith
      exact_mod_cast this
    have hn1 : -1 ≤ n := by
      have : (-1 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hcases : n = 0 ∨ n = -1 := by omega
    rcases hcases with rfl | rfl
    · simp at hpr; simp [hpr]
    · simp at hpr; simp [hpr]

/-- The rank of the defect `P - P²` is the rank of `1 - Γ`. -/
theorem rank_defect_eq {P Γ : Matrix κ κ ℂ} (hlog : IsUnitLog P Γ) :
    (P - P * P).rank = (1 - Γ).rank := by
  obtain ⟨hP0, hP1, hexp⟩ := hlog
  have hP := hP0.isHermitian
  set u := eigenUnit hP
  set e : κ → ℂ := fun j => Complex.exp (-(2 * Real.pi * Complex.I) * (hP.eigenvalues j : ℂ))
  have hΓ' : Γ = (u : Matrix κ κ ℂ) * diagonal e * ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) := by
    rw [← hexp, exp_smul_conj_diagonal hP]
  have h1 : (1 : Matrix κ κ ℂ) = (u : Matrix κ κ ℂ) * diagonal (fun _ => 1) *
      ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) := by
    rw [show diagonal (fun _ : κ => (1 : ℂ)) = 1 from Matrix.diagonal_one, Matrix.mul_one,
      Units.mul_inv]
  have hΓ : 1 - Γ = (u : Matrix κ κ ℂ) * diagonal (fun j => 1 - e j) *
      ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) := by
    calc 1 - Γ = (u : Matrix κ κ ℂ) * diagonal (fun _ => 1) *
          ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ)
          - (u : Matrix κ κ ℂ) * diagonal e * ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) := by
            rw [← h1, ← hΓ']
      _ = (u : Matrix κ κ ℂ) * (diagonal (fun _ => 1) - diagonal e) *
          ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = _ := by rw [Matrix.diagonal_sub]
  rw [sub_mul_self_conj_diagonal hP, hΓ, rank_units_conj, rank_units_conj,
    Matrix.rank_diagonal, Matrix.rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun j =>
    defect_iff (eigenvalues_mem_unit hP hP0 hP1 j).1 (eigenvalues_mem_unit hP hP0 hP1 j).2)

/-- The excluded eigenvalue is positive exactly below the source's threshold
`n + rank (1 - Γ) = 2n - k`. -/
theorem sigma_pos_iff_of_log {P Γ : Matrix κ κ ℂ} (hlog : IsUnitLog P Γ) (N : ℕ) :
    0 < MatrixRankShortage.excludedEigenvalue (BinaryDimensionGram.target P)
        (BinaryDimensionGram.target_hermitian P hlog.1.isHermitian) N ↔
      N < Fintype.card κ + (1 - Γ).rank := by
  have hT := BinaryDimensionGram.target_positive P hlog.1 hlog.2.1
  rw [excluded_pos_iff _ hT N, BinaryDimensionGram.target, rank_fromBlocks_zero, add_comm,
    ComplementaryRank.matrix_rank_identity, rank_defect_eq hlog]

/-! ### Existence of the unit-interval logarithm -/

theorem spectralAngle_star (z : ℂ) : star (spectralAngle z) = spectralAngle z := by
  simp [spectralAngle]

theorem spectralLog_isHermitian (Γ : Matrix κ κ ℂ) : (spectralLog Γ).IsHermitian := by
  have h := cfc_star spectralAngle Γ
  simp only [spectralAngle_star] at h
  exact h.symm

theorem exp_spectralAngle {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (-(2 * Real.pi * Complex.I) * spectralAngle z) = z := by
  set x := -(Complex.arg z) / (2 * Real.pi)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : -(2 * Real.pi * Complex.I) * spectralAngle z =
      (Complex.arg z : ℂ) * Complex.I + ((⌊x⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [spectralAngle, Int.fract, x]
    push_cast
    field_simp
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at this
  exact this

theorem spectrum_spectralLog (Γ : Matrix κ κ ℂ) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) :
    ∀ w ∈ spectrum ℂ (spectralLog Γ), ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ w = r := by
  have : IsStarNormal Γ := ⟨(Unitary.star_mul_self_of_mem hΓ).trans
    (Unitary.mul_star_self_of_mem hΓ).symm⟩
  intro w hw
  rw [spectralLog, cfc_map_spectrum spectralAngle Γ this
    ((Matrix.finite_spectrum Γ).continuousOn _)] at hw
  obtain ⟨z, _, rfl⟩ := hw
  exact ⟨_, Int.fract_nonneg _, Int.fract_lt_one _, rfl⟩

/-- Every unitary matrix has a unit-interval logarithm, given by `spectralLog`. -/
theorem spectralLog_isUnitLog (Γ : Matrix κ κ ℂ) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) :
    IsUnitLog (spectralLog Γ) Γ := by
  have hN : IsStarNormal Γ := ⟨(Unitary.star_mul_self_of_mem hΓ).trans
    (Unitary.mul_star_self_of_mem hΓ).symm⟩
  have hH := spectralLog_isHermitian Γ
  have hcont : ∀ g : ℂ → ℂ, ContinuousOn g (spectrum ℂ Γ) := fun g =>
    (Matrix.finite_spectrum Γ).continuousOn _
  have heig : ∀ j, 0 ≤ hH.eigenvalues j ∧ hH.eigenvalues j ≤ 1 := by
    intro j
    have hmem := hH.eigenvalues_mem_spectrum_real j
    rw [← spectrum.algebraMap_mem_iff ℂ] at hmem
    obtain ⟨r, hr0, hr1, hr⟩ := spectrum_spectralLog Γ hΓ _ hmem
    have hre : hH.eigenvalues j = r := by simpa using hr
    exact ⟨hre ▸ hr0, hre ▸ hr1.le⟩
  set u := eigenUnit hH
  have hdiag := eq_conj_diagonal hH
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiag, eigenUnit_conj]
    refine (Matrix.posSemidef_diagonal_iff.2 fun j => ?_).mul_mul_conjTranspose_same _
    exact_mod_cast (heig j).1
  · set D := diagonal (fun j => (hH.eigenvalues j : ℂ))
    have hone : (1 : Matrix κ κ ℂ) = (u : Matrix κ κ ℂ) * diagonal (fun _ => 1) *
        ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) := by
      rw [show diagonal (fun _ : κ => (1 : ℂ)) = 1 from Matrix.diagonal_one, Matrix.mul_one,
        Units.mul_inv]
    have h1 : 1 - spectralLog Γ = (u : Matrix κ κ ℂ) *
        diagonal (fun j => 1 - (hH.eigenvalues j : ℂ)) *
          ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) := by
      calc 1 - spectralLog Γ = (u : Matrix κ κ ℂ) * diagonal (fun _ => 1) *
            ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ)
            - (u : Matrix κ κ ℂ) * D * ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) := by
            rw [← hone]; exact congrArg _ hdiag
        _ = (u : Matrix κ κ ℂ) * (diagonal (fun _ => 1) - D) *
            ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) := by rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = _ := by rw [Matrix.diagonal_sub]
    rw [h1, eigenUnit_conj]
    refine (Matrix.posSemidef_diagonal_iff.2 fun j => ?_).mul_mul_conjTranspose_same _
    have : (hH.eigenvalues j : ℂ) ≤ 1 := by exact_mod_cast (heig j).2
    exact sub_nonneg.2 this
  · have hsmul : (-(2 * Real.pi * Complex.I) : ℂ) • spectralLog Γ =
        cfc (fun z => -(2 * Real.pi * Complex.I) * spectralAngle z) Γ := by
      rw [spectralLog, cfc_const_mul _ _ Γ (hcont _)]
    rw [hsmul, ← CFC.complex_exp_eq_normedSpace_exp (cfc_predicate _ _),
      ← cfc_comp Complex.exp _ Γ hN ((Complex.continuous_exp).continuousOn) (hcont _)]
    conv_rhs => rw [← cfc_id ℂ Γ hN]
    refine cfc_congr fun z hz => ?_
    have hz1 := spectrum.subset_circle_of_unitary (𝕜 := ℂ) hΓ hz
    rw [mem_sphere_zero_iff_norm] at hz1
    exact exp_spectralAngle hz1

/-- The canonical excluded eigenvalue of a gate in external dimension `N`. -/
def sigma (Γ : Matrix κ κ ℂ) (N : ℕ) : ℝ :=
  MatrixRankShortage.excludedEigenvalue (BinaryDimensionGram.target (spectralLog Γ))
    (BinaryDimensionGram.target_hermitian _ (spectralLog_isHermitian Γ)) N

/-- The source's threshold for the canonical logarithm. -/
theorem sigma_pos_iff (Γ : Matrix κ κ ℂ) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) (N : ℕ) :
    0 < sigma Γ N ↔ N < Fintype.card κ + (1 - Γ).rank :=
  sigma_pos_iff_of_log (spectralLog_isUnitLog Γ hΓ) N

end

end Isoholonomic.Frames.IsoholonomicSpectrum

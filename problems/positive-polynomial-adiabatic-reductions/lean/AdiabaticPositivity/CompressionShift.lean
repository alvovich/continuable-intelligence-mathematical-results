import AdiabaticPositivity.ChoiCriterion
import Mathlib.Tactic.Module
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Rank-one identity direction and positivity after a strictly positive perturbation -/

namespace AdiabaticPositivity

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The rank-one Choi direction belonging to the identity channel. -/
noncomputable def identityProjection : Matrix (n × n) (n × n) ℂ :=
  ((Fintype.card n : ℝ)⁻¹) • choi (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)

theorem identityProjection_hermitian :
    (identityProjection (n := n)).IsHermitian := by
  rw [identityProjection, choi_id]
  apply IsSelfAdjoint.smul (IsSelfAdjoint.all _)
  have he : star (omega : n × n → ℂ) = omega := by
    ext ⟨i,j⟩
    by_cases h : i = j <;> simp [omega, Matrix.one_apply, h]
  simp [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_vecMulVec, he]

theorem omega_dot_omega : (omega : n × n → ℂ) ⬝ᵥ omega = Fintype.card n := by
  simp [dotProduct, Fintype.sum_prod_type, omega, Matrix.one_apply]

theorem identityProjection_idempotent :
    (identityProjection (n := n)) * identityProjection = identityProjection := by
  by_cases h : Fintype.card n = 0
  · simp [identityProjection, h]
  have hc : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast h
  simp only [identityProjection, choi_id, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_mul_assoc, mul_smul_comm,
    Matrix.vecMulVec_mul_vecMulVec, omega_dot_omega, Matrix.vecMulVec_smul, smul_smul]
  congr 1
  push_cast
  field_simp

theorem card_smul_identityProjection :
    (Fintype.card n : ℝ) • identityProjection (n := n) =
      choi (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) := by
  by_cases h : Fintype.card n = 0
  · have hempty : IsEmpty n := Fintype.card_eq_zero_iff.mp h
    exact Subsingleton.elim _ _
  have hc : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast h
  rw [identityProjection, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Orthogonal projection away from the unnormalized vectorized identity. -/
noncomputable def identityComplement : Matrix (n × n) (n × n) ℂ := 1 - identityProjection

theorem identityComplement_hermitian :
    (identityComplement (n := n)).IsHermitian := by
  apply IsSelfAdjoint.sub (IsSelfAdjoint.one _)
    (identityProjection_hermitian (n := n))

theorem identityComplement_idempotent :
    (identityComplement (n := n)) * identityComplement = identityComplement := by
  unfold identityComplement
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    identityProjection_idempotent, sub_self, sub_zero, Matrix.one_mul]

theorem complement_mul_projection :
    (identityComplement (n := n)) * identityProjection = 0 := by
  rw [identityComplement, Matrix.sub_mul, Matrix.one_mul, identityProjection_idempotent, sub_self]

set_option maxHeartbeats 750000 in
-- The Loewner-order maps and scalar rearrangement require extra elaboration.
/-- If H is nonnegative on one projection summand, an arbitrarily small positive shift
on both summands and a finite nonnegative shift on the complementary one suffice. -/
theorem psd_after_shift_on_complement (H P R : Matrix n n ℂ) (hH : H.IsHermitian)
    (hP : P.IsHermitian) (hR : R.IsHermitian) (hPP : P * P = P) (hRR : R * R = R)
    (hPR : P * R = 0) (hPRsum : P + R = 1) (hHpp : (P * H * P).PosSemidef)
    {ε : ℝ} (he : 0 < ε) :
    ∃ shift : ℝ, 0 ≤ shift ∧ (H + ε • 1 + shift • R).PosSemidef := by
  let M : ℝ := ‖H‖
  let a : ℝ := ε / (ε + M + 1)
  let b : ℝ := a⁻¹
  have hM : 0 ≤ M := norm_nonneg _
  have hden : 0 < ε + M + 1 := by linarith
  have ha : 0 < a := div_pos he hden
  have ha₁ : a ≤ 1 := by apply (div_le_iff₀ hden).2; linarith
  have hMa : M * a ≤ ε := by
    have aux : ε * M ≤ ε * (ε + M + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) he.le
    change M * (ε / (ε + M + 1)) ≤ ε
    rw [← mul_div_assoc, mul_comm M ε]
    exact (div_le_iff₀ hden).2 aux
  have hMa2 : M * (a*a) ≤ ε := by
    calc
      M * (a*a) = (M*a)*a := by ring
      _ ≤ M*a := mul_le_of_le_one_right (mul_nonneg hM ha.le) ha₁
      _ ≤ ε := hMa
  have hb₁ : 1 ≤ b := one_le_inv_iff₀.2 ⟨ha, ha₁⟩
  have hb : 0 ≤ b := zero_le_one.trans hb₁
  have hab : a*b = 1 := mul_inv_cancel₀ ha.ne'
  have hba : b*a = 1 := inv_mul_cancel₀ ha.ne'
  have hRP : R * P = 0 := by
    have := congrArg (fun X : Matrix n n ℂ => Xᴴ) hPR
    simpa [Matrix.conjTranspose_mul, hP.eq, hR.eq] using this
  have hPpsd : P.PosSemidef := by
    simpa only [hP.eq, hPP] using Matrix.posSemidef_conjTranspose_mul_self P
  have hRpsd : R.PosSemidef := by
    simpa only [hR.eq, hRR] using Matrix.posSemidef_conjTranspose_mul_self R
  have hlower : (H + M • 1).PosSemidef := by
    have := IsSelfAdjoint.le_algebraMap_norm_self (a := -H) hH.neg
    rw [norm_neg, Algebra.algebraMap_eq_smul_one] at this
    have hh : -H ≤ M • (1 : Matrix n n ℂ) := this
    have hp : (M • (1 : Matrix n n ℂ) - (-H)).PosSemidef := hh
    simpa [sub_neg_eq_add, add_comm] using hp
  have hupper : (M • (1 : Matrix n n ℂ) - H).PosSemidef := by
    have h := IsSelfAdjoint.le_algebraMap_norm_self hH
    rwa [Algebra.algebraMap_eq_smul_one] at h
  have hHR : (M • R - R * H * R).PosSemidef := by
    have hh := hupper.mul_mul_conjTranspose_same R
    simpa [hR.eq, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, hRR] using hh
  let S : Matrix n n ℂ := a • P + b • R
  have hS : S.IsHermitian :=
    (IsSelfAdjoint.smul (IsSelfAdjoint.all a) hP).add
      (IsSelfAdjoint.smul (IsSelfAdjoint.all b) hR)
  have hY : (S * (H + M • 1) * S).PosSemidef := by
    simpa only [hS.eq] using hlower.mul_mul_conjTranspose_same S
  have hSS : S * S = (a*a) • P + (b*b) • R := by
    simp [S, Matrix.add_mul, Matrix.mul_add, smul_smul,
      hPP, hRR, hPR, hRP]
  have hYeq : S * (H + M • 1) * S =
      (a*a) • (P*H*P) + (P*H*R + R*H*P) + (b*b) • (R*H*R) +
        M • ((a*a) • P + (b*b) • R) := by
    have hmain : S * H * S =
        (a*a) • (P*H*P) + (P*H*R + R*H*P) + (b*b) • (R*H*R) := by
      simp only [S, Matrix.add_mul, Matrix.mul_add, mul_smul_comm, smul_mul_assoc,
        smul_add, smul_smul, hab, hba, one_smul]
      abel
    have hscale : S * (M • (1 : Matrix n n ℂ)) * S = M • (S*S) := by
      rw [mul_smul_comm, Matrix.mul_one, smul_mul_assoc]
    calc
      _ = (S*H)*S + (S * (M • (1 : Matrix n n ℂ)))*S :=
        (congrArg (fun X : Matrix n n ℂ => X * S) (Matrix.mul_add S H (M • 1))).trans
          (Matrix.add_mul (S*H) (S * (M • 1)) S)
      _ = _ := by rw [hmain, hscale, hSS]
  have hHeq : H = P*H*P + (P*H*R + R*H*P) + R*H*R := by
    calc
      H = (P+R)*H*(P+R) := by rw [hPRsum, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.add_mul, Matrix.mul_add]; abel
  have hb2 : 1 ≤ b*b := one_le_mul_of_one_le_of_one_le hb₁ hb₁
  have ha2 : a*a ≤ 1 := by
    calc
      a*a ≤ 1*a := mul_le_mul_of_nonneg_right ha₁ ha.le
      _ ≤ 1 := by simpa only [one_mul] using ha₁
  have h1 := hHpp.smul (sub_nonneg.mpr ha2)
  have h2 := hHR.smul (sub_nonneg.mpr hb2)
  have h3 := hPpsd.smul (sub_nonneg.mpr hMa2)
  have h4 := hRpsd.smul (add_nonneg he.le hM)
  refine ⟨2*M*(b*b), by positivity, ?_⟩
  have hsum := (((hY.add h1).add h2).add h3).add h4
  convert hsum using 1
  rw [hYeq, ← hPRsum]
  nth_rw 1 [hHeq]
  module

end AdiabaticPositivity

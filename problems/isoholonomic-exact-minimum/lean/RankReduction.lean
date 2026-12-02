import Isoholonomic.Frames.IsoholonomicSpectrum
import FourModeWitness

namespace Isoholonomic.Frames.FourierRigidity
open Matrix
open scoped ComplexOrder

abbrev Coefficient := Matrix (Fin 3) (Fin 2) ℂ

private theorem rank_fromCols_of_ortho {N Q : Type*} [Fintype N] [Fintype Q] [DecidableEq Q]
    (A B : Matrix N Q ℂ) (h : Aᴴ * B = 0) :
    (fromCols A B).rank = A.rank + B.rank := by
  have hh : Bᴴ * A = 0 := by
    simpa [conjTranspose_mul] using congrArg Matrix.conjTranspose h
  rw [← rank_conjTranspose_mul_self (fromCols A B),
    conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, h, hh,
    IsoholonomicSpectrum.rank_fromBlocks_zero, rank_conjTranspose_mul_self,
    rank_conjTranspose_mul_self]

private theorem rank_ne_zero_of_ne_zero {N Q : Type*} [Fintype Q]
    (A : Matrix N Q ℂ) (h : A ≠ 0) : A.rank ≠ 0 := by
  classical
  intro hr
  have hb : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  have hz : A.mulVecLin = 0 := LinearMap.range_eq_bot.mp hb
  apply h
  ext i j
  have hj := LinearMap.congr_fun hz (Pi.single j 1)
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hj i

private theorem rank_half_add_gram (D : Coefficient) :
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Dᴴ * D).rank = 2 := by
  have h : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  simpa using rank_of_isUnit _ (h.add_posSemidef (posSemidef_conjTranspose_mul_self D)).isUnit

private theorem complex_half_smul {N Q : Type*} (A : Matrix N Q ℂ) :
    (1 / 2 : ℂ) • A = (1 / 2 : ℝ) • A := by
  ext i j
  change (1 / 2 : ℂ) * A i j = Complex.ofReal (1 / 2) * A i j
  norm_num

/-- An admissible four-frequency frame with scalar connection 1/2 has a nonzero
outer-to-inner correlation. The equations here are finite consequences of the
zero and shifted Fourier harmonics. -/
theorem correlation_ne_zero (A B C D : Coefficient)
    (hAC : Aᴴ * C = 0) (hBD : Bᴴ * D = 0) (hAD : Aᴴ * D = 0)
    (hAB_CD : Aᴴ * B = Cᴴ * D) (hBC : Bᴴ * C = (-2 : ℂ) • (Aᴴ * B))
    (hB : Bᴴ * B = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (2 : ℂ) • (Aᴴ * A) + Dᴴ * D)
    (hC : Cᴴ * C = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      Aᴴ * A - (2 : ℂ) • (Dᴴ * D)) :
    Aᴴ * B ≠ 0 := by
  intro hAB
  have hCD : Cᴴ * D = 0 := hAB_CD.symm.trans hAB
  rw [hAB, smul_zero] at hBC
  have hrAB := rank_fromCols_of_ortho A B hAB
  have hrCD := rank_fromCols_of_ortho C D hCD
  have hconcat : (fromCols A B)ᴴ * (fromCols C D) = 0 := by
    simp [conjTranspose_fromCols_eq_fromRows_conjTranspose,
      hAC, hAD, hBC, hBD]
  have hsum := rank_add_rank_le_card_of_mul_eq_zero hconcat
  rw [rank_conjTranspose, hrAB, hrCD, Fintype.card_fin] at hsum
  have rankB_Azero (hAz : A = 0) : B.rank = 2 := by
    rw [← rank_conjTranspose_mul_self B, hB]
    rw [complex_half_smul]
    simpa [hAz] using rank_half_add_gram D
  have rankC_Dzero (hDz : D = 0) : C.rank = 2 := by
    rw [← rank_conjTranspose_mul_self C, hC]
    rw [complex_half_smul]
    simpa [hDz] using rank_half_add_gram A
  have rankA_Bzero (hBz : B = 0) : A.rank = 2 := by
    have he : (2 : ℂ) • (Aᴴ * A) =
        (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Dᴴ * D := by
      have hz : 0 = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (2 : ℂ) • (Aᴴ * A) + Dᴴ * D := by simpa [hBz] using hB
      rw [sub_add_eq_add_sub, eq_comm, sub_eq_zero] at hz
      exact hz.symm
    have hr := congrArg Matrix.rank he
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
      rank_conjTranspose_mul_self, complex_half_smul, rank_half_add_gram] at hr
    exact hr
  have rankD_Czero (hCz : C = 0) : D.rank = 2 := by
    have he : (2 : ℂ) • (Dᴴ * D) =
        (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Aᴴ * A := by
      have hz : 0 = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          Aᴴ * A - (2 : ℂ) • (Dᴴ * D) := by simpa [hCz] using hC
      exact (sub_eq_zero.mp hz.symm).symm
    have hr := congrArg Matrix.rank he
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
      rank_conjTranspose_mul_self, complex_half_smul, rank_half_add_gram] at hr
    exact hr
  by_cases hAz : A = 0
  · have hBr := rankB_Azero hAz
    by_cases hCz : C = 0
    · have hDr := rankD_Czero hCz
      omega
    · by_cases hDz : D = 0
      · have hCr := rankC_Dzero hDz
        omega
      · have hCr := rank_ne_zero_of_ne_zero C hCz
        have hDr := rank_ne_zero_of_ne_zero D hDz
        omega
  · have hAr := rank_ne_zero_of_ne_zero A hAz
    by_cases hDz : D = 0
    · have hCr := rankC_Dzero hDz
      by_cases hBz : B = 0
      · have hAr' := rankA_Bzero hBz
        omega
      · have hBr := rank_ne_zero_of_ne_zero B hBz
        omega
    · have hDr := rank_ne_zero_of_ne_zero D hDz
      by_cases hBz : B = 0
      · have hAr' := rankA_Bzero hBz
        by_cases hCz : C = 0
        · have hDr' := rankD_Czero hCz
          omega
        · have hCr := rank_ne_zero_of_ne_zero C hCz
          omega
      · have hBr := rank_ne_zero_of_ne_zero B hBz
        by_cases hCz : C = 0
        · have hDr' := rankD_Czero hCz
          omega
        · have hCr := rank_ne_zero_of_ne_zero C hCz
          omega

private theorem mulVecLin_eq_zero {M N : Type*} [Fintype N] (X : Matrix M N ℂ)
    (h : X.mulVecLin = 0) : X = 0 := by
  classical
  ext i j
  have hj := LinearMap.congr_fun h (Pi.single j 1)
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using congrFun hj i

private theorem range_le_ker_of_mul_eq_zero {L M N : Type*} [Fintype M] [Fintype N]
    {X : Matrix L M ℂ} {Y : Matrix M N ℂ} (h : X * Y = 0) :
    LinearMap.range Y.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
  rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_zero]

private theorem mul_eq_zero_of_range_le_ker {L M N : Type*} [Fintype M] [Fintype N]
    {X : Matrix L M ℂ} {Y : Matrix M N ℂ}
    (h : LinearMap.range Y.mulVecLin ≤ LinearMap.ker X.mulVecLin) : X * Y = 0 := by
  rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul] at h
  exact mulVecLin_eq_zero _ h

private theorem correlation_zero_of_saturated (A B C D : Coefficient)
    (hAC : Aᴴ * C = 0) (hBD : Bᴴ * D = 0) (hAD : Aᴴ * D = 0)
    (hSat : A.rank + D.rank = 3) :
    Bᴴ * C = 0 := by
  have h₁ := range_le_ker_of_mul_eq_zero hAD
  have h₂ := (Aᴴ).mulVecLin.finrank_range_add_finrank_ker
  change Aᴴ.rank + Module.finrank ℂ ((Aᴴ).mulVecLin.ker) = _ at h₂
  rw [rank_conjTranspose, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h₂
  have h₃ : Module.finrank ℂ ((Aᴴ).mulVecLin.ker) ≤
      Module.finrank ℂ (D.mulVecLin.range) := by
    change _ ≤ D.rank
    omega
  have he := Submodule.eq_of_le_of_finrank_le h₁ h₃
  apply mul_eq_zero_of_range_le_ker
  calc
    C.mulVecLin.range ≤ (Aᴴ).mulVecLin.ker := range_le_ker_of_mul_eq_zero hAC
    _ = D.mulVecLin.range := he.symm
    _ ≤ (Bᴴ).mulVecLin.ker := range_le_ker_of_mul_eq_zero hBD

/-- In the four-frequency setting, both outer coefficient matrices have rank one. -/
theorem endpoint_ranks (A B C D : Coefficient)
    (hAC : Aᴴ * C = 0) (hBD : Bᴴ * D = 0) (hAD : Aᴴ * D = 0)
    (hAB_CD : Aᴴ * B = Cᴴ * D) (hBC : Bᴴ * C = (-2 : ℂ) • (Aᴴ * B))
    (hB : Bᴴ * B = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (2 : ℂ) • (Aᴴ * A) + Dᴴ * D)
    (hC : Cᴴ * C = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      Aᴴ * A - (2 : ℂ) • (Dᴴ * D)) :
    A.rank = 1 ∧ D.rank = 1 := by
  have hAB := correlation_ne_zero A B C D hAC hBD hAD hAB_CD hBC hB hC
  have hA : A ≠ 0 := by
    intro hz
    exact hAB (by simp [hz])
  have hD : D ≠ 0 := by
    intro hz
    exact hAB (by simp [hAB_CD, hz])
  have ha := rank_ne_zero_of_ne_zero A hA
  have hd := rank_ne_zero_of_ne_zero D hD
  have hsum := rank_add_rank_le_card_of_mul_eq_zero hAD
  rw [rank_conjTranspose, Fintype.card_fin] at hsum
  have hsum_ne : A.rank + D.rank ≠ 3 := by
    intro hs
    have hz := correlation_zero_of_saturated A B C D hAC hBD hAD hs
    rw [hBC] at hz
    exact hAB ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  omega

open IsoholonomicVerification.FourMode in
/-- The extreme coefficients in the finite harmonic model both have rank one. -/
theorem endpoint_ranks_of_conditions {A B C D : Coefficient} (h : Conditions A B C D) :
    A.rank = 1 ∧ D.rank = 1 := by
  obtain ⟨hAC, hBD, hAD, hAB, hBC⟩ := cross_identities h
  have hTwo (X : Matrix (Fin 2) (Fin 2) ℂ) :
      (2 : ℤ) • X = (2 : ℂ) • X := by
    ext i j
    simp [two_mul]
  have hm := h.moment
  rw [hTwo] at hm
  have hC : Cᴴ * C = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      Aᴴ * A - (2 : ℂ) • (Dᴴ * D) := calc
    Cᴴ * C = (-(Aᴴ * A) + Cᴴ * C + (2 : ℂ) • (Dᴴ * D)) +
        Aᴴ * A - (2 : ℂ) • (Dᴴ * D) := by abel
    _ = _ := by rw [hm]
  have hB : Bᴴ * B = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (2 : ℂ) • (Aᴴ * A) + Dᴴ * D := calc
    Bᴴ * B = (Aᴴ * A + Bᴴ * B + Cᴴ * C + Dᴴ * D) -
        Aᴴ * A - Cᴴ * C - Dᴴ * D := by abel
    _ = _ := by
      rw [h.gram, hC]
      have hOne : (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [← add_smul, show (1 / 2 + 1 / 2 : ℂ) = 1 by norm_num, one_smul]
      have hf : (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / 2 : ℂ) • 1 = (1 / 2 : ℂ) • 1 :=
        sub_eq_of_eq_add hOne
      calc
        _ = (1 - (1 / 2 : ℂ) • 1) - (2 : ℂ) • (Aᴴ * A) + Dᴴ * D := by
          simp only [two_smul]
          abel
        _ = _ := by rw [hf]
  apply endpoint_ranks A B C D hAC hBD hAD hAB _ hB hC
  rw [hAB, hBC, neg_zsmul, hTwo, neg_smul]

end Isoholonomic.Frames.FourierRigidity

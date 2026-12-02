import Isoholonomic.Frames.IsoholonomicBridge
import Isoholonomic.Frames.ComplementaryRank
import Isoholonomic.Frames.MinimumGramFactor
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

/-! The skew ambient generator determined by a horizontal frame velocity. -/

namespace Isoholonomic.Completion

open Matrix
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The commutator of a projection velocity and the projection extends
the horizontal frame velocity to a traceless skew-Hermitian ambient generator. -/
theorem horizontal_generator (F D : Matrix ι κ ℂ)
    (hF : Fᴴ * F = 1) (hD : Fᴴ * D = 0) :
    let P := F * Fᴴ
    let V := D * Fᴴ + F * Dᴴ
    let K := V * P - P * V
    K = D * Fᴴ - F * Dᴴ ∧ Kᴴ = -K ∧ K.trace = 0 ∧ K * F = D := by
  dsimp
  have hD' : Dᴴ * F = 0 :=
    Isoholonomic.Frames.IsoholonomicBridge.conjTranspose_eq_zero_of hD
  have hVP : (D * Fᴴ + F * Dᴴ) * (F * Fᴴ) = D * Fᴴ := by
    rw [Matrix.add_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ F Fᴴ, hF,
      Matrix.one_mul, ← Matrix.mul_assoc Dᴴ F Fᴴ, hD', Matrix.zero_mul,
      Matrix.mul_zero, add_zero]
  have hPV : (F * Fᴴ) * (D * Fᴴ + F * Dᴴ) = F * Dᴴ := by
    rw [Matrix.mul_add]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ D Fᴴ, hD,
      Matrix.zero_mul, Matrix.mul_zero, ← Matrix.mul_assoc Fᴴ F Dᴴ,
      hF, Matrix.one_mul, zero_add]
  rw [hVP, hPV]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, neg_sub]
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm D Fᴴ,
      Matrix.trace_mul_comm F Dᴴ, hD, hD', sub_self]
  · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hF, hD',
      Matrix.mul_one, Matrix.mul_zero, sub_zero]


variable [DecidableEq ι]

/-- Complete an isometry using the minimum Gram factor of its complementary projection. -/
theorem exists_unitary_completion (F : Matrix ι κ ℂ) (hF : Fᴴ * F = 1)
    (hcard : Fintype.card κ ≤ Fintype.card ι) :
    ∃ C : Matrix ι (Fin (Fintype.card ι - Fintype.card κ)) ℂ,
      (Matrix.fromCols F C) * (Matrix.fromCols F C)ᴴ = 1 ∧
      (Matrix.fromCols F C)ᴴ * (Matrix.fromCols F C) = 1 := by
  let P := F * Fᴴ
  let R := 1 - P
  have hP : P * P = P := by
    change F * Fᴴ * (F * Fᴴ) = F * Fᴴ
    calc
      _ = F * (Fᴴ * F) * Fᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hF, Matrix.mul_one]
  have hR : R * R = R := by
    dsimp [R]
    calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP]; abel
  have hHerm : Rᴴ = R := by simp [R, P, Matrix.conjTranspose_mul]
  have hPos : R.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self R
    rwa [hHerm, hR] at h
  have hRankP : P.rank = Fintype.card κ := by
    rw [show P = F * Fᴴ from rfl, Matrix.rank_self_mul_conjTranspose,
      ← Matrix.rank_conjTranspose_mul_self F, hF, Matrix.rank_one]
  have hRankR : R.rank = Fintype.card ι - Fintype.card κ := by
    change (1 - P).rank = _
    have hr :=
      Isoholonomic.Frames.ComplementaryRank.matrix_rank_identity P
    rw [hP, sub_self, Matrix.rank_zero, add_zero, hRankP] at hr
    omega
  obtain ⟨r, hr, C, hC⟩ :=
    Isoholonomic.Frames.MinimumGramFactor.exists_minimum_factor R hPos
  rw [hRankR] at hr
  subst r
  have hright : (Matrix.fromCols F Cᴴ) * (Matrix.fromCols F Cᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.fromCols_mul_fromRows, hC]
    change P + (1 - P) = 1
    abel
  have hdim : Fintype.card ι = Fintype.card (κ ⊕ Fin (Fintype.card ι - Fintype.card κ)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  exact ⟨Cᴴ, hright, (Matrix.mul_eq_one_comm_of_card_eq ι (κ ⊕ Fin (Fintype.card ι -
    Fintype.card κ)) ℂ hdim).mp hright⟩

/-- A fixed ambient unitary carries one initial frame to any other frame of the same size. -/
theorem exists_unitary_between_frames (F E : Matrix ι κ ℂ)
    (hF : Fᴴ * F = 1) (hE : Eᴴ * E = 1) (hcard : Fintype.card κ ≤ Fintype.card ι) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U * F = E := by
  obtain ⟨C, hGright, hGleft⟩ := exists_unitary_completion F hF hcard
  obtain ⟨D, hJright, hJleft⟩ := exists_unitary_completion E hE hcard
  let G := Matrix.fromCols F C
  let J := Matrix.fromCols E D
  let U := J * Gᴴ
  have hU : Uᴴ = G * Jᴴ := by simp [U, Matrix.conjTranspose_mul]
  change G * Gᴴ = 1 at hGright
  change Gᴴ * G = 1 at hGleft
  change J * Jᴴ = 1 at hJright
  change Jᴴ * J = 1 at hJleft
  refine ⟨U, ?_, ?_, ?_⟩
  · calc
      Uᴴ * U = G * (Jᴴ * J) * Gᴴ := by simp only [hU, U, Matrix.mul_assoc]
      _ = 1 := by rw [hJleft, Matrix.mul_one, hGright]
  · calc
      U * Uᴴ = J * (Gᴴ * G) * Jᴴ := by simp only [hU, U, Matrix.mul_assoc]
      _ = 1 := by rw [hGleft, Matrix.mul_one, hJright]
  · have hUG : U * G = J := by
      rw [show U = J * Gᴴ from rfl, Matrix.mul_assoc, hGleft, Matrix.mul_one]
    change U * Matrix.fromCols F C = Matrix.fromCols E D at hUG
    rw [Matrix.mul_fromCols] at hUG
    ext i j
    exact congrArg (fun H : Matrix ι (κ ⊕ Fin (Fintype.card ι - Fintype.card κ)) ℂ =>
      H i (Sum.inl j)) hUG

end Isoholonomic.Completion

#print axioms Isoholonomic.Completion.horizontal_generator

#print axioms Isoholonomic.Completion.exists_unitary_between_frames

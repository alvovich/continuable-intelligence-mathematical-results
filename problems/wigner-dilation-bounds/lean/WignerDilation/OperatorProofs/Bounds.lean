import WignerDilation.OperatorProofs.Signs
import WignerDilation.Support.MatrixTracePairing
import WignerDilation.OperatorProofs.Support.PositiveDilation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-!
# A trace bound for sign moments

The certificate is expressed using the Loewner order on complex matrices.
The final lower bound uses the Euclidean operator norm.
-/

namespace WignerDilation.OperatorProofs

open Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι]

/-- The matrix obtained at one vertex of the sign cube. -/
noncomputable def signedSum (X : ι → Matrix n n ℂ) (ε : Signs ι) : Matrix n n ℂ :=
  ∑ i, sign ε i • X i

variable [DecidableEq ι] [Fintype n]

/-- A sign-indexed joint positive operator-valued measure for a tuple. -/
structure Joint [DecidableEq n] (Y : ι → Matrix n n ℂ) (E : Signs ι → Matrix n n ℂ) : Prop where
  positive : ∀ ε, (E ε).PosSemidef
  total : ∑ ε, E ε = 1
  moment : ∀ i, ∑ ε, sign ε i • E ε = Y i

/-- The real part of the unnormalized trace as a real linear map. -/
noncomputable abbrev realTrace : Matrix n n ℂ →ₗ[ℝ] ℝ :=
  MatrixTracePairing.tr

@[simp] theorem realTrace_apply (A : Matrix n n ℂ) : realTrace A = A.trace.re := rfl

theorem realTrace_pos {A : Matrix n n ℂ} (hA : A.PosSemidef) : 0 ≤ realTrace A :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

theorem trace_product_pos {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ realTrace (A * B) :=
  MatrixTracePairing.trace_product_nonnegative A B hA hB

omit [DecidableEq ι] [Fintype n] in
theorem signedSum_hermitian {X : ι → Matrix n n ℂ} (hX : ∀ i, (X i).IsHermitian)
    (ε : Signs ι) : (signedSum X ε).IsHermitian := by
  simp only [Matrix.isHermitian_iff_isSelfAdjoint] at hX ⊢
  change star (signedSum X ε) = signedSum X ε
  simp only [signedSum, star_sum, star_smul, star_trivial, fun i => (hX i).star_eq]

variable [DecidableEq n]

omit [DecidableEq ι] in
theorem signedSum_le_norm {X : ι → Matrix n n ℂ} (hX : ∀ i, (X i).IsHermitian)
    (ε : Signs ι) : signedSum X ε ≤ ‖signedSum X ε‖ • (1 : Matrix n n ℂ) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact IsSelfAdjoint.le_algebraMap_norm_self
    (Matrix.isHermitian_iff_isSelfAdjoint.mp (signedSum_hermitian hX ε))

theorem trace_bound {X : ι → Matrix n n ℂ} {E : Signs ι → Matrix n n ℂ}
    {t M : ℝ} (hE : Joint (fun i => t • X i) E)
    (hM : ∀ ε, signedSum X ε ≤ M • (1 : Matrix n n ℂ)) :
    t * (∑ i, realTrace (X i * X i)) ≤ M * Fintype.card n := by
  have heq : (∑ ε, signedSum X ε * E ε) = t • ∑ i, X i * X i := by
    simp only [signedSum, Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [← mul_smul_comm]
    rw [← Finset.mul_sum, hE.moment i, mul_smul_comm]
  have hterm (ε : Signs ι) :
      realTrace (signedSum X ε * E ε) ≤ M * realTrace (E ε) := by
    have h := trace_product_pos (Matrix.le_iff.mp (hM ε)) (hE.positive ε)
    simpa only [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul,
      sub_nonneg] using h
  have h : (∑ ε, realTrace (signedSum X ε * E ε)) ≤ ∑ ε, M * realTrace (E ε) :=
    Finset.sum_le_sum (fun ε _ => hterm ε)
  rw [← map_sum, heq, map_smul, ← Finset.mul_sum, ← map_sum, hE.total] at h
  simpa [map_sum, smul_eq_mul] using h

/-- The normalized real trace for a finite matrix index. -/
noncomputable def normalizedTrace (A : Matrix n n ℂ) : ℝ :=
  realTrace A / Fintype.card n

theorem dilation_trace_bound [Nonempty n] {X : ι → Matrix n n ℂ}
    {E : Signs ι → Matrix n n ℂ} {c M : ℝ} (hc : 0 < c) (hMpos : 0 < M)
    (hX : ∀ i, (X i).IsHermitian)
    (hE : Joint (fun i => (2 * c)⁻¹ • X i) E)
    (hM : ∀ ε, ‖signedSum X ε‖ ≤ M) :
    (∑ i, normalizedTrace (X i * X i)) / (2 * M) ≤ c := by
  have hbound (ε : Signs ι) : signedSum X ε ≤ M • (1 : Matrix n n ℂ) :=
    (signedSum_le_norm hX ε).trans (smul_le_smul_of_nonneg_right (hM ε) (by simp))
  have h := trace_bound hE hbound
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < 2 * c)] at h
  simp only [normalizedTrace, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity : 0 < 2 * M),
    div_le_iff₀ (by positivity : 0 < (Fintype.card n : ℝ))]
  convert h using 1
  ring

omit [Fintype n] in
/-- For a specified parent, sign moments are precisely the existing binary marginals. -/
theorem joint_iff_binary_marginals {m : ℕ} {Y : Fin m → Matrix n n ℂ}
    {E : Signs (Fin m) → Matrix n n ℂ} :
    Joint Y E ↔
      (∀ ε, (E ε).PosSemidef) ∧ (∑ ε, E ε) = 1 ∧
        ∀ i, (∑ ε, if ε i then E ε else 0) = (2 : ℝ)⁻¹ • (1 + Y i) := by
  constructor
  · intro h
    refine ⟨h.positive, h.total, fun i => ?_⟩
    have hm := BinarySigns.marginal_sign_identity E i
    rw [h.total] at hm
    change (∑ ε, sign ε i • E ε) = _ at hm
    rw [h.moment i] at hm
    have hh : (2 : ℝ) • (∑ ε, if ε i then E ε else 0) = 1 + Y i := by
      rw [eq_sub_iff_add_eq] at hm
      simpa only [add_comm] using hm.symm
    rw [← hh, smul_smul]
    norm_num
  · rintro ⟨hp, ht, hm⟩
    refine ⟨hp, ht, fun i => ?_⟩
    change (∑ ε, BinarySigns.sign ε i • E ε) = Y i
    rw [BinarySigns.marginal_sign_identity, hm, ht, smul_smul]
    norm_num

omit [Fintype n] in
/-- A specified joint parent supplies the ordinary compatibility witness. -/
theorem joint_compatible {m : ℕ} {Y : Fin m → Matrix n n ℂ}
    {E : Signs (Fin m) → Matrix n n ℂ} (h : Joint Y E) :
    PositiveDilation.Compatible (fun i => (2 : ℝ)⁻¹ • (1 + Y i)) :=
  ⟨E, joint_iff_binary_marginals.mp h⟩

end WignerDilation.OperatorProofs

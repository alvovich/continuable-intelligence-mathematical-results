import AdiabaticPositivity.CompressionShift

/-!
# The compressed Choi matrix of a GKS form is the Kossakowski matrix

For a Hilbert-Schmidt orthonormal family of traceless matrices `F k`, a Hamiltonian `H` and
coefficients `c`, the GKS form is
`G(X) = -i[H,X] + ∑_{k,l} c_{kl} (F_k X F_l* - ½ {F_l* F_k, X})`.
Left and right multiplications have Choi matrices with the vectorized identity as one factor, so
their compression away from the vectorized identity vanishes. The compressed Choi matrix of `G`,
written in the vectorized basis `vec(F_k)`, is therefore the Kossakowski matrix `c`
(Section 3 of the note).
-/

namespace AdiabaticPositivity

open Matrix

variable {n k : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
theorem choi_add' (U V : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choi (U + V) = choi U + choi V := by
  ext
  rfl

omit [Fintype n] in
theorem choi_smul' (r : ℂ) (U : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choi (r • U) = r • choi U := by
  ext
  rfl

omit [Fintype n] in
theorem vecIn_one : vecIn (1 : Matrix n n ℂ) = (omega : n × n → ℂ) := by
  ext ⟨a, b⟩
  by_cases h : a = b
  · subst h; simp [vecIn, omega]
  · simp [vecIn, omega, h, Ne.symm h]

omit [Fintype n] in
theorem star_omega : star (omega : n × n → ℂ) = omega := by
  ext ⟨i, j⟩
  by_cases h : i = j <;> simp [omega, Matrix.one_apply, h]

/-- Left multiplication `X ↦ A X`. -/
def leftMul (A : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := sandwich A 1

/-- Right multiplication `X ↦ X B`. -/
def rightMul (B : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := sandwich 1 Bᴴ

@[simp] theorem leftMul_apply (A X : Matrix n n ℂ) : leftMul A X = A * X := by
  simp [leftMul]

@[simp] theorem rightMul_apply (B X : Matrix n n ℂ) : rightMul B X = X * B := by
  simp [rightMul]

theorem choi_leftMul (A : Matrix n n ℂ) :
    choi (leftMul A) = vecMulVec (vecIn A) (omega : n × n → ℂ) := by
  rw [leftMul, choi_sandwich, vecIn_one, star_omega]

theorem choi_rightMul (B : Matrix n n ℂ) :
    choi (rightMul B) = vecMulVec (omega : n × n → ℂ) (star (vecIn Bᴴ)) := by
  rw [rightMul, choi_sandwich, vecIn_one]

omit [DecidableEq n] in
/-- Compression of a rank-one matrix by a coordinate matrix. -/
theorem compress_vecMulVec (U : Matrix k (n × n) ℂ) (a b : n × n → ℂ) :
    U * vecMulVec a (star b) * Uᴴ = vecMulVec (U *ᵥ a) (star (U *ᵥ b)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

/-- A left multiplication has zero Choi compression away from the vectorized identity. -/
theorem compress_choi_leftMul (U : Matrix k (n × n) ℂ) (hΩ : U *ᵥ (omega : n × n → ℂ) = 0)
    (A : Matrix n n ℂ) : U * choi (leftMul A) * Uᴴ = 0 := by
  rw [choi_leftMul, ← star_omega, compress_vecMulVec, hΩ]
  ext
  simp [Matrix.vecMulVec_apply]

/-- A right multiplication has zero Choi compression away from the vectorized identity. -/
theorem compress_choi_rightMul (U : Matrix k (n × n) ℂ) (hΩ : U *ᵥ (omega : n × n → ℂ) = 0)
    (B : Matrix n n ℂ) : U * choi (rightMul B) * Uᴴ = 0 := by
  rw [choi_rightMul, compress_vecMulVec, hΩ]
  ext
  simp [Matrix.vecMulVec_apply]

/-- A commutator `X ↦ AX - XA` has zero Choi compression. -/
theorem compress_choi_commutator (U : Matrix k (n × n) ℂ)
    (hΩ : U *ᵥ (omega : n × n → ℂ) = 0) (A : Matrix n n ℂ) :
    U * choi (leftMul A - rightMul A) * Uᴴ = 0 := by
  rw [choi_sub, Matrix.mul_sub, Matrix.sub_mul, compress_choi_leftMul U hΩ,
    compress_choi_rightMul U hΩ, sub_zero]

/-- An anticommutator `X ↦ AX + XA` has zero Choi compression. -/
theorem compress_choi_anticommutator (U : Matrix k (n × n) ℂ)
    (hΩ : U *ᵥ (omega : n × n → ℂ) = 0) (A : Matrix n n ℂ) :
    U * choi (leftMul A + rightMul A) * Uᴴ = 0 := by
  rw [choi_add', Matrix.mul_add, Matrix.add_mul, compress_choi_leftMul U hΩ,
    compress_choi_rightMul U hΩ, add_zero]

/-- The coordinate matrix whose rows are the conjugated vectorizations of the family `F`;
it sends a vector to its Hilbert-Schmidt coefficients against `vec(F_k)`. -/
def vecBasis (F : k → Matrix n n ℂ) : Matrix k (n × n) ℂ :=
  Matrix.of fun j i => star (vecIn (F j) i)

theorem vecBasis_mulVec_omega (F : k → Matrix n n ℂ) (htr : ∀ j, (F j).trace = 0) :
    vecBasis F *ᵥ (omega : n × n → ℂ) = 0 := by
  ext j
  have h := congrArg star (htr j)
  rw [Matrix.trace, star_sum, star_zero] at h
  simp only [Matrix.mulVec, dotProduct, vecBasis, Matrix.of_apply, vecIn, omega,
    Fintype.sum_prod_type, Pi.zero_apply]
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

omit [DecidableEq n] in
theorem vecBasis_mulVec_vecIn [DecidableEq k] (F : k → Matrix n n ℂ)
    (hU : vecBasis F * (vecBasis F)ᴴ = 1) (l : k) :
    vecBasis F *ᵥ vecIn (F l) = Pi.single l 1 := by
  ext j
  have h := congrFun (congrFun hU j) l
  rw [Matrix.mul_apply] at h
  simp only [Matrix.conjTranspose_apply, vecBasis, Matrix.of_apply, star_star] at h
  rw [Matrix.mulVec, dotProduct]
  simp only [vecBasis, Matrix.of_apply]
  rw [h, Matrix.one_apply, Pi.single_apply]

/-- The GKS form with Hamiltonian `H`, operator family `F` and coefficient matrix `c`. -/
noncomputable def gksForm [Fintype k] (H : Matrix n n ℂ) (F : k → Matrix n n ℂ) (c : Matrix k k ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (-Complex.I) • (leftMul H - rightMul H) +
    ∑ p : k × k, c p.1 p.2 • (sandwich (F p.1) (F p.2) -
      (1 / 2 : ℂ) • (leftMul ((F p.2)ᴴ * F p.1) + rightMul ((F p.2)ᴴ * F p.1)))

theorem gksForm_apply [Fintype k] (H : Matrix n n ℂ) (F : k → Matrix n n ℂ) (c : Matrix k k ℂ)
    (X : Matrix n n ℂ) :
    gksForm H F c X = (-Complex.I) • (H * X - X * H) +
      ∑ p : k × k, c p.1 p.2 • (F p.1 * X * (F p.2)ᴴ -
        (1 / 2 : ℂ) • ((F p.2)ᴴ * F p.1 * X + X * ((F p.2)ᴴ * F p.1))) := by
  simp [gksForm, LinearMap.sum_apply]

/-- **The compressed Choi matrix of a GKS form is the Kossakowski matrix.** For a
Hilbert-Schmidt orthonormal family of traceless matrices, the Choi matrix of the GKS form,
compressed to the coordinates `vec(F_k)` perpendicular to the vectorized identity, equals `c`. -/
theorem compressed_choi_gksForm [Fintype k] [DecidableEq k] (H : Matrix n n ℂ)
    (F : k → Matrix n n ℂ) (c : Matrix k k ℂ)
    (hU : vecBasis F * (vecBasis F)ᴴ = 1) (htr : ∀ j, (F j).trace = 0) :
    vecBasis F * choi (gksForm H F c) * (vecBasis F)ᴴ = c := by
  set U := vecBasis F
  have hΩ := vecBasis_mulVec_omega F htr
  have hterm (p : k × k) : U * choi (c p.1 p.2 • (sandwich (F p.1) (F p.2) -
      (1 / 2 : ℂ) • (leftMul ((F p.2)ᴴ * F p.1) + rightMul ((F p.2)ᴴ * F p.1)))) * Uᴴ =
      c p.1 p.2 • Matrix.single p.1 p.2 1 := by
    rw [choi_smul', choi_sub, choi_smul', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, compress_choi_anticommutator U hΩ,
      smul_zero, sub_zero, choi_sandwich, compress_vecMulVec,
      vecBasis_mulVec_vecIn F hU, vecBasis_mulVec_vecIn F hU]
    congr 1
    ext i j
    simp [Matrix.vecMulVec_apply, Pi.single_apply, Matrix.single_apply]
    by_cases h1 : i = p.1 <;> by_cases h2 : j = p.2 <;> simp [h1, h2, eq_comm]
  rw [gksForm, choi_add', Matrix.mul_add, Matrix.add_mul, choi_smul', Matrix.mul_smul,
    Matrix.smul_mul, compress_choi_commutator U hΩ, smul_zero, zero_add, choi_sum,
    Matrix.mul_sum, Matrix.sum_mul]
  simp only [hterm]
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_eq_single (i, j)]
  · simp
  · intro p hp
    simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs with h
    · exact absurd (Prod.ext h.1 h.2) hp
    · simp

end AdiabaticPositivity

import AdiabaticPositivity.Choi
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! # Choi matrices of actual completely positive maps -/

namespace AdiabaticPositivity

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The sandwich map on complete input matrices. -/
def sandwich (A B : Matrix n m ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (mulRightLinearMap n ℂ Bᴴ).comp (mulLeftLinearMap m ℂ A)

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
@[simp]
theorem sandwich_apply (A B : Matrix n m ℂ) (X : Matrix m m ℂ) :
    sandwich A B X = (A * X) * Bᴴ := rfl

/-- Input-first vectorization of a rectangular matrix. -/
def vecIn (A : Matrix n m ℂ) : m × n → ℂ := fun i => A i.2 i.1

omit [Fintype n] [DecidableEq n] in
theorem choi_sandwich (A B : Matrix n m ℂ) :
    choi (sandwich A B) = vecMulVec (vecIn A) (star (vecIn B)) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [choi, Matrix.of_apply, sandwich_apply, vecIn, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [Matrix.mul_single_apply_same]; simp
  · intro q _ hq
    rw [Matrix.mul_single_apply_of_ne (c := (1 : ℂ)) a b i q hq A, zero_mul]
  · simp

omit [Fintype m] [Fintype n] [DecidableEq n] in
theorem choi_injective [Finite m] : Function.Injective
    (choi : (Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) → Matrix (m × n) (m × n) ℂ) := by
  let := Fintype.ofFinite m
  intro U V h
  ext X i j
  have hbase (a b : m) :
      U (Matrix.single a b 1) = V (Matrix.single a b 1) := by
    ext p q
    exact congrFun (congrFun h (a, p)) (b, q)
  have hx : X = ∑ a : m, ∑ b : m, X a b • Matrix.single a b (1 : ℂ) := by
    simpa using Matrix.matrix_eq_sum_single X
  calc
    U X i j = U (∑ a : m, ∑ b : m, X a b • Matrix.single a b 1) i j :=
      congrArg (fun M => U M i j) hx
    _ = V (∑ a : m, ∑ b : m, X a b • Matrix.single a b 1) i j := by
      simp only [map_sum, map_smul, hbase]
    _ = V X i j := congrArg (fun M => V M i j) hx.symm

omit [Fintype m] [Fintype n] [DecidableEq n] in
theorem choi_sum {s : Type*} [Fintype s] (f : s → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choi (∑ i, f i) = ∑ i, choi (f i) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [choi, Matrix.sum_apply]

/-- Ancillary block amplification of a linear map, in flattened coordinates. -/
def amplify (U : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix (k × m) (k × m) ℂ) :
    Matrix (k × n) (k × n) ℂ :=
  Matrix.comp k k n n ℂ (((Matrix.comp k k m m ℂ).symm X).map U)

/-- Positivity at every finite ancilla size. -/
def MatrixCP (U : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ (s : ℕ) (X : Matrix (Fin s × m) (Fin s × m) ℂ), X.PosSemidef → (amplify U X).PosSemidef

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
@[simp]
theorem amplify_apply (U : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix (k × m) (k × m) ℂ) (a b : k) (i j : n) :
    amplify U X (a,i) (b,j) = U (Matrix.of fun p q => X (a,p) (b,q)) i j := rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem amplify_reindex (U : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {s : Type*} (e : k ≃ s)
    (X : Matrix (s × m) (s × m) ℂ) :
    amplify U (X.submatrix (e.prodCongr (Equiv.refl m)) (e.prodCongr (Equiv.refl m))) =
      (amplify U X).submatrix (e.prodCongr (Equiv.refl n)) (e.prodCongr (Equiv.refl n)) := by
  ext ⟨a, b⟩ ⟨c,d⟩
  rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem MatrixCP.amplify_pos {U : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hU : MatrixCP U)
    [Finite k] (X : Matrix (k × m) (k × m) ℂ) (hX : X.PosSemidef) :
    (amplify U X).PosSemidef := by
  let := Fintype.ofFinite k
  let e := (Fintype.equivFin k).symm
  have hp := hU (Fintype.card k) _ ((posSemidef_submatrix_equiv
    (e.prodCongr (Equiv.refl m))).2 hX)
  rw [amplify_reindex U e] at hp
  exact (posSemidef_submatrix_equiv (e.prodCongr (Equiv.refl n))).1 hp

omit [Fintype m] [Fintype n] [DecidableEq n] in
theorem MatrixCP.choi_pos [Finite m] {U : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hU : MatrixCP U) :
    (choi U).PosSemidef := by
  let ω := (omega : m × m → ℂ)
  have hω := Matrix.posSemidef_vecMulVec_self_star ω
  convert hU.amplify_pos _ hω using 1
  ext ⟨a,b⟩ ⟨c,d⟩
  change U (Matrix.single a c 1) b d =
    U (Matrix.of fun i j => ω (a,i) * star (ω (c,j))) b d
  have eq : Matrix.single a c (1 : ℂ) = Matrix.of fun i j => ω (a,i) * star (ω (c,j)) := by
    ext p q
    by_cases hp : a = p <;> by_cases hq : c = q <;>
      simp [ω, omega, Matrix.one_apply, hp, hq]
  rw [eq]

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem amplify_sandwich [Fintype k] [DecidableEq k] (A B : Matrix n m ℂ)
    (X : Matrix (k × m) (k × m) ℂ) :
    amplify (sandwich A B) X =
      ((1 : Matrix k k ℂ) ⊗ₖ A) * X * ((1 : Matrix k k ℂ) ⊗ₖ B)ᴴ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  suffices h : (∑ q : m, (∑ p : m, A i p * X (a,p) (b,q)) * star (B j q)) =
      ∑ c : k, ∑ q : m, (∑ p : m, A i p * X (a,p) (c,q)) *
        star (if b = c then B j q else 0) by
    simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] using h
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem MatrixCP.sandwich [Finite n] (A : Matrix n m ℂ) :
    MatrixCP (AdiabaticPositivity.sandwich A A) := by
  intro s X hX
  rw [amplify_sandwich]
  exact hX.mul_mul_conjTranspose_same _

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem MatrixCP.sum {s : Type*} (I : Finset s) (f : s → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (h : ∀ i ∈ I, MatrixCP (f i)) : MatrixCP (∑ i ∈ I, f i) := by
  intro a X hX
  have heq : amplify (∑ i ∈ I, f i) X = ∑ i ∈ I, amplify (f i) X := by
    ext ⟨p,q⟩ ⟨r,t⟩
    simp only [amplify_apply, LinearMap.sum_apply, Matrix.sum_apply]
  rw [heq]
  exact Matrix.posSemidef_sum I fun i hi => h i hi _ _ hX

omit [DecidableEq n] in
theorem choi_kraus {U : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hU : (choi U).PosSemidef) :
    ∃ A : (m × n) → Matrix n m ℂ, U = ∑ a, sandwich (A a) (A a) := by
  classical
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hU.nonneg
  let A : (m × n) → Matrix n m ℂ := fun a => Matrix.of fun i j => star (S a (j,i))
  refine ⟨A, choi_injective ?_⟩
  rw [choi_sum, hS]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, choi_sandwich, Matrix.vecMulVec_apply, vecIn, A, Matrix.of_apply,
    Pi.star_apply, star_star]

omit [Fintype m] [Fintype n] [DecidableEq n] in
theorem matrixCP_iff_choi [Finite m] [Finite n] (U : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    MatrixCP U ↔ (choi U).PosSemidef := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  constructor
  · exact MatrixCP.choi_pos
  · intro h
    obtain ⟨A, rfl⟩ := choi_kraus h
    exact MatrixCP.sum _ _ fun a _ => MatrixCP.sandwich (A a)

end AdiabaticPositivity

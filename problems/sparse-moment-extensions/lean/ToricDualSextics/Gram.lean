import ToricDualSextics.Locus
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Gram duality and finite certificates

The Gram map takes actual multivariate polynomials as values. Pullback along
this map turns entrywise monomial consistency into a positivity certificate.
-/

open scoped BigOperators
open MvPolynomial

namespace ToricDualSextics

abbrev Exponent := Fin 3 →₀ ℕ
abbrev Form := MvPolynomial (Fin 3) ℝ
abbrev GramMatrix := Matrix (Fin 10) (Fin 10) ℝ

/-- An exponent written in the coordinate order x, y, z. -/
noncomputable def exponent (a b c : ℕ) : Exponent :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

/-- The lexicographically descending ternary cubic monomials. -/
noncomputable def cubicExponent : Fin 10 → Exponent :=
  ![exponent 3 0 0, exponent 2 1 0, exponent 2 0 1, exponent 1 2 0, exponent 1 1 1,
    exponent 1 0 2, exponent 0 3 0, exponent 0 2 1, exponent 0 1 2, exponent 0 0 3]

noncomputable def cubicMonomial (i : Fin 10) : Form :=
  monomial (cubicExponent i) 1

/-- The quadratic form of a representing matrix on lifted coordinates. -/
def quadratic (A : GramMatrix) (p : Coords ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * (p i * p j)

/-- The same quadratic form with its coordinates replaced by cubic monomials. -/
noncomputable def gram (A : GramMatrix) : Form :=
  ∑ i, ∑ j, A i j • (cubicMonomial i * cubicMonomial j)

/-- The dual Gram matrix consists of the functional's degree-six moments. -/
noncomputable def momentMatrix (L : Form →ₗ[ℝ] ℝ) : GramMatrix :=
  fun i j => L (cubicMonomial i * cubicMonomial j)

theorem gram_pairing (L : Form →ₗ[ℝ] ℝ) (A : GramMatrix) :
    L (gram A) = ∑ i, ∑ j, A i j * momentMatrix L i j := by
  simp [gram, momentMatrix, map_sum, smul_eq_mul]

/-- A Gram image of a symmetric quadratic form nonnegative on the level-four locus. -/
def InC4 (f : Form) : Prop :=
  ∃ A : GramMatrix, (∀ i j, A i j = A j i) ∧
    (∀ p : Coords ℝ, Equations p → 0 ≤ quadratic A p) ∧ gram A = f

def InDualC4 (L : Form →ₗ[ℝ] ℝ) : Prop :=
  ∀ f : Form, InC4 f → 0 ≤ L f

/-- An atomic Gram certificate implies positivity on the whole Gram image. -/
theorem atom_certificate {ι : Type*} [Fintype ι] (L : Form →ₗ[ℝ] ℝ)
    (weight : ι → ℝ) (point : ι → Coords ℝ)
    (hw : ∀ a, 0 ≤ weight a) (hp : ∀ a, Equations (point a))
    (hm : ∀ i j, momentMatrix L i j = ∑ a, weight a * (point a i * point a j)) :
    InDualC4 L := by
  rintro _ ⟨A, -, hA, rfl⟩
  rw [gram_pairing]
  simp_rw [hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 10)))
    (t := (Finset.univ : Finset ι))]
  apply Finset.sum_nonneg
  intro a _
  have hpair : (∑ i, ∑ j, A i j * (weight a * (point a i * point a j))) =
      weight a * quadratic A (point a) := by
    simp_rw [quadratic, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [Finset.sum_comm, hpair]
  exact mul_nonneg (hw a) (hA _ (hp a))

/-- The functional with prescribed values on the monomial basis. -/
noncomputable def functional (values : Exponent → ℝ) : Form →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ values).comp
    ({ toFun := AddMonoidAlgebra.coeff
       map_add' := AddMonoidAlgebra.coeff_add
       map_smul' := fun r f => AddMonoidAlgebra.coeff_smul r f } :
      Form →ₗ[ℝ] (Exponent →₀ ℝ))

theorem functional_monomial (values : Exponent → ℝ) (e : Exponent) (c : ℝ) :
    functional values (monomial e c) = c * values e := by
  change Finsupp.linearCombination ℝ values (AddMonoidAlgebra.coeff (monomial e c)) = _
  rw [← single_eq_monomial, AddMonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, smul_eq_mul]

theorem functional_matrix (values : Exponent → ℝ) (i j : Fin 10) :
    momentMatrix (functional values) i j = values (cubicExponent i + cubicExponent j) := by
  simp [momentMatrix, cubicMonomial, monomial_mul, functional_monomial]

end ToricDualSextics

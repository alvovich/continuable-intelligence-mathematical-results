import ToricDualSextics.AtomicBound
import ToricDualSextics.ProjectiveIdentification
import ToricDualSextics.Motzkin

/-! # Exact level-four certificates on the ternary sextic space -/

open Set MvPolynomial
open scoped BigOperators

namespace ToricDualSextics

abbrev Sextic := homogeneousSubmodule (Fin 3) ℝ 6

open SparseMomentExtension (ternary_exponent_degree)

private theorem cubicMonomial_homogeneous (i : Fin 10) : (cubicMonomial i).IsHomogeneous 3 := by
  apply isHomogeneous_monomial
  fin_cases i <;> norm_num [cubicExponent, ternary_exponent_degree]

private theorem prod_cubic_mem (i j : Fin 10) : cubicMonomial i * cubicMonomial j ∈ Sextic :=
  (cubicMonomial_homogeneous i).mul (cubicMonomial_homogeneous j)

private theorem gram_mem (A : GramMatrix) : gram A ∈ Sextic := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (prod_cubic_mem i j)

private noncomputable def extendSextic (L : Sextic →ₗ[ℝ] ℝ) : Form →ₗ[ℝ] ℝ :=
  L.comp ((homogeneousComponent 6).codRestrict Sextic (homogeneousComponent_mem 6))

private theorem extendSextic_apply (L : Sextic →ₗ[ℝ] ℝ) (f : Form) (hf : f ∈ Sextic) :
    extendSextic L f = L ⟨f, hf⟩ := by
  change L ⟨homogeneousComponent 6 f, _⟩ = L ⟨f, hf⟩
  exact congrArg L (Subtype.ext (homogeneousComponent_eq_self hf))

noncomputable def sexticMomentMatrix (L : Sextic →ₗ[ℝ] ℝ) : GramMatrix :=
  fun i j => L ⟨cubicMonomial i * cubicMonomial j, prod_cubic_mem i j⟩

def InSexticDualC4 (L : Sextic →ₗ[ℝ] ℝ) : Prop :=
  ∀ f : Sextic, InC4 f.val → 0 ≤ L f

private theorem momentMatrix_extendSextic (L : Sextic →ₗ[ℝ] ℝ) :
    momentMatrix (extendSextic L) = sexticMomentMatrix L :=
  Matrix.ext fun i j => extendSextic_apply _ _ (prod_cubic_mem i j)

private theorem inDual_extendSextic (L : Sextic →ₗ[ℝ] ℝ) :
    InDualC4 (extendSextic L) ↔ InSexticDualC4 L := by
  constructor
  · intro h f hf
    simpa only [extendSextic_apply L f.val f.property] using h f.val hf
  · rintro h _ ⟨A, hA, hpos, rfl⟩
    rw [extendSextic_apply L (gram A) (gram_mem A)]
    exact h ⟨gram A, gram_mem A⟩ ⟨A, hA, hpos, rfl⟩

/-- The 46-atom criterion applies to functionals on exactly the sextic subspace. -/
theorem sexticDualC4_iff_atomic46 (L : Sextic →ₗ[ℝ] ℝ) :
    InSexticDualC4 L ↔ Atomic46 (sexticMomentMatrix L) := by
  rw [← inDual_extendSextic, dualC4_iff_atomic46, momentMatrix_extendSextic]

open RealAlgebraicEffective in
theorem exists_sextic_dual_decision (L : Sextic →ₗ[ℝ] ℝ)
    (h : ∀ i j, IsAlgebraic ℚ (sexticMomentMatrix L i j)) :
    ∃ m : Fin 10 → Fin 10 → AlgebraicCode.Code,
      (∀ i j, AlgebraicCode.value (m i j) = sexticMomentMatrix L i j) ∧
      (decideAtomic46 m = true ↔ InSexticDualC4 L) := by
  simpa only [momentMatrix_extendSextic, inDual_extendSextic] using
    exists_algebraic_dual_decision (extendSextic L)
      (by simpa only [momentMatrix_extendSextic] using h)

open RealAlgebraicEffective in
theorem rational_sextic_dual_decision (L : Sextic →ₗ[ℝ] ℝ)
    (m : Fin 10 → Fin 10 → ℚ)
    (hm : ∀ i j, (m i j : ℝ) = sexticMomentMatrix L i j) :
    decideAtomic46 (fun i j => AlgebraicCode.rational (m i j)) = true ↔
      InSexticDualC4 L := by
  rw [← inDual_extendSextic]
  apply decideDualC4_correct
  intro i j
  have h := congrFun (congrFun (momentMatrix_extendSextic L) i) j
  rw [AlgebraicCode.value_rational, h]
  exact hm i j

private theorem motzkin_mem : motzkin ∈ Sextic := by
  apply IsHomogeneous.sub
  · apply IsHomogeneous.add
    · apply IsHomogeneous.add <;> apply isHomogeneous_monomial <;>
        norm_num [ternary_exponent_degree]
    · apply isHomogeneous_monomial
      norm_num [ternary_exponent_degree]
  · apply isHomogeneous_monomial
    norm_num [ternary_exponent_degree]

noncomputable def sexticSeparator : Sextic →ₗ[ℝ] ℝ :=
  separator.comp (homogeneousSubmodule (Fin 3) ℝ 6).subtype

private def rationalValue (i j k : ℕ) : ℚ :=
  match i, j, k with
  | 6, 0, 0 | 4, 2, 0 | 4, 0, 2 => 1
  | 2, 4, 0 => 1049 / 1024
  | 2, 2, 2 => 261 / 256
  | 2, 0, 4 => 65 / 64
  | 0, 6, 0 => 1099 / 1024
  | 0, 4, 2 => (261 / 256)^2 + 10215 / 1048576
  | 0, 2, 4 => (261 / 256) * (65 / 64) + 5175 / 1048576
  | 0, 0, 6 => (65 / 64)^2 + (5175 / 1048576)^2 / (10215 / 1048576)
  | _, _, _ => 0

theorem sexticSeparator_rational (e : Exponent) (he : e.degree = 6) :
    ∃ r : ℚ, sexticSeparator ⟨monomial e 1, isHomogeneous_monomial _ he⟩ = (r : ℝ) := by
  refine ⟨rationalValue (e 0) (e 1) (e 2), ?_⟩
  change functional values (monomial e 1) = _
  rw [functional_monomial, one_mul]
  have h (i j k : ℕ) :
      (match i, j, k with
       | 6, 0, 0 | 4, 2, 0 | 4, 0, 2 => 1
       | 2, 4, 0 => C
       | 2, 2, 2 => A
       | 2, 0, 4 => B
       | 0, 6, 0 => 1099 / 1024
       | 0, 4, 2 => A ^ 2 + R
       | 0, 2, 4 => A * B + H
       | 0, 0, 6 => B ^ 2 + H ^ 2 / R
       | _, _, _ => (0 : ℝ)) = (rationalValue i j k : ℝ) := by
    unfold rationalValue
    split <;> norm_num [A, B, C, a, b, residual_values.1, residual_values.2]
  exact h (e 0) (e 1) (e 2)

theorem sexticSeparator_inDualC4 : InSexticDualC4 sexticSeparator :=
  fun f hf => separator_in_dual f.val hf

theorem sexticSeparator_motzkin_value :
    sexticSeparator ⟨motzkin, motzkin_mem⟩ = -44107 / 238026752 :=
  motzkin_value

theorem sexticSeparator_no_positive_measure {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (nodes : α → Fin 3 → ℝ) :
    ¬ ∀ f : Sextic, sexticSeparator f = ∫ x, eval (nodes x) f.val ∂μ :=
  fun h ↦ no_positive_measure_representation μ nodes (h ⟨motzkin, motzkin_mem⟩)

private theorem point_ne_zero (k : Atom) : point k ≠ 0 := by
  intro hk
  rcases k with ⟨w, s, t⟩ | k
  · have h := congrFun hk (0 : Fin 10)
    norm_num [point, signedPoint, prefixVector] at h
  · have h := congrFun hk (7 : Fin 10)
    change (1 : ℝ) = 0 at h
    exact one_ne_zero h

theorem sexticSeparator_nine_unit_atoms :
    Fintype.card Atom = 9 ∧
      ∃ w : Atom → ℝ, ∃ p : Atom → Coords ℝ,
        (∀ k, 0 < w k) ∧ (∀ k, p k ∈ unitLocus) ∧
        ∀ i j, sexticMomentMatrix sexticSeparator i j = ∑ k, w k * (p k i * p k j) := by
  refine ⟨by decide, ?_⟩
  choose r hr p hp hpr using fun k => exists_positive_unit_scale
    (point_equations k) (point_ne_zero k)
  refine ⟨fun k => weight k * r k ^ 2, p, ?_, hp, ?_⟩
  · intro k
    have hw : 0 < weight k := by
      rcases k with j | j
      · norm_num [weight]
      · exact residual_pos
    exact mul_pos hw (sq_pos_of_pos (hr k))
  · intro i j
    change momentMatrix separator i j = _
    rw [certificate_matrix]
    apply Finset.sum_congr rfl
    intro k _
    rw [← hpr k]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The affine and projective loci, the exact dual membership test and the separating value
use the same level-four coordinates. The rational and algebraic algorithms are certified
by the two decision theorems above. -/
theorem ternary_sextic_atomic_dual_exact :
    (∀ p : Coords ℂ, p ∈ complexProjectiveClosureCone ↔ Equations p) ∧
    (∀ p : Coords ℂ, p ∈ closure (RawPrefix : Set (Coords ℂ)) ↔ Equations p) ∧
    (∀ p : Coords ℝ, p ∈ closure (RawPrefix : Set (Coords ℝ)) ↔ Equations p) ∧
    (∀ L : Sextic →ₗ[ℝ] ℝ, InSexticDualC4 L ↔ Atomic46 (sexticMomentMatrix L)) ∧
    (Module.finrank ℝ (Submodule.span ℝ (liftedAtom '' unitLocus)) = 46) ∧
    InSexticDualC4 sexticSeparator ∧
    sexticSeparator ⟨motzkin, motzkin_mem⟩ = -44107 / 238026752 :=
  ⟨complexProjectiveClosureCone_iff_equations, complex_locus, real_locus,
    sexticDualC4_iff_atomic46, dimension_lifted_atom_span, sexticSeparator_inDualC4,
    sexticSeparator_motzkin_value⟩

end ToricDualSextics

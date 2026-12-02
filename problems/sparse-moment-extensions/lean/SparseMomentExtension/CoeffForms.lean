import SparseMomentExtension.LexSection
import Mathlib.Topology.Algebra.Module.TopDualPairing

/-!
# Coordinates for the full forms and their retained monomial products
-/

open MvPolynomial Set Finset
open scoped BigOperators

namespace SparseMomentExtension

variable {κ : Type*} [Fintype κ]

/-- All exponents of one fixed homogeneous degree. -/
def FormExponent (κ : Type*) [Fintype κ] (D : ℕ) :=
  {α : κ →₀ ℕ // α.degree = D}

instance (D : ℕ) : Finite (FormExponent κ D) := by
  classical
  let encode (α : FormExponent κ D) (j : κ) : Fin (D + 1) := ⟨α.val j, by
    have he : (∑ i, α.val i) = D := (Finsupp.degree_eq_sum _).symm.trans α.property
    have hb : α.val j ≤ ∑ i, α.val i :=
      Finset.single_le_sum (fun i _ ↦ Nat.zero_le (α.val i)) (Finset.mem_univ j)
    omega⟩
  exact Finite.of_injective encode (fun α β h ↦ Subtype.ext (Finsupp.ext fun j ↦
    congrArg Fin.val (congrFun h j)))

/-- Coefficient coordinates for the degree-`D` forms. -/
abbrev FormCoords (κ : Type*) [Fintype κ] (D : ℕ) := FormExponent κ D → ℝ

/-- Assemble a polynomial from finitely many distinct exponent coefficients. -/
noncomputable def polynomialOf {I : Type*} [Fintype I] (exp : I → κ →₀ ℕ) :
    (I → ℝ) →ₗ[ℝ] MvPolynomial κ ℝ where
  toFun c := ∑ i, monomial (exp i) (c i)
  map_add' a b := by simp [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a b := by simp [Pi.smul_apply, Finset.smul_sum, smul_monomial]

omit [Fintype κ] in
theorem polynomialOf_coeff {I : Type*} [Fintype I] (exp : I → κ →₀ ℕ)
    (hexp : Function.Injective exp) (c : I → ℝ) (i : I) :
    coeff (exp i) (polynomialOf exp c) = c i := by
  classical
  change coeff (exp i) (∑ j, monomial (exp j) (c j)) = c i
  rw [coeff_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hune : exp j ≠ exp i := fun he ↦ hj (hexp he)
    simp [coeff_monomial, hune]
  · simp

omit [Fintype κ] in
theorem polynomialOf_injective {I : Type*} [Fintype I] {exp : I → κ →₀ ℕ}
    (hexp : Function.Injective exp) : Function.Injective (polynomialOf exp) := by
  intro c d h
  ext i
  have he := congrArg (coeff (exp i)) h
  rwa [polynomialOf_coeff exp hexp, polynomialOf_coeff exp hexp] at he

/-- The coordinate representation ranges over exactly the homogeneous submodule. -/
theorem formCoords_range (D : ℕ) [Fintype (FormExponent κ D)] :
    (polynomialOf (fun i : FormExponent κ D ↦ i.val)).range = homogeneousSubmodule κ ℝ D := by
  classical
  ext f
  constructor
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ (fun i _ ↦ isHomogeneous_monomial (c i) i.property)
  · intro hf
    change f.IsHomogeneous D at hf
    refine ⟨fun i ↦ coeff i.val f, ?_⟩
    ext α
    by_cases hd : α.degree = D
    · have he := polynomialOf_coeff (fun i : FormExponent κ D ↦ i.val)
        Subtype.val_injective (fun i ↦ coeff i.val f) ⟨α, hd⟩
      exact he
    · have hleft : coeff α (polynomialOf (fun i : FormExponent κ D ↦ i.val)
          (fun i ↦ coeff i.val f)) = 0 := by
        change coeff α (∑ i : FormExponent κ D, monomial i.val (coeff i.val f)) = 0
        rw [coeff_sum]
        apply Finset.sum_eq_zero
        intro i _
        have hdiff : i.val ≠ α := fun he ↦ hd (he ▸ i.property)
        simp [coeff_monomial, hdiff]
      rw [hleft, hf.coeff_eq_zero hd]

omit [Fintype κ] in
theorem polynomialOf_single {I : Type*} [Fintype I] [DecidableEq I]
    (exp : I → κ →₀ ℕ) (i : I) :
    polynomialOf exp (Pi.single i 1) = monomial (exp i) 1 := by
  change (∑ j, monomial (exp j) (Pi.single i (1 : ℝ) j)) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

section Retained

variable [LinearOrder κ]

/-- The degree of the products of two cutoff-degree monomials. -/
def doubledDegree (a : κ → ℕ) := (∑ j, a j) + ∑ j, a j

/-- Finsupp exponent corresponding to one retained coordinate. -/
noncomputable def retainedFinsupp (a : κ → ℕ) (i : PrefixExponent a) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm i.val

theorem retainedFinsupp_degree (a : κ → ℕ) (i : PrefixExponent a) :
    (retainedFinsupp a i).degree = ∑ j, a j := by
  rw [Finsupp.degree_eq_sum]
  change (∑ j, (Finsupp.equivFunOnFinite.symm i.val : κ → ℕ) j) = ∑ j, a j
  rw [show (Finsupp.equivFunOnFinite.symm i.val : κ → ℕ) = i.val from
    Finsupp.equivFunOnFinite.apply_symm_apply _]
  exact prefix_degree i.property

/-- An exponent occurs in the retained product span exactly when it is such a product. -/
def IsRetainedProduct (a : κ → ℕ) (i : FormExponent κ (doubledDegree a)) : Prop :=
  ∃ u v : PrefixExponent a, i.val = retainedFinsupp a u + retainedFinsupp a v

/-- Index of each distinct retained product monomial. -/
abbrev ProductExponent (a : κ → ℕ) := {i // IsRetainedProduct a i}

/-- Coefficients on the actual retained span. -/
abbrev ProductCoords (a : κ → ℕ) := ProductExponent a → ℝ

/-- Coordinate inclusion of the sparse coefficients into the full homogeneous column. -/
noncomputable def insertProductCoords (a : κ → ℕ) :
    ProductCoords a →ₗ[ℝ] FormCoords κ (doubledDegree a) := by
  classical
  exact {
    toFun := fun y i ↦ if h : IsRetainedProduct a i then y ⟨i, h⟩ else 0
    map_add' y z := by ext i; by_cases hi : IsRetainedProduct a i <;> simp [hi]
    map_smul' c y := by ext i; by_cases hi : IsRetainedProduct a i <;> simp [hi] }

theorem polynomial_insertProductCoords (a : κ → ℕ)
    [Fintype (FormExponent κ (doubledDegree a))] [Fintype (ProductExponent a)]
    (y : ProductCoords a) :
    polynomialOf (fun i : FormExponent κ (doubledDegree a) ↦ i.val) (insertProductCoords a y) =
      polynomialOf (fun i : ProductExponent a ↦ i.val.val) y := by
  classical
  let terms (x : FormExponent κ (doubledDegree a)) :=
    monomial x.val (insertProductCoords a y x)
  let support := Finset.univ.filter (IsRetainedProduct a)
  change (∑ i, terms i) = ∑ i : ProductExponent a, monomial i.val.val (y i)
  rw [← Finset.sum_subset (s₁ := support) (Finset.subset_univ support) (f := terms) (by
    intro i _ hi
    have h : ¬IsRetainedProduct a i := fun h ↦ hi (by simp [support, h])
    simp [terms, insertProductCoords, h])]
  rw [Finset.sum_subtype (p := IsRetainedProduct a) support (by simp [support]) terms]
  exact Finset.sum_congr rfl (fun i _ ↦ by simp [terms, insertProductCoords, i.property])

theorem productCoords_range (a : κ → ℕ) [Fintype (LexMonomialIndex a)]
    [Fintype (ProductExponent a)] :
    (polynomialOf (fun i : ProductExponent a ↦ i.val.val)).range =
      retainedSpan (lexMonomial a) (lexRetained a) := by
  classical
  let B := polynomialOf (fun i : ProductExponent a ↦ i.val.val)
  let span := retainedSpan (lexMonomial a) (lexRetained a)
  change B.range = span
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    change (∑ i : ProductExponent a, monomial i.val.val (y i)) ∈ span
    apply Submodule.sum_mem
    intro i _
    obtain ⟨u, v, hu⟩ := i.property
    have hmul : lexMonomial a (.inl u) * lexMonomial a (.inl v) =
        monomial i.val.val 1 := by
      rw [hu]
      change monomial (retainedFinsupp a u) (1 : ℝ) * monomial (retainedFinsupp a v) 1 = _
      rw [monomial_mul, one_mul]
    have hspan : monomial i.val.val (1 : ℝ) ∈ span := by
      rw [← hmul]
      exact Submodule.subset_span
        ⟨.inl u, by simp [lexRetained], .inl v, by simp [lexRetained], rfl⟩
    simpa [smul_monomial] using Submodule.smul_mem span (y i) hspan
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, j, hj, rfl⟩
    have hi' : ∃ u, i = Sum.inl u := by simpa [lexRetained] using hi
    have hj' : ∃ v, j = Sum.inl v := by simpa [lexRetained] using hj
    obtain ⟨u, rfl⟩ := hi'
    obtain ⟨v, rfl⟩ := hj'
    let e : ProductExponent a := ⟨⟨retainedFinsupp a u + retainedFinsupp a v, by
      simp [doubledDegree, retainedFinsupp_degree]⟩, ⟨u, v, rfl⟩⟩
    refine ⟨Pi.single e 1, ?_⟩
    rw [show B (Pi.single e 1) = monomial e.val.val 1 from polynomialOf_single _ _]
    change _ = monomial (retainedFinsupp a u) (1 : ℝ) * monomial (retainedFinsupp a v) 1
    rw [monomial_mul, one_mul]

end Retained

end SparseMomentExtension

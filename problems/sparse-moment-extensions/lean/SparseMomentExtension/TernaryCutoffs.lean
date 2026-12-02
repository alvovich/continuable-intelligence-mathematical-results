import SparseMomentExtension.LastPure
import SparseMomentExtension.LevelSevenSection

/-!
# The actual ternary sextic and octic cutoffs
-/

open MvPolynomial Set
open scoped BigOperators

namespace SparseMomentExtension

/-- The last retained cubic at sextic level four is y cubed. -/
def sexticCutoff : Fin 3 → ℕ := ![0, 3, 0]

/-- The last retained quartic at octic level seven is x times z cubed. -/
def octicCutoff : Fin 3 → ℕ := ![1, 0, 3]

theorem ternary_total (x : Fin 3 → ℕ) : (∑ i, x i) = x 0 + x 1 + x 2 := by
  simp [Fin.sum_univ_succ, Nat.add_assoc]

theorem sexticCutoff_degree : (∑ j, sexticCutoff j) = 3 := by
  simp [ternary_total, sexticCutoff, Fin.isValue]

theorem octicCutoff_degree : (∑ j, octicCutoff j) = 4 := by
  simp [ternary_total, octicCutoff, Fin.isValue]

theorem sexticPrefix_iff (x : Fin 3 → ℕ) (hx : (∑ j, x j) = 3) :
    IsLexPrefix sexticCutoff x ↔ 0 < x 0 ∨ x = sexticCutoff := by
  constructor
  · rintro (rfl | ⟨t, hp, he, _⟩)
    · exact Or.inr rfl
    · left
      rw [ternary_total] at hx
      fin_cases t
      · simpa [sexticCutoff, Fin.isValue] using he
      · simp [sexticCutoff, Fin.isValue] at he
        omega
      · have hp₁ := hp 1 (by decide)
        simp [sexticCutoff, Fin.isValue] at hp₁ he
        omega
  · rintro (h | rfl)
    · refine Or.inr ⟨0, ?_, ?_, hx.trans sexticCutoff_degree.symm⟩
      · intro j hj
        exact False.elim (not_lt_of_ge (Fin.zero_le j) hj)
      · simpa [sexticCutoff, Fin.isValue] using h
    · exact Or.inl rfl

theorem octicPrefix_iff (x : Fin 3 → ℕ) (hx : (∑ j, x j) = 4) :
    IsLexPrefix octicCutoff x ↔ 0 < x 0 := by
  constructor
  · rintro (rfl | ⟨t, hp, he, _⟩)
    · decide
    · fin_cases t
      · simp [octicCutoff, Fin.isValue] at he
        omega
      · have hzero := hp 0 (by decide)
        simp [octicCutoff, Fin.isValue] at hzero
        omega
      · have hzero := hp 0 (by decide)
        simp [octicCutoff, Fin.isValue] at hzero
        omega
  · intro h
    have hdeg := hx.trans octicCutoff_degree.symm
    by_cases h0 : x 0 = 1
    · by_cases h1 : x 1 = 0
      · left
        rw [ternary_total] at hx
        have h2 : x 2 = 3 := by omega
        ext j
        fin_cases j <;> simp [octicCutoff, Fin.isValue, h0, h1, h2]
      · refine Or.inr ⟨1, ?_, ?_, hdeg⟩
        · intro j hj
          have he : j = 0 := by
            apply Fin.ext
            have hlt : j.val < 1 := hj
            omega
          subst j
          simpa [octicCutoff, Fin.isValue] using h0
        · simpa [octicCutoff, Fin.isValue] using Nat.pos_of_ne_zero h1
    · refine Or.inr ⟨0, ?_, ?_, hdeg⟩
      · intro j hj
        exact False.elim (not_lt_of_ge (Fin.zero_le j) hj)
      · simp [octicCutoff, Fin.isValue]
        omega

theorem ternary_exponent_fn (p q r : ℕ) :
    (ToricDualSextics.exponent p q r : Fin 3 → ℕ) = ![p, q, r] := by
  ext i
  fin_cases i <;> simp [ToricDualSextics.exponent, Fin.isValue]

theorem ternary_exponent_eval (p q r : ℕ) (x : Point) :
    (∏ i : Fin 3, x i ^ ToricDualSextics.exponent p q r i) = monomial p q r x := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp [ternary_exponent_fn, monomial, Fin.isValue, mul_assoc]

theorem ternary_powers_of_tuple (x : Fin 3 → ℕ) :
    Finsupp.equivFunOnFinite.symm x = powers (x 0, x 1, x 2) := by
  apply Finsupp.equivFunOnFinite.injective
  rw [Finsupp.equivFunOnFinite.apply_symm_apply]
  change x = (ToricDualSextics.exponent (x 0) (x 1) (x 2) : Fin 3 → ℕ)
  rw [ternary_exponent_fn]
  ext j
  fin_cases j <;> simp [Fin.isValue]

/-- An octic monomial with at least two factors of x is one of the retained products. -/
theorem octic_isRetainedProduct (p q r : ℕ) (h : p + q + r = 6) :
    ∃ i : ProductExponent octicCutoff, i.val.val = powers (p + 2, q, r) := by
  let x : Fin 3 → ℕ := ![p, q, r]
  obtain ⟨y, hy, _, hySum⟩ := allocate_degree Finset.univ x 3 (by simp [ternary_total, x, h])
  let z j := x j - y j
  have he (j : Fin 3) : y j + z j = x j := Nat.add_sub_of_le (hy j)
  have hzSum : (∑ j, z j) = 3 := by
    have hs : (∑ j, y j) + ∑ j, z j = ∑ j, x j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ ↦ he j)
    have hxSum : (∑ j, x j) = 6 := by simpa [ternary_total, x, Fin.isValue] using h
    omega
  let u : Fin 3 → ℕ := ![y 0 + 1, y 1, y 2]
  let v : Fin 3 → ℕ := ![z 0 + 1, z 1, z 2]
  have hu : IsLexPrefix octicCutoff u := by
    apply (octicPrefix_iff u ?_).mpr
    · simp [u, Fin.isValue]
    · rw [ternary_total] at hySum
      simp [u, ternary_total, Fin.isValue]
      omega
  have hv : IsLexPrefix octicCutoff v := by
    apply (octicPrefix_iff v ?_).mpr
    · simp [v, Fin.isValue]
    · rw [ternary_total] at hzSum
      simp [v, ternary_total, Fin.isValue]
      omega
  let F : FormExponent (Fin 3) (doubledDegree octicCutoff) := ⟨powers (p + 2, q, r), by
    rw [doubledDegree, octicCutoff_degree, Finsupp.degree_eq_sum, ternary_total]
    simp [powers, ternary_exponent_fn, Fin.isValue]
    omega⟩
  refine ⟨⟨F, ⟨⟨u, hu⟩, ⟨v, hv⟩, ?_⟩⟩, rfl⟩
  apply Finsupp.equivFunOnFinite.injective
  change (ToricDualSextics.exponent (p + 2) q r : Fin 3 → ℕ) =
    ((Finsupp.equivFunOnFinite.symm u : Fin 3 →₀ ℕ) : Fin 3 → ℕ) +
    ((Finsupp.equivFunOnFinite.symm v : Fin 3 →₀ ℕ) : Fin 3 → ℕ)
  rw [ternary_exponent_fn,
    show ((Finsupp.equivFunOnFinite.symm u : Fin 3 →₀ ℕ) : Fin 3 → ℕ) = u from
      Finsupp.equivFunOnFinite.apply_symm_apply _,
    show ((Finsupp.equivFunOnFinite.symm v : Fin 3 →₀ ℕ) : Fin 3 → ℕ) = v from
      Finsupp.equivFunOnFinite.apply_symm_apply _]
  ext j
  have h' := he j
  fin_cases j <;> simp [u, v, x, Fin.isValue] at * <;> omega

end SparseMomentExtension

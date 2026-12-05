import PentablockDilation.Statement

/-!
# The polynomial calculus of a commuting tuple
-/

set_option autoImplicit false

open Set

namespace PentablockDilation

universe u v

variable {d : ℕ}

/-- In a commutative algebra `polyEval` is `MvPolynomial.aeval`. -/
theorem polyEval_eq_aeval {A : Type u} [CommRing A] [Algebra ℂ A] (T : Fin d → A)
    (p : MvPolynomial (Fin d) ℂ) : polyEval T p = MvPolynomial.aeval T p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [polyEval, monomialAt, List.prod_ofFn, Algebra.smul_def]

/-- At a point of `ℂᵈ` the value is the value of the polynomial. -/
theorem polyEval_point (z : Fin d → ℂ) (p : MvPolynomial (Fin d) ℂ) :
    polyEval z p = MvPolynomial.eval z p := by
  rw [polyEval_eq_aeval, MvPolynomial.aeval_eq_eval]

theorem map_monomialAt {A : Type u} {B : Type v} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (T : Fin d → A) (α : Fin d → ℕ) :
    φ (monomialAt T α) = monomialAt (fun i => φ (T i)) α := by
  simp only [monomialAt, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp

theorem map_polyEval {A : Type u} {B : Type v} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (T : Fin d → A) (p : MvPolynomial (Fin d) ℂ) :
    φ (polyEval T p) = polyEval (fun i => φ (T i)) p := by
  simp only [polyEval, map_sum, map_smul, map_monomialAt]

section Commuting

variable {A : Type u} [Ring A] [Algebra ℂ A] (T : Fin d → A)

/-- For commuting entries the polynomial calculus is multiplicative. -/
theorem exists_algHom_eq_polyEval (hT : ∀ i j, Commute (T i) (T j)) :
    ∃ φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A, ∀ p, φ p = polyEval T p := by
  have hc : IsMulCommutative (Algebra.adjoin ℂ (range T)) := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hT i j
  let S := Algebra.adjoin ℂ (range T)
  let _ : CommRing S := { (inferInstance : Ring S) with mul_comm := fun a b => hc.is_comm.comm a b }
  let T' : Fin d → S := fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨S.val.comp (MvPolynomial.aeval T'), fun p => ?_⟩
  rw [AlgHom.comp_apply, ← polyEval_eq_aeval, map_polyEval]
  rfl

theorem polyEval_mul (hT : ∀ i j, Commute (T i) (T j)) (p q : MvPolynomial (Fin d) ℂ) :
    polyEval T (p * q) = polyEval T p * polyEval T q := by
  obtain ⟨φ, hφ⟩ := exists_algHom_eq_polyEval T hT
  simp only [← hφ, map_mul]

theorem polyEval_add (hT : ∀ i j, Commute (T i) (T j)) (p q : MvPolynomial (Fin d) ℂ) :
    polyEval T (p + q) = polyEval T p + polyEval T q := by
  obtain ⟨φ, hφ⟩ := exists_algHom_eq_polyEval T hT
  simp only [← hφ, map_add]

theorem polyEval_monomial (α : Fin d →₀ ℕ) (c : ℂ) :
    polyEval T (MvPolynomial.monomial α c) = c • monomialAt T α := by
  classical
  by_cases hc : c = 0
  · simp [polyEval, hc]
  · simp [polyEval, MvPolynomial.support_monomial, hc]

theorem polyEval_C (c : ℂ) : polyEval T (MvPolynomial.C c) = c • (1 : A) := by
  rw [← MvPolynomial.monomial_zero', polyEval_monomial]
  simp [monomialAt]

theorem polyEval_one : polyEval T 1 = 1 := by
  have := polyEval_C T 1
  simpa using this

theorem polyEval_X (i : Fin d) : polyEval T (MvPolynomial.X i) = T i := by
  rw [MvPolynomial.X, polyEval_monomial, one_smul, monomialAt]
  have h : (List.ofFn fun k => T k ^ (Finsupp.single i 1 : Fin d →₀ ℕ) k)
      = (List.ofFn fun k => if k = i then T i else 1) := by
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · rw [Finsupp.single_eq_of_ne hk]; simp [hk]
  rw [h]
  have key : ∀ (n : ℕ) (j : Fin n) (a : A),
      (List.ofFn fun k => if k = j then a else 1).prod = a := by
    intro n
    induction n with
    | zero => exact fun j => j.elim0
    | succ n ih =>
      intro j a
      rw [List.ofFn_succ, List.prod_cons]
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [Fin.succ_ne_zero]
      · have : ∀ k : Fin n, (if k.succ = j.succ then a else 1) = if k = j then a else 1 := by
          intro k; simp [Fin.succ_inj]
        simp only [this, ih]
        rw [if_neg (Fin.succ_ne_zero j).symm, one_mul]
  exact key d i (T i)

end Commuting

end PentablockDilation

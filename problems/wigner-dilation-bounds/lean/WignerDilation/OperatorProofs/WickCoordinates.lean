import WignerDilation.OperatorProofs.WickPairCount
import WignerDilation.OperatorProofs.GaussianMonomial

namespace WignerDilation.OperatorProofs

open Equiv MeasureTheory ProbabilityTheory

private theorem involutive_of_isWickPair {D : Type*} {sigma : Perm D} (h : IsWickPair sigma) :
    Function.Involutive sigma := by
  intro x
  have h' := congrArg (fun f : Perm D ↦ f x) h.1
  simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using h'

private theorem isWickPair_of_involutive {D : Type*} (f : D → D) (hf : Function.Involutive f)
    (hfix : ∀ x, f x ≠ x) : IsWickPair (hf.toPerm f) := by
  refine ⟨?_, hfix⟩
  ext x
  simpa only [pow_two, Perm.mul_apply, Function.Involutive.coe_toPerm, Perm.one_apply] using hf x

private def restrictWickPair {D I : Type*} (c : D → I)
    (sigma : {sigma : Perm D // IsWickPair sigma ∧ ∀ x, c (sigma x) = c x}) (i : I) :
    {t : Perm {x : D // c x = i} // IsWickPair t} := by
  let f (x : {x : D // c x = i}) : {x : D // c x = i} :=
    ⟨sigma.1 x.1, (sigma.2.2 x.1).trans x.2⟩
  have hf : Function.Involutive f := fun x ↦
    Subtype.ext (involutive_of_isWickPair sigma.2.1 x.1)
  exact ⟨hf.toPerm f,
    isWickPair_of_involutive f hf (fun x eq ↦ sigma.2.1.2 x.1 (congrArg Subtype.val eq))⟩

private def joinWickPair {D I : Type*} (c : D → I)
    (sigma : ∀ i : I, {t : Perm {x : D // c x = i} // IsWickPair t}) :
    {t : Perm D // IsWickPair t ∧ ∀ x, c (t x) = c x} := by
  let f (x : D) : D := ((sigma (c x)).1 ⟨x, rfl⟩).1
  have hc (x : D) : c (f x) = c x := ((sigma (c x)).1 ⟨x, rfl⟩).2
  have hf : Function.Involutive f := by
    intro x
    have h := congrArg Subtype.val (involutive_of_isWickPair (sigma (c x)).2 ⟨x, rfl⟩)
    unfold f at h ⊢
    generalize ((sigma (c x)).1 ⟨x, rfl⟩) = y at h ⊢
    cases y with
    | mk y hy =>
      dsimp only
      -- The dependent index of the matching of a fiber agrees with the original color.
      have haux : ∀ (i : I) (hi : c y = i),
          ((sigma (c y)).1 ⟨y, rfl⟩).1 = ((sigma i).1 ⟨y, hi⟩).1 := by
        intro i hi
        subst i
        rfl
      exact (haux _ hy).trans h
  have hfix (x : D) : f x ≠ x := by
    intro eq
    exact (sigma (c x)).2.2 ⟨x, rfl⟩ (Subtype.ext eq)
  exact ⟨hf.toPerm f, isWickPair_of_involutive f hf hfix, hc⟩

/-- A compatible pairing decomposes into independent perfect pairings in the coordinate fibers. -/
def wickPairFiberEquiv {D I : Type*} (c : D → I) :
    {sigma : Perm D // IsWickPair sigma ∧ ∀ x, c (sigma x) = c x} ≃
      (∀ i : I, {t : Perm {x : D // c x = i} // IsWickPair t}) where
  toFun sigma := restrictWickPair c sigma
  invFun := joinWickPair c
  left_inv sigma := by
    apply Subtype.ext
    ext x
    rfl
  right_inv sigma := by
    funext i
    apply Subtype.ext
    ext x
    rcases x with ⟨x, hx⟩
    change ((sigma (c x)).1 ⟨x, rfl⟩).1 = ((sigma i).1 ⟨x, hx⟩).1
    subst i
    rfl

/-- Wick's rule for a monomial in independent normalized real Gaussian coordinates. -/
theorem integral_prod_gaussian_coordinates {Ω D I : Type*} [MeasurableSpace Ω]
    [Fintype D] [Finite I] {μ : Measure Ω} (X : I → Ω → ℝ) (c : D → I)
    (hInd : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) :
    ∫ ω, ∏ e, X (c e) ω ∂μ =
      (Nat.card {sigma : Perm D // IsWickPair sigma ∧ ∀ x, c (sigma x) = c x} : ℝ) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let k (i : I) := Fintype.card {x : D // c x = i}
  have hprod (ω : Ω) : (∏ e, X (c e) ω) = ∏ i, X i ω ^ k i := by
    rw [← Finset.prod_fiberwise Finset.univ c (fun e ↦ X (c e) ω)]
    apply Finset.prod_congr rfl
    intro i _
    have hk : (Finset.univ.filter (fun e : D ↦ c e = i)).card = k i := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (by simp)
    rw [← hk, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro e he
    rw [(Finset.mem_filter.mp he).2]
  simp_rw [hprod]
  rw [integral_gaussian_monomial hInd hX k, Nat.card_congr (wickPairFiberEquiv c)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Nat.card_eq_fintype_card, card_isWickPair]
  split_ifs <;> simp [k]

end WignerDilation.OperatorProofs

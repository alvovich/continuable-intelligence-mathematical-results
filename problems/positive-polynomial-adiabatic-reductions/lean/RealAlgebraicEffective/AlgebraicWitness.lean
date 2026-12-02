import RealAlgebraicQE.Semialgebraic
import RealAlgebraicEffective.SignSampling
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Algebraic witnesses in all finite dimensions

Projection is the existing complete QE theorem. Lifting uses the existing one-variable
same-sign theorem over the relative algebraic closure of the original coefficient field.
Previously fixed coordinates are preserved. This proves existence, not encoded root extraction.
-/

namespace RealAlgebraicEffective

noncomputable section
open RealAlgebraicQE
open RealAlgebraicEffective.SignSampling

namespace Witness

variable {K : Type*} [Field K] [Algebra K ℝ] {n : ℕ}

noncomputable def atoms : PolynomialFormula K n → Finset (MvPolynomial (Fin n) K)
  | .lt p | .eq p => {p}
  | .fals => ∅
  | .imp p q => by classical exact atoms p ∪ atoms q

theorem holds_of_same_signs (p : PolynomialFormula K n) (x y : Fin n → ℝ)
    (h : ∀ a ∈ (atoms p), SignType.sign (a.eval₂ (algebraMap K ℝ) x) =
      SignType.sign (a.eval₂ (algebraMap K ℝ) y)) : p.Holds x ↔ p.Holds y := by
  classical
  induction p with
  | lt p =>
    have he := h p (by simp [atoms])
    change _ < 0 ↔ _ < 0
    rw [← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, he]
  | eq p =>
    have he := h p (by simp [atoms])
    change _ = 0 ↔ _ = 0
    exact sign_eq_zero_iff.symm.trans ((congrArg (· = 0) he).to_iff.trans sign_eq_zero_iff)
  | fals => rfl
  | imp p q hp hq =>
    exact imp_congr (hp (fun a ha => h a (Finset.mem_union_left _ ha)))
      (hq (fun a ha => h a (Finset.mem_union_right _ ha)))

/-- Specialize the existing coordinates, retaining the first coordinate as a polynomial. -/
def fiber (p : MvPolynomial (Fin (n + 1)) K) (x : Fin n → K) : Polynomial K :=
  MvPolynomial.eval₂ Polynomial.C (Fin.cons Polynomial.X (fun i => Polynomial.C (x i))) p

theorem fiber_eval (p : MvPolynomial (Fin (n + 1)) K) (x : Fin n → K) (y : ℝ) :
    Polynomial.aeval y (fiber p x) =
      p.eval₂ (algebraMap K ℝ) (Fin.cons y (fun i => algebraMap K ℝ (x i))) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [fiber]
  | add p q hp hq => simp_all [fiber]
  | mul_X p i hp =>
    simp only [fiber, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul] at hp ⊢
    rw [hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem exists_algebraic_fiber (p : PolynomialFormula K (n + 1))
    (x : Fin n → K) (y : ℝ)
    (hy : p.Holds (Fin.cons y (fun i => algebraMap K ℝ (x i)))) :
    ∃ z : ℝ, IsAlgebraic K z ∧
      p.Holds (Fin.cons z (fun i => algebraMap K ℝ (x i))) := by
  obtain ⟨z, hz, hs⟩ := exists_algebraic_same_signs (fun a : (atoms p) => fiber a.val x) y
  refine ⟨z, hz, (holds_of_same_signs p _ _ ?_).mpr hy⟩
  intro a ha
  simpa only [fiber_eval] using hs ⟨a, ha⟩

end Witness

private theorem vector_witness_of_relative_closed
    {K : Type*} [Field K] [Algebra K ℝ]
    (hclosed : ∀ y : ℝ, IsAlgebraic K y → ∃ a : K, algebraMap K ℝ a = y)
    {n : ℕ} (p : PolynomialFormula K n) (hp : ∃ x, p.Holds x) :
    ∃ x : Fin n → K, p.Holds (fun i => algebraMap K ℝ (x i)) := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := hp
    refine ⟨Fin.elim0, ?_⟩
    convert hx using 1
  | succ n ih =>
    obtain ⟨q, hq⟩ := p.exists_projection
    have hqex : ∃ x, q.Holds x := by
      obtain ⟨x, hx⟩ := hp
      refine ⟨Fin.tail x, (hq _).mpr ⟨x 0, ?_⟩⟩
      simpa only [Fin.cons_self_tail] using hx
    obtain ⟨x, hx⟩ := ih q hqex
    obtain ⟨y, hy⟩ := (hq _).mp hx
    obtain ⟨z, hz, hpz⟩ := Witness.exists_algebraic_fiber p x y hy
    obtain ⟨a, ha⟩ := hclosed z hz
    refine ⟨Fin.cons a x, ?_⟩
    convert hpz using 1
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [ha]

private theorem formula_over_extension {K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] [Algebra K ℝ] [Algebra L ℝ] [IsScalarTower K L ℝ]
    {n : ℕ} (p : PolynomialFormula K n) :
    ∃ q : PolynomialFormula L n, ∀ x, q.Holds x ↔ p.Holds x := by
  induction p with
  | lt p =>
    refine ⟨.lt (p.map (algebraMap K L)), fun x => ?_⟩
    simp [PolynomialFormula.Holds, MvPolynomial.eval₂_map, ← IsScalarTower.algebraMap_eq K L ℝ]
  | eq p =>
    refine ⟨.eq (p.map (algebraMap K L)), fun x => ?_⟩
    simp [PolynomialFormula.Holds, MvPolynomial.eval₂_map, ← IsScalarTower.algebraMap_eq K L ℝ]
  | fals => exact ⟨.fals, fun _ => Iff.rfl⟩
  | imp p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨.imp a b, fun x => imp_congr (ha x) (hb x)⟩

/-- Every nonempty finite-dimensional semialgebraic witness set over the original field
contains a point algebraic over that field, with no restriction on dimension or degeneracies. -/
theorem exists_algebraic_vector {K : Type*} [Field K] [Algebra K ℝ]
    {n : ℕ} (p : PolynomialFormula K n) (hp : ∃ x, p.Holds x) :
    ∃ x : Fin n → ℝ, (∀ i, IsAlgebraic K (x i)) ∧ p.Holds x := by
  let L := algebraicClosure K ℝ
  obtain ⟨q, hq⟩ := formula_over_extension (L := L) p
  have hclosed (y : ℝ) (hy : IsAlgebraic L y) : ∃ a : L, algebraMap L ℝ a = y := by
    exact ⟨⟨y, mem_algebraicClosure_iff.mpr (hy.restrictScalars K)⟩, rfl⟩
  obtain ⟨x, hx⟩ := vector_witness_of_relative_closed hclosed q (by
    obtain ⟨x, hx⟩ := hp
    exact ⟨x, (hq x).mpr hx⟩)
  refine ⟨fun i => algebraMap L ℝ (x i), fun i => ?_, (hq _).mp hx⟩
  exact mem_algebraicClosure_iff.mp (x i).property

theorem exists_algebraic_semialgebraic_point {K : Type*} [Field K] [Algebra K ℝ]
    {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemialgebraicOver K S) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ i, IsAlgebraic K (x i) := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨x, ha, hx⟩ := exists_algebraic_vector p (by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (hp x).mpr hx⟩)
  exact ⟨x, (hp x).mp hx, ha⟩

/-- Arbitrary finite real quantification does not change the algebraic witness assertion. -/
theorem exists_algebraic_quantified_witness {K : Type*} [Field K] [Algebra K ℝ]
    {n : ℕ} (p : QuantifiedFormula K n) (hp : ∃ x, p.Holds x) :
    ∃ x : Fin n → ℝ, (∀ i, IsAlgebraic K (x i)) ∧ p.Holds x := by
  obtain ⟨q, hq⟩ := p.exists_quantifier_free
  obtain ⟨x, ha, hx⟩ := exists_algebraic_vector q (by
    obtain ⟨x, hx⟩ := hp
    exact ⟨x, (hq x).mpr hx⟩)
  exact ⟨x, ha, (hq x).mp hx⟩

/-- With real-algebraic coefficient data, a nonempty witness set has a
real-algebraic sample point in every finite dimension, including dimension zero. -/
theorem source_real_algebraic_witness {K : Type*} [Field K] [Algebra K ℝ]
    [Algebra ℚ K] [IsScalarTower ℚ K ℝ] [Algebra.IsAlgebraic ℚ K]
    {n : ℕ} (p : QuantifiedFormula K n) (hp : ∃ x, p.Holds x) :
    ∃ x : Fin n → ℝ, (∀ i, IsAlgebraic ℚ (x i)) ∧ p.Holds x := by
  obtain ⟨x, ha, hx⟩ := exists_algebraic_quantified_witness p hp
  exact ⟨x, fun i => (ha i).restrictScalars ℚ, hx⟩

theorem source_semialgebraic_real_algebraic_point {K : Type*} [Field K] [Algebra K ℝ]
    [Algebra ℚ K] [IsScalarTower ℚ K ℝ] [Algebra.IsAlgebraic ℚ K]
    {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemialgebraicOver K S) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ i, IsAlgebraic ℚ (x i) := by
  obtain ⟨x, hx, ha⟩ := exists_algebraic_semialgebraic_point hS hne
  exact ⟨x, hx, fun i => (ha i).restrictScalars ℚ⟩

end
end RealAlgebraicEffective

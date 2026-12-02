import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.RingTheory.Algebraic.Integral

/-! # The one-variable lifting base of algebraic sign sampling

The coefficient field is arbitrary and remains explicit. Parameters already evaluated in
that field are preserved: the replacement has the same signs for the whole finite family
and is algebraic over that very field. This is the lifting base case needed after a
parameter cell/sample has been established. It neither constructs the parameter cells
nor supplies general quantifier elimination or an effective representation of real roots.
-/
namespace RealAlgebraicEffective.SignSampling
noncomputable section
open Set Filter Polynomial
open scoped Topology

variable {ι K : Type*} [Finite ι] [Field K] [Algebra K ℝ]

/-- Off a zero of a nonzero polynomial, the entire finite sign vector is locally constant. -/
theorem eventually_sign_vector (p : ι → K[X]) (x : ℝ)
    (hx : ∀ i, p i ≠ 0 → aeval x (p i) ≠ 0) :
    ∀ᶠ y : ℝ in 𝓝 x, ∀ i, SignType.sign (aeval y (p i)) = SignType.sign (aeval x (p i)) := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases hp : p i = 0
  · exact Filter.Eventually.of_forall (by simp [hp])
  · have hpoly : ContinuousAt (fun y : ℝ => aeval y (p i)) x := (p i).continuousAt_aeval
    have hc : ContinuousAt (fun y : ℝ => SignType.sign (aeval y (p i))) x :=
      (continuousAt_sign_of_ne_zero (hx i hp)).comp (f := fun y : ℝ => aeval y (p i)) hpoly
    exact hc (isOpen_discrete ({SignType.sign (aeval x (p i))} : Set SignType)
      |>.mem_nhds (by simp))

/-- An arbitrary real witness for finitely many univariate polynomial signs can be
replaced by one algebraic over the unchanged coefficient field. -/
theorem exists_algebraic_same_signs (p : ι → K[X]) (x : ℝ) :
    ∃ y : ℝ, IsAlgebraic K y ∧
      ∀ i, SignType.sign (aeval y (p i)) = SignType.sign (aeval x (p i)) := by
  classical
  by_cases hx : ∃ i, p i ≠ 0 ∧ aeval x (p i) = 0
  · obtain ⟨i, hp, he⟩ := hx
    exact ⟨x, ⟨p i, hp, he⟩, fun _ => rfl⟩
  · have hn : ∀ i, p i ≠ 0 → aeval x (p i) ≠ 0 := by
      simpa only [not_exists, not_and] using hx
    obtain ⟨U, hU, ho, hxU⟩ := eventually_nhds_iff.mp (eventually_sign_vector p x hn)
    obtain ⟨q, hq⟩ := (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).exists_mem_open
      ho ⟨x, hxU⟩
    exact ⟨q, isAlgebraic_ratCast K q, hU _ hq⟩

/-- Every Boolean condition on a finite sign vector has the same one-variable
satisfiability over real points and over points algebraic over the parameter field. -/
theorem univariate_sign_witness_iff (p : ι → K[X]) (P : (ι → SignType) → Prop) :
    (∃ x : ℝ, P (fun i => SignType.sign (aeval x (p i)))) ↔
      (∃ x : ℝ, IsAlgebraic K x ∧ P (fun i => SignType.sign (aeval x (p i)))) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, he⟩ := exists_algebraic_same_signs p x
    exact ⟨y, hy, (funext he) ▸ hx⟩
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩

/-- With algebraic coefficient parameters the same lifting witness is real algebraic.
This is existence, not an algorithm for encoding or isolating that number. -/
theorem exists_real_algebraic_same_signs [Algebra ℚ K] [IsScalarTower ℚ K ℝ]
    [Algebra.IsAlgebraic ℚ K] (p : ι → K[X]) (x : ℝ) :
    ∃ y : ℝ, IsAlgebraic ℚ y ∧
      ∀ i, SignType.sign (aeval y (p i)) = SignType.sign (aeval x (p i)) := by
  obtain ⟨y, hy, he⟩ := exists_algebraic_same_signs p x
  exact ⟨y, hy.restrictScalars ℚ, he⟩

end
end RealAlgebraicEffective.SignSampling

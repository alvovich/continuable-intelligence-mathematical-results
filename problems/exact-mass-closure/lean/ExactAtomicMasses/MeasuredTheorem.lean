import ExactAtomicMasses.TestSubspace
import ExactAtomicMasses.MatrixClosedness
import ExactAtomicMasses.MeasuredScalarFiber
import ExactAtomicMasses.IntervalMeasured
import ExactAtomicMasses.ScalarMassExample

/-! # Exact masses for the original finite-dimensional space of continuous tests -/

open Matrix Set MeasureTheory Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ExactAtomicMasses

open OrderConvexMasses
open MatrixMeasureSupport
attribute [local instance] ResolventParameters.matrixRealNormedSpace

variable {X n : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

/-- Coordinate tests of the finite-dimensional space, with the normalizer first. -/
noncomputable def normalizedTestCoordinates
    (E : Submodule ℝ (X → Mat)) [FiniteDimensional ℝ E] (e : E) :
    Option (Fin (finrank ℝ E)) → E :=
  fun i => i.elim e (finBasis ℝ E)

/-- The exact-mass formulas for the given linear functional on the entire test space. -/
theorem linear_measured_moment_fiber_closure [Nonempty n]
    (E : Submodule ℝ (X → Mat)) [FiniteDimensional ℝ E]
    (Λ : E →ₗ[ℝ] ℝ) (e : E) (x₀ : X) (hE : ∀ H : E, Continuous H.val)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ x, ε • (1 : Mat) ≤ e.val x)
    (hpos : 0 < Λ e) (hrep : (LinearMeasuredMass E Λ x₀).Nonempty) :
    let b := normalizedTestCoordinates E e
    let H := fun i => (b i).val
    let z := (Λ e)⁻¹ • (fun i => Λ (b i))
    let m := matrixMomentAtom H none
    let w := fun u : UnitVec n => matrixWeightAtom H none (x₀, u)
    let L := faceAt (convexHull ℝ (range m)) z
    let A := (fun p : X × UnitVec n => (m p, (0 : Mat))) '' {p | p.1 ≠ x₀ ∧ m p ∈ L}
    let B := (fun u : UnitVec n => (m (x₀, u), w u)) '' {u | m (x₀, u) ∈ L}
    let M := (fun U : Mat => (Λ e)⁻¹ • U) '' LinearMeasuredMass E Λ x₀
    M = fiber (convexHull ℝ (A ∪ B)) z ∧
      closure M = fiber (convexHull ℝ (closure A ∪ B)) z := by
  have hmass := linearMeasuredMass_eq_basis_with_normalizer E Λ (finBasis ℝ E) e x₀
  rw [hmass] at hrep
  dsimp only
  rw [hmass]
  exact exact_measured_moment_fiber_closure
    (fun i => (normalizedTestCoordinates E e i).val) none x₀
    (fun i => hE (normalizedTestCoordinates E e i)) hε he hpos hrep

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSingletonClass X] in
/-- All the original representing measures are zero when their normalizing moment is zero. -/
theorem linear_measure_nonneg_and_zero_normalization
    (E : Submodule ℝ (X → Mat)) (Λ : E →ₗ[ℝ] ℝ) (e : E)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ x, ε • (1 : Mat) ≤ e.val x)
    {W : VectorMeasure X Mat}
    (hW : RepresentsMeasured (fun F : E => F.val) (fun F => Λ F) W) :
    0 ≤ Λ e ∧ (Λ e = 0 → W = 0) :=
  matrix_measure_nonneg_and_zero_normalization (fun F : E => F.val) e hε he hW

/-- The compact continuous closedness statement for the original scalar test space. -/
theorem linear_scalar_measuredMass_isClosed
    (E : Submodule ℝ (X → Matrix (Fin 1) (Fin 1) ℂ)) [FiniteDimensional ℝ E]
    (Λ : E →ₗ[ℝ] ℝ) (e : E) (x₀ : X) (hE : ∀ H : E, Continuous H.val)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ x, ε • (1 : Matrix (Fin 1) (Fin 1) ℂ) ≤ e.val x) :
    IsClosed (LinearMeasuredMass E Λ x₀) := by
  rw [linearMeasuredMass_eq_basis_with_normalizer E Λ (finBasis ℝ E) e x₀]
  exact scalar_measuredMass_isClosed _ none x₀
    (fun i => hE (normalizedTestCoordinates E e i)) hε he
    (fun i => Λ (normalizedTestCoordinates E e i))

/-- The isolated-site closedness statement for the original matrix test space. -/
theorem linear_measuredMass_isClosed_of_isolated [Nonempty n]
    (E : Submodule ℝ (X → Mat)) [FiniteDimensional ℝ E]
    (Λ : E →ₗ[ℝ] ℝ) (e : E) (x₀ : X) (hE : ∀ H : E, Continuous H.val)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ x, ε • (1 : Mat) ≤ e.val x)
    (hiso : IsOpen ({x₀} : Set X)) : IsClosed (LinearMeasuredMass E Λ x₀) := by
  rw [linearMeasuredMass_eq_basis_with_normalizer E Λ (finBasis ℝ E) e x₀]
  exact measuredMass_isClosed_of_isolated _ none x₀
    (fun i => hE (normalizedTestCoordinates E e i)) hε he
    (fun i => Λ (normalizedTestCoordinates E e i)) hiso

end ExactAtomicMasses

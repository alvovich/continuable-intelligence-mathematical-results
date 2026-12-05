import Mathlib

set_option autoImplicit false

/-!
# Chebyshev centers and regularization

`H` is a finite-dimensional real Hilbert space, `P` is the linear map of the model set
`{f | ‖P f‖ ≤ ε}` and `Λ` is the observation map. For data `y` with error bound `η`, the feasible
set is `K = {f | ‖P f‖ ≤ ε ∧ ‖y - Λ f‖ ≤ η}`. A regularizer is a minimizer of
`(1 - τ) ‖P f‖² + τ ‖y - Λ f‖²` for some `0 < τ < 1`.

The first statement fixes `P` and lets `Λ` range over the maps with `Λ Λ* = id`. The second one
fixes `Λ` and lets `P` range over the orthogonal projections. In both cases the Chebyshev center
of every nonempty `K` is a limit of regularizers exactly when the fixed map `T` satisfies
`T* T = α Π` for a real number `α` and an orthogonal projection `Π`.
-/

namespace ChebyshevRegularization

universe u v

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The elements that satisfy the model assumption `‖P f‖ ≤ ε` and agree with the data `y` up to an
error of norm at most `η`. -/
def feasible (P : H →ₗ[ℝ] E) (Λ : H →ₗ[ℝ] F) (y : F) (ε η : ℝ) : Set H :=
  {f | ‖P f‖ ≤ ε ∧ ‖y - Λ f‖ ≤ η}

/-- `c` is a Chebyshev center of `K`: the center of a closed ball of smallest radius containing
`K`. -/
def IsChebyshevCenter (K : Set H) (c : H) : Prop :=
  ∃ r : ℝ, K ⊆ Metric.closedBall c r ∧
    ∀ (c' : H) (r' : ℝ), K ⊆ Metric.closedBall c' r' → r ≤ r'

/-- The functional `(1 - τ) ‖P f‖² + τ ‖y - Λ f‖²`. -/
def objective (P : H →ₗ[ℝ] E) (Λ : H →ₗ[ℝ] F) (y : F) (τ : ℝ) (f : H) : ℝ :=
  (1 - τ) * ‖P f‖ ^ 2 + τ * ‖y - Λ f‖ ^ 2

/-- The minimizers of `objective P Λ y τ`, for all parameters `0 < τ < 1`. -/
def regularizers (P : H →ₗ[ℝ] E) (Λ : H →ₗ[ℝ] F) (y : F) : Set H :=
  {c | ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ f, objective P Λ y τ c ≤ objective P Λ y τ f}

/-- For all data and all positive tolerances with a nonempty feasible set, the Chebyshev center
exists and is a limit of regularizers. -/
def RegularizationRecovers (P : H →ₗ[ℝ] E) (Λ : H →ₗ[ℝ] F) : Prop :=
  ∀ (y : F) (ε η : ℝ), 0 < ε → 0 < η → (feasible P Λ y ε η).Nonempty →
    ∃ c ∈ closure (regularizers P Λ y), IsChebyshevCenter (feasible P Λ y ε η) c

/-- `T* T` is a multiple of an orthogonal projection. -/
def IsScaledProjection [FiniteDimensional ℝ H] [FiniteDimensional ℝ E] (T : H →ₗ[ℝ] E) : Prop :=
  ∃ (α : ℝ) (V : Submodule ℝ H),
    LinearMap.adjoint T ∘ₗ T = α • (V.starProjection : H →ₗ[ℝ] H)

end Definitions

/-- Fix the model map `P`. Regularization recovers the Chebyshev center for every observation map
`Λ` with `Λ Λ* = id` and `ker P ∩ ker Λ = 0` if and only if `P* P` is a multiple of an orthogonal
projection. -/
def Statement : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : H →ₗ[ℝ] E),
    (∀ (m : ℕ) (Λ : H →ₗ[ℝ] EuclideanSpace ℝ (Fin m)),
      Λ ∘ₗ LinearMap.adjoint Λ = LinearMap.id → LinearMap.ker P ⊓ LinearMap.ker Λ = ⊥ →
        RegularizationRecovers P Λ) ↔
      IsScaledProjection P

/-- Fix the observation map `Λ`. Regularization recovers the Chebyshev center for every orthogonal
projection `P` with `ker P ∩ ker Λ = 0` if and only if `Λ* Λ` is a multiple of an orthogonal
projection. -/
def ObservationStatement : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (m : ℕ) (Λ : H →ₗ[ℝ] EuclideanSpace ℝ (Fin m)),
    (∀ V : Submodule ℝ H, LinearMap.ker (V.starProjection : H →ₗ[ℝ] H) ⊓ LinearMap.ker Λ = ⊥ →
        RegularizationRecovers (V.starProjection : H →ₗ[ℝ] H) Λ) ↔
      IsScaledProjection Λ

end ChebyshevRegularization

import Mathlib

set_option autoImplicit false

/-!
# The worst-case error of one relatively inexact gradient step at the best stepsize

One step of gradient descent with a relatively inexact gradient on a convex function with an
`L`-Lipschitz gradient: `x₁ = x₀ - (h / L) d₀`, `‖d₀ - ∇f(x₀)‖ ≤ δ ‖∇f(x₀)‖`. The worst-case
constant of a stepsize `h` is the least `C` with `‖∇f(x₁)‖² / L ≤ C (f(x₀) - f(x₁))`, or with
`f(x₀) - min f` on the right-hand side, over all dimensions. The statement answers the question to
which vector the worst-case error `d₀ - ∇f(x₀)` is orthogonal at the best stepsize, and only
there: to the direction `d₀`, not to the gradient `∇f(x₀)`.
-/

namespace InexactGradient

open scoped RealInnerProductSpace Gradient

/-- The Euclidean space of dimension `n`. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The class of functions: convex, differentiable with an `L`-Lipschitz gradient, with a
minimizer. -/
structure SmoothConvex {n : ℕ} (L : ℝ) (f : Space n → ℝ) : Prop where
  convex : ConvexOn ℝ Set.univ f
  differentiable : Differentiable ℝ f
  lipschitz : ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖
  attained : ∃ x, IsMinOn f Set.univ x

/-- `d` is a relatively inexact gradient of `f` at `x`, with relative error at most `δ`. -/
def IsInexactGradient {n : ℕ} (δ : ℝ) (f : Space n → ℝ) (x d : Space n) : Prop :=
  ‖d - ∇ f x‖ ≤ δ * ‖∇ f x‖

/-- One step with direction `d` and normalized stepsize `h`. -/
noncomputable def next {n : ℕ} (L h : ℝ) (x d : Space n) : Space n := x - (h / L) • d

/-- The instances of one step: a function of the class, a starting point and an inexact gradient
there. -/
def IsInstance {n : ℕ} (L δ : ℝ) (f : Space n → ℝ) (x d : Space n) : Prop :=
  SmoothConvex L f ∧ IsInexactGradient δ f x d

/-- `C` bounds the final gradient by the decrease of the objective, in every dimension. -/
def DecreaseBound (L δ h C : ℝ) : Prop :=
  ∀ (n : ℕ) (f : Space n → ℝ) (x d : Space n), IsInstance L δ f x d →
    ‖∇ f (next L h x d)‖ ^ 2 / L ≤ C * (f x - f (next L h x d))

/-- `C` bounds the final gradient by the initial objective gap, in every dimension. -/
def GapBound (L δ h C : ℝ) : Prop :=
  ∀ (n : ℕ) (f : Space n → ℝ) (x d : Space n), IsInstance L δ f x d →
    ‖∇ f (next L h x d)‖ ^ 2 / L ≤ C * (f x - ⨅ y, f y)

/-- The stepsize `hs` is the unique best one for the criterion `B`: at `hs` there is a least
constant, and every constant valid at any other nonnegative stepsize is larger. -/
def IsBestStep (B : ℝ → ℝ → Prop) (hs : ℝ) : Prop :=
  ∃ Cs, IsLeast {C | B hs C} Cs ∧ ∀ h, 0 ≤ h → h ≠ hs → ∀ C, B h C → Cs < C

/-- A worst case of the stepsize `h` for the decrease criterion: the least constant is attained,
with a nonzero final gradient. -/
def IsDecreaseWorst {n : ℕ} (L δ h : ℝ) (f : Space n → ℝ) (x d : Space n) : Prop :=
  IsInstance L δ f x d ∧ ∇ f (next L h x d) ≠ 0 ∧
    ∃ C, IsLeast {C | DecreaseBound L δ h C} C ∧
      ‖∇ f (next L h x d)‖ ^ 2 / L = C * (f x - f (next L h x d))

/-- A worst case of the stepsize `h` for the gap criterion. -/
def IsGapWorst {n : ℕ} (L δ h : ℝ) (f : Space n → ℝ) (x d : Space n) : Prop :=
  IsInstance L δ f x d ∧ ∇ f (next L h x d) ≠ 0 ∧
    ∃ C, IsLeast {C | GapBound L δ h C} C ∧
      ‖∇ f (next L h x d)‖ ^ 2 / L = C * (f x - ⨅ y, f y)

/-- A worst case for one of the two criteria. -/
def IsWorst {n : ℕ} (L δ h : ℝ) (f : Space n → ℝ) (x d : Space n) : Prop :=
  IsDecreaseWorst L δ h f x d ∨ IsGapWorst L δ h f x d

/-- The Gram matrix of the initial gradient, the final gradient and the direction. -/
noncomputable def gram {n : ℕ} (L h : ℝ) (f : Space n → ℝ) (x d : Space n) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.gram ℝ ![∇ f x, ∇ f (next L h x d), d]

/-- The best stepsize as a function of `δ`: `u` is the root in `(0, 1)` of a cubic equation and
`hs` is a rational function of `u`. -/
def IsCubicStep (δ hs : ℝ) : Prop :=
  ∃ u, (0 < u ∧ u < 1 ∧ 1 - u = (1 - δ ^ 2) * u ^ 2 * (1 - (1 - δ ^ 2) * u)) ∧
    (∀ v, 0 < v → v < 1 → 1 - v = (1 - δ ^ 2) * v ^ 2 * (1 - (1 - δ ^ 2) * v) → v = u) ∧
    hs = u * (2 - u - (1 - δ ^ 2) * u ^ 2) / (1 - (1 - δ ^ 2) * u ^ 2)

/-- For every `0 < δ < 1` there is a stepsize `hs` strictly between `0` and `2 / (1 + δ)`, given by
a cubic equation, such that for every `L > 0`:

* `hs` is the unique best stepsize for both criteria;
* for every stepsize `0 < h < 2 / (1 + δ)` some instance in the plane is a worst case for both
  criteria;
* at every worst case the relative error is exhausted, and the inner product of the error with
  the direction `d` is negative, zero or positive according as `h < hs`, `h = hs` or `hs < h`;
* at every worst case at `hs` the inner product of the error with the gradient is
  `-δ² ‖∇f(x)‖²`, and it is not zero;
* for each stepsize the Gram matrix of a worst case is unique up to scale. -/
def Statement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ hs : ℝ, 0 < hs ∧ hs < 2 / (1 + δ) ∧ IsCubicStep δ hs ∧
    ∀ L : ℝ, 0 < L →
      (IsBestStep (DecreaseBound L δ) hs ∧ IsBestStep (GapBound L δ) hs) ∧
      ∀ h : ℝ, 0 < h → h < 2 / (1 + δ) →
        (∃ (f : Space 2 → ℝ) (x d : Space 2),
          IsDecreaseWorst L δ h f x d ∧ IsGapWorst L δ h f x d) ∧
        (∀ (n : ℕ) (f : Space n → ℝ) (x d : Space n), IsWorst L δ h f x d →
          ‖d - ∇ f x‖ = δ * ‖∇ f x‖ ∧
          (⟪d - ∇ f x, d⟫ < 0 ↔ h < hs) ∧
          (⟪d - ∇ f x, d⟫ = 0 ↔ h = hs) ∧
          (0 < ⟪d - ∇ f x, d⟫ ↔ hs < h) ∧
          (h = hs → ⟪d - ∇ f x, ∇ f x⟫ = -(δ ^ 2 * ‖∇ f x‖ ^ 2) ∧ ⟪d - ∇ f x, ∇ f x⟫ ≠ 0)) ∧
        ∀ (n m : ℕ) (f : Space n → ℝ) (x d : Space n) (f' : Space m → ℝ) (x' d' : Space m),
          IsWorst L δ h f x d → IsWorst L δ h f' x' d' →
            ‖∇ f' x'‖ ^ 2 • gram L h f x d = ‖∇ f x‖ ^ 2 • gram L h f' x' d'

end InexactGradient

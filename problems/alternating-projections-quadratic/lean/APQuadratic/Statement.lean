import Mathlib

/-!
# Cyclic projections between sets defined by convex polynomials

J. M. Borwein, G. Li and L. Yao ask for a tight estimate for the sublinear rate of the cyclic
projection algorithm for sets defined by convex polynomials, and, as a starting point, for the right
exponent when each set is defined by convex quadratic functions.

* `Statement`: in dimension `n ≥ 2` an exponent is valid for all sets defined by convex quadratic
  functions if and only if it is at most `1 / (2 ^ n - 2)`.
* `StatementDegree`: for convex polynomials of degree at most `d ≥ 2` the bound is
  `1 / (2 D ^ (n - 1) - 2)`, where `D = 2 ⌊d / 2⌋` is the largest even number `≤ d`.
* `StatementExact`: for every even `D` there are two such sets with one common point and a sequence
  of alternating projections with the exact rate `k ^ (-1 / (2 D ^ (n - 1) - 2))`.

In a remark on local error bounds for systems of convex polynomials they say that "the best possible
exponent might be `1 / d ^ n`"; `StatementErrorBound` proves this with `D` in place of `d`.
-/

set_option autoImplicit false

namespace APQuadratic

/-- The Euclidean space of dimension `n`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- `S` is the solution set of finitely many inequalities `xᵀ Q x + cᵀ x + d ≤ 0` with positive
semidefinite `Q`. -/
def IsConvexQuadraticSet {n : ℕ} (S : Set (E n)) : Prop :=
  ∃ (m : ℕ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ),
    (∀ j, (Q j).PosSemidef) ∧
    S = {x : E n | ∀ j, (∑ i, ∑ i', x i * Q j i i' * x i') + (∑ i, c j i * x i) + d j ≤ 0}

/-- `S` is the solution set of finitely many inequalities `p x ≤ 0` with convex polynomials `p` of
degree at most `d`. -/
def IsConvexPolynomialSet (d : ℕ) {n : ℕ} (S : Set (E n)) : Prop :=
  ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin n) ℝ),
    (∀ j, (p j).totalDegree ≤ d) ∧
    (∀ j, ConvexOn ℝ Set.univ fun x : E n => MvPolynomial.eval (fun i => x i) (p j)) ∧
    S = {x : E n | ∀ j, MvPolynomial.eval (fun i => x i) (p j) ≤ 0}

/-- `y` is a nearest point of `S` to `x`. -/
def IsNearest {n : ℕ} (S : Set (E n)) (x y : E n) : Prop :=
  y ∈ S ∧ ∀ z ∈ S, ‖x - y‖ ≤ ‖x - z‖

/-- `x` is a sequence of cyclic projections for the sets `C 0, …, C m`: `x (k + 1)` is a nearest
point of `C (k mod (m + 1))` to `x k`. -/
def IsCyclic {n m : ℕ} (C : Fin (m + 1) → Set (E n)) (x : ℕ → E n) : Prop :=
  ∀ k, IsNearest (C (Fin.ofNat (m + 1) k)) (x k) (x (k + 1))

/-- The exponent `θ` is valid for the class `P` of sets in dimension `n`: every sequence of cyclic
projections for finitely many sets of the class with a common point converges to a common point at
least at the rate `k ^ (-θ)`. -/
def ValidExponent (n : ℕ) (P : Set (E n) → Prop) (θ : ℝ) : Prop :=
  ∀ (m : ℕ) (C : Fin (m + 1) → Set (E n)), (∀ i, P (C i)) →
    (⋂ i, C i).Nonempty → ∀ x : ℕ → E n, IsCyclic C x →
      ∃ z ∈ ⋂ i, C i, ∃ M : ℝ, ∀ k : ℕ, 1 ≤ k → ‖x k - z‖ ≤ M * (k : ℝ) ^ (-θ)

/-- **The right exponent for convex quadratic functions.** In dimension `n ≥ 2` the valid exponents
are exactly those that are at most `1 / (2 ^ n - 2)`. -/
def Statement : Prop :=
  ∀ (n : ℕ) (θ : ℝ), 2 ≤ n →
    (ValidExponent n IsConvexQuadraticSet θ ↔ θ ≤ 1 / ((2 : ℝ) ^ n - 2))

/-- **The right exponent for convex polynomials of degree at most `d`.** -/
def StatementDegree : Prop :=
  ∀ (n d : ℕ) (θ : ℝ), 2 ≤ n → 2 ≤ d →
    (ValidExponent n (IsConvexPolynomialSet d) θ ↔
      θ ≤ 1 / (2 * ((2 * (d / 2) : ℕ) : ℝ) ^ (n - 1) - 2))

/-- `a, b` are sequences of alternating projections: `a k` is the projection of `b k` to `A`, and
`b (k + 1)` the projection of `a k` to `B`. -/
def IsAlternating {n : ℕ} (A B : Set (E n)) (a b : ℕ → E n) : Prop :=
  ∀ k, IsNearest A (b k) (a k) ∧ IsNearest B (a k) (b (k + 1))

/-- In every dimension `n ≥ 2` and for every even degree `2 m` the exact rate
`k ^ (-1 / (2 (2 m) ^ (n - 1) - 2))` occurs for two sets with one common point; for `m = 1` the sets
are defined by convex quadratic functions. -/
def StatementExact : Prop :=
  ∀ n m : ℕ, 2 ≤ n → 1 ≤ m → ∃ A B : Set (E n), IsConvexPolynomialSet (2 * m) A ∧
    IsConvexPolynomialSet (2 * m) B ∧ (m = 1 → IsConvexQuadraticSet A ∧ IsConvexQuadraticSet B) ∧
    A ∩ B = {0} ∧ ∃ a b : ℕ → E n, IsAlternating A B a b ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ k : ℕ, 1 ≤ k →
        c * (k : ℝ) ^ (-(1 / (2 * ((2 * m : ℕ) : ℝ) ^ (n - 1) - 2))) ≤ ‖b k‖ ∧
        ‖b k‖ ≤ C * (k : ℝ) ^ (-(1 / (2 * ((2 * m : ℕ) : ℝ) ^ (n - 1) - 2)))

/-- The exponent `τ` is valid for local error bounds in dimension `n`: for every system of convex
polynomials of degree at most `d` and every solution `y` of the system there are `c` and `ε > 0`
with `dist (x, S) ≤ c (max_j [p_j x]_+) ^ τ` for all `x` with `‖x - y‖ ≤ ε`, where `S` is the
solution set. -/
def ValidErrorExponent (n d : ℕ) (τ : ℝ) : Prop :=
  ∀ (m : ℕ) (p : Fin m → MvPolynomial (Fin n) ℝ), (∀ j, (p j).totalDegree ≤ d) →
    (∀ j, ConvexOn ℝ Set.univ fun x : E n => MvPolynomial.eval (fun i => x i) (p j)) →
    ∀ y : E n, (∀ j, MvPolynomial.eval (fun i => y i) (p j) ≤ 0) →
      ∃ c ε : ℝ, 0 < ε ∧ ∀ x : E n, ‖x - y‖ ≤ ε →
        Metric.infDist x {z : E n | ∀ j, MvPolynomial.eval (fun i => z i) (p j) ≤ 0} ≤
          c * (⨆ j, max (MvPolynomial.eval (fun i => x i) (p j)) 0) ^ τ

/-- **The best possible exponent of local error bounds** for systems of convex polynomials of degree
at most `d` in dimension `n` is `1 / D ^ n`, where `D = 2 ⌊d / 2⌋`. -/
def StatementErrorBound : Prop :=
  ∀ (n d : ℕ) (τ : ℝ), 1 ≤ n → 2 ≤ d →
    (ValidErrorExponent n d τ ↔ τ ≤ 1 / ((2 * (d / 2) : ℕ) : ℝ) ^ n)

end APQuadratic

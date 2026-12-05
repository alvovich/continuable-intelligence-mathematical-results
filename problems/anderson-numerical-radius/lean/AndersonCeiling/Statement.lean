import Mathlib

/-!
# Anderson acceleration of an affine map and the numerical radius

For a real matrix `W` and a vector `b` the method `AA(m)` is applied to the map `g(x) = W x + b`.
At step `k` it keeps the residuals `r_j = g(x_j) - x_j`, `k - m ≤ j ≤ k`, takes an affine
combination of them of least norm, and applies the same combination to the points `g(x_j)`.

`Statement` answers a question of G. Lerman and T. Zhang: for a matrix whose spectral radius is
smaller than its numerical radius, is the factor of `AA(m)` uniformly below the numerical radius,
whatever the numerical range is?  `StatementCeiling` characterises, for all matrices of numerical
radius in `(0, 1)`, when such a uniform improvement holds.
-/

set_option autoImplicit false

namespace AndersonCeiling

open Filter Finset
open scoped Topology InnerProductSpace

/-- The real Euclidean space of dimension `n`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A real matrix as a continuous linear operator of the Euclidean space. -/
noncomputable def realOp {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : E n →L[ℝ] E n :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) W

/-- The same matrix as an operator of the complex Euclidean space. -/
noncomputable def complexOp {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (W.map (algebraMap ℝ ℂ))

/-- The numerical radius `w(W) = max {|z^* W z| : z ∈ ℂⁿ, ‖z‖ = 1}`. -/
noncomputable def numericalRadius {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {t : ℝ | ∃ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 ∧ t = ‖⟪z, complexOp W z⟫_ℂ‖}

/-- The spectral radius `ρ(W)`, the largest modulus of a complex eigenvalue. -/
noncomputable def spectralRadius {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {t : ℝ | ∃ μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)), t = ‖μ‖}

/-- The residual `r(x) = W x + b - x` of the map `x ↦ W x + b`. -/
noncomputable def residual {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b x : E n) : E n :=
  realOp W x + b - x

/-- `x` is a run of `AA(m)` for the map `x ↦ W x + b`: the window of step `k` is
`max (k - m) 0, …, k`, the coefficients have sum one and minimise the norm of the combined
residual, and the next point is the same combination of the images. -/
def IsRun {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b : E n) (m : ℕ) (x : ℕ → E n) : Prop :=
  ∀ k : ℕ, ∃ α : ℕ → ℝ, ∑ j ∈ Icc (k - m) k, α j = 1 ∧
    (∀ β : ℕ → ℝ, ∑ j ∈ Icc (k - m) k, β j = 1 →
      ‖∑ j ∈ Icc (k - m) k, α j • residual W b (x j)‖ ≤
        ‖∑ j ∈ Icc (k - m) k, β j • residual W b (x j)‖) ∧
    x (k + 1) = ∑ j ∈ Icc (k - m) k, α j • (realOp W (x j) + b)

/-- `AA(m)` has a root-linear factor below `ceiling`, uniformly over all maps `x ↦ W x + b` and all
starting points: one constant `K` and one `τ < ceiling` serve all runs. -/
def UniformlyBelow {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (ceiling : ℝ) : Prop :=
  ∃ K τ : ℝ, 0 < τ ∧ τ < ceiling ∧ ∀ (b : E n) (x : ℕ → E n), IsRun W b m x →
    (∀ k, ‖residual W b (x k)‖ ≤ K * τ ^ k * ‖residual W b (x 0)‖) ∧
    ∀ z : E n, residual W b z = 0 →
      limsup (fun k : ℕ => ‖x k - z‖ ^ ((1 : ℝ) / k)) atTop ≤ τ

/-- **The question.** For every real matrix `W` with `ρ(W) < w(W) < 1` and every memory `m`, the
factor of `AA(m)` is uniformly below `w(W)`; nothing is asked of the numerical range. -/
def Statement : Prop :=
  ∀ (n m : ℕ) (W : Matrix (Fin n) (Fin n) ℝ),
    spectralRadius W < numericalRadius W → numericalRadius W < 1 →
      UniformlyBelow W m (numericalRadius W)

/-- **The characterisation.** For every real matrix with `0 < w(W) < 1` and every memory `m` the
following are equivalent: the factor of `AA(m)` is uniformly below `w(W)`; every run has
`‖r_k‖ / w(W) ^ k → 0`; there is no invariant subspace on which `W` is `w(W)` times an isometry and
in which some vector `v ≠ 0` has the moments `⟨v, W^j v⟩ = w(W)^{2j} ‖v‖²`, `1 ≤ j ≤ m`. -/
def StatementCeiling : Prop :=
  ∀ (n m : ℕ) (W : Matrix (Fin n) (Fin n) ℝ),
    0 < numericalRadius W → numericalRadius W < 1 →
      List.TFAE [UniformlyBelow W m (numericalRadius W),
        ∀ (b : E n) (x : ℕ → E n), IsRun W b m x →
          Tendsto (fun k => ‖residual W b (x k)‖ / numericalRadius W ^ k) atTop (𝓝 0),
        ¬ ∃ V : Submodule ℝ (E n),
          (∀ v ∈ V, realOp W v ∈ V ∧ ‖realOp W v‖ = numericalRadius W * ‖v‖) ∧
          ∃ v ∈ V, v ≠ 0 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m →
            ⟪v, (realOp W ^ j) v⟫_ℝ = numericalRadius W ^ (2 * j) * ‖v‖ ^ 2]

end AndersonCeiling

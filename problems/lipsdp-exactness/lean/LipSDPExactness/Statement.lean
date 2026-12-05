import Mathlib

set_option autoImplicit false

/-!
# LipSDP-Neuron is exact for nonnegative and for sign-balanced weights

The semidefinite program is the one of Fazlyab, Robey, Hassani, Morari, Pappas, *Efficient and
accurate estimation of Lipschitz constants for deep neural networks*, arXiv:1906.04893v2,
Section 2.4, Theorem 2, with the diagonal multipliers of Section 2.5 (LipSDP-Neuron). The notation
follows that paper: `ℓ` hidden layers, widths `n 0, …, n (ℓ + 1)`, weights `W 0, …, W ℓ`.

The statement: if the weights are nonnegative, or become nonnegative after changing signs of input
coordinates, neurons and output coordinates (balanced weights), then the optimal value of
LipSDP-Neuron is the spectral norm of `W ℓ * ⋯ * W 0`; it is the exact Lipschitz constant of the
ReLU network for all biases if the weights are nonnegative, for some biases if balanced.
-/

namespace LipSDPExactness

open Matrix
open scoped NNReal Matrix.Norms.L2Operator

variable {ℓ : ℕ} {n : Fin (ℓ + 2) → ℕ}

/-! ## The network -/

/-- The weight matrices `W 0, …, W ℓ`, where `W k` has `n (k + 1)` rows and `n k` columns. -/
abbrev Weights (n : Fin (ℓ + 2) → ℕ) : Type :=
  ∀ k : Fin (ℓ + 1), Matrix (Fin (n k.succ)) (Fin (n k.castSucc)) ℝ

/-- The bias vectors `b 0, …, b ℓ`. -/
abbrev Biases (n : Fin (ℓ + 2) → ℕ) : Type :=
  ∀ k : Fin (ℓ + 1), Fin (n k.succ) → ℝ

/-- The ReLU applied to every coordinate. -/
def relu {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun i => max (x i) 0

/-- The activation values: `x 0 = x` and `x (k + 1) = relu (W k x k + b k)` for `k < ℓ`. -/
def activation (W : Weights n) (b : Biases n) (x : Fin (n 0) → ℝ) :
    ∀ k : Fin (ℓ + 1), Fin (n k.castSucc) → ℝ :=
  Fin.induction x fun k xk => relu (W k.castSucc *ᵥ xk + b k.castSucc)

/-- The network `f x = W ℓ (x ℓ) + b ℓ` as a map of Euclidean spaces. -/
noncomputable def network (W : Weights n) (b : Biases n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    EuclideanSpace ℝ (Fin (n (Fin.last (ℓ + 1)))) :=
  WithLp.toLp 2 (W (Fin.last ℓ) *ᵥ activation W b x.ofLp (Fin.last ℓ) + b (Fin.last ℓ))

/-- The product `W (k - 1) * ⋯ * W 0`; it is the identity matrix for `k = 0`. -/
def partialProduct (W : Weights n) : ∀ k : Fin (ℓ + 2), Matrix (Fin (n k)) (Fin (n 0)) ℝ :=
  Fin.induction 1 fun k P => W k * P

/-- The product `W ℓ * ⋯ * W 0`. -/
def product (W : Weights n) : Matrix (Fin (n (Fin.last (ℓ + 1)))) (Fin (n 0)) ℝ :=
  partialProduct W (Fin.last (ℓ + 1))

/-! ## LipSDP-Neuron -/

/-- Coordinates of the concatenation `(x 0, …, x ℓ)` of the input and the activation values. -/
abbrev Coord (n : Fin (ℓ + 2) → ℕ) : Type := Σ k : Fin (ℓ + 1), Fin (n k.castSucc)

/-- Hidden neurons: coordinates of `(x 1, …, x ℓ)`. -/
abbrev Neuron (n : Fin (ℓ + 2) → ℕ) : Type := Σ k : Fin ℓ, Fin (n k.castSucc.succ)

/-- The block row of identity and zero blocks that takes `(x 0, …, x ℓ)` to `x k`. -/
def blockRow (n : Fin (ℓ + 2) → ℕ) (k : Fin (ℓ + 1)) :
    Matrix (Fin (n k.castSucc)) (Coord n) ℝ :=
  (1 : Matrix (Coord n) (Coord n) ℝ).submatrix (fun i => ⟨k, i⟩) id

/-- The matrix `A = [diag (W 0, …, W (ℓ - 1)), 0]` of (13): it takes `(x 0, …, x ℓ)` to
`(W 0 (x 0), …, W (ℓ - 1) (x (ℓ - 1)))`. -/
def matA (W : Weights n) : Matrix (Neuron n) (Coord n) ℝ :=
  blockDiagonal' (fun k : Fin ℓ => W k.castSucc) *
    (1 : Matrix (Coord n) (Coord n) ℝ).submatrix
      (fun p : Σ k : Fin ℓ, Fin (n k.castSucc.castSucc) => ⟨p.1.castSucc, p.2⟩) id

/-- The matrix `B = [0, I]` of (13): it takes `(x 0, …, x ℓ)` to `(x 1, …, x ℓ)`. -/
def matB (n : Fin (ℓ + 2) → ℕ) : Matrix (Neuron n) (Coord n) ℝ :=
  (1 : Matrix (Coord n) (Coord n) ℝ).submatrix (fun p => ⟨p.1.succ, p.2⟩) id

/-- The matrix `C = [0, …, 0, W ℓ]` of (13). -/
def matC (W : Weights n) : Matrix (Fin (n (Fin.last (ℓ + 1)))) (Coord n) ℝ :=
  W (Fin.last ℓ) * blockRow n (Fin.last ℓ)

/-- The matrix `M(ρ, T)` of Theorem 2, (14), for activations with slopes in `[α, β]` and
`T = diag t`. The second summand is `blkdiag (-ρ I, 0, …, 0, (W ℓ)ᵀ W ℓ)`. -/
def matM (α β : ℝ) (W : Weights n) (ρ : ℝ) (t : Neuron n → ℝ) :
    Matrix (Coord n) (Coord n) ℝ :=
  (fromRows (matA W) (matB n))ᵀ *
      fromBlocks (-(2 * α * β) • diagonal t) ((α + β) • diagonal t)
        ((α + β) • diagonal t) (-(2 : ℝ) • diagonal t) *
      fromRows (matA W) (matB n) +
    (-ρ • ((blockRow n 0)ᵀ * blockRow n 0) + (matC W)ᵀ * matC W)

/-- `(ρ, diag t)` is feasible for LipSDP-Neuron of a ReLU network (slopes in `[0, 1]`):
`ρ ≥ 0`, `t ≥ 0` and `M(ρ, diag t)` is negative semidefinite. -/
def Feasible (W : Weights n) (ρ : ℝ) (t : Neuron n → ℝ) : Prop :=
  0 ≤ ρ ∧ (∀ p, 0 ≤ t p) ∧ (-matM 0 1 W ρ t).PosSemidef

/-- The numbers `√ρ` over the feasible pairs `(ρ, T)`: the Lipschitz bounds certified by
LipSDP-Neuron. -/
def certifiedBounds (W : Weights n) : Set ℝ :=
  {L | ∃ ρ t, Feasible W ρ t ∧ L = √ρ}

/-- The Lipschitz constants of the network. -/
def lipschitzBounds (W : Weights n) (b : Biases n) : Set ℝ≥0 :=
  {K | LipschitzWith K (network W b)}

/-! ## The classes of weights -/

/-- All the entries of all the weight matrices are nonnegative. -/
def Nonneg (W : Weights n) : Prop := ∀ k i j, 0 ≤ W k i j

/-- The weights become nonnegative after a change of signs of input coordinates, neurons and output
coordinates: `S (k + 1) * W k * S k` is nonnegative for some diagonal sign matrices `S k`. -/
def Balanced (W : Weights n) : Prop :=
  ∃ s : ∀ k : Fin (ℓ + 2), Fin (n k) → ℝ, (∀ k i, s k i = 1 ∨ s k i = -1) ∧
    ∀ k i j, 0 ≤ s k.succ i * W k i j * s k.castSucc j

/-- Every hidden neuron has a nonzero incoming weight. -/
def NoZeroRow (W : Weights n) : Prop := ∀ (k : Fin ℓ) i, ∃ j, W k.castSucc i j ≠ 0

/-! ## The statement -/

/-- LipSDP-Neuron is exact on ReLU networks with balanced weights, of any depth and any widths.

1. The optimal value (an infimum) is the spectral norm of the product of the weights.
2. For all biases the Lipschitz constant of the network is at most this number, and for some biases
   it is equal to it.
3. If the weights are nonnegative, then for all biases the Lipschitz constant is equal to it.
4. If every hidden neuron has a nonzero incoming weight, then the infimum is a minimum. -/
def Statement : Prop :=
  ∀ (ℓ : ℕ) (n : Fin (ℓ + 2) → ℕ) (W : Weights n), Balanced W →
    IsGLB (certifiedBounds W) ‖product W‖ ∧
    ((∀ b, LipschitzWith ‖product W‖₊ (network W b)) ∧
      ∃ b, IsLeast (lipschitzBounds W b) ‖product W‖₊) ∧
    (Nonneg W → ∀ b, IsLeast (lipschitzBounds W b) ‖product W‖₊) ∧
    (NoZeroRow W → ‖product W‖ ∈ certifiedBounds W)

end LipSDPExactness

import Mathlib

set_option autoImplicit false

/-!
# The threshold for spurious solutions in a family of matrix completion problems

The generalized matrix completion problem `MC(C, u*)` is the minimization of
`∑ C i j (u i u j - u* i u* j)²`. The statement concerns the one-parameter family of instances of
H. Zhang, B. Yalcin, J. Lavaei and S. Sojoudi: `C` has the weights `1` on the diagonal and on the
edges of a graph, `ε` between different vertices of a maximum independent set `S`, and `0`
otherwise, and `u*` is constant on `S` and zero outside `S`.
-/

namespace CompletionThreshold

open Filter Topology

variable {n : ℕ}

/-- The normalization constant of the weights. -/
noncomputable def normalization (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (ε : ℝ) : ℝ :=
  2 * (G.edgeSet.ncard : ℝ) + n + S.card * ((S.card : ℝ) - 1) * ε

open Classical in
/-- The weights of the instance. -/
noncomputable def weight (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (ε : ℝ)
    (i j : Fin n) : ℝ :=
  (if i = j ∨ G.Adj i j then 1 else if i ∈ S ∧ j ∈ S then ε else 0) / normalization G S ε

/-- The ground truth. -/
noncomputable def truth (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then 1 / (S.card : ℝ) else 0

/-- The objective function of the instance. -/
noncomputable def objective (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (ε : ℝ)
    (u : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, weight G S ε i j * (u i * u j - truth S i * truth S j) ^ 2

/-- The first-order and the second-order necessary optimality conditions: in every direction the
first derivative vanishes and the second derivative is nonnegative. -/
def SecondOrderCritical (f : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) : Prop :=
  ∀ v : Fin n → ℝ, deriv (fun t : ℝ => f (u + t • v)) 0 = 0 ∧
    0 ≤ deriv (deriv fun t : ℝ => f (u + t • v)) 0

/-- `u uᵀ` differs from the ground truth. -/
def Spurious (S : Finset (Fin n)) (u : Fin n → ℝ) : Prop :=
  ∃ i j, u i * u j ≠ truth S i * truth S j

/-- With `m = |S|` there is a threshold `τ m = 1 / (m + 1) + o(1 / m)`, equal to `1 / (m + 1)` for
even `m` and to a root of a cubic equation for odd `m ≥ 3`: the instance has a spurious second-order
critical point if and only if `ε ≤ τ m`, and for `ε < τ m` it has a spurious local minimum. -/
def Statement : Prop :=
  ∃ τ : ℕ → ℝ, Tendsto (fun m : ℕ => (m : ℝ) * (τ m - 1 / ((m : ℝ) + 1))) atTop (𝓝 0) ∧
    (∀ m : ℕ, Even m → τ m = 1 / ((m : ℝ) + 1)) ∧
    (∀ m : ℕ, Odd m → 3 ≤ m → 0 < τ m ∧ τ m < 1 / ((m : ℝ) + 1) ∧
      (1 - ((m : ℝ) + 1) * τ m) ^ 3 = τ m ^ 2 * (7 - ((m : ℝ) + 7) * τ m)) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)), 0 < n → G.IsMaximumIndepSet S →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        ((∃ u, SecondOrderCritical (objective G S ε) u ∧ Spurious S u) ↔ ε ≤ τ S.card) ∧
        (ε < τ S.card → ∃ u, IsLocalMin (objective G S ε) u ∧
          SecondOrderCritical (objective G S ε) u ∧ Spurious S u)

end CompletionThreshold

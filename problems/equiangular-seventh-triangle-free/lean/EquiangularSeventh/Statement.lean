import Mathlib

/-!
# Equiangular lines at angle arccos(1/7): the triangle-free class

The case `k = 3` of the conjecture "Balla's conjecture for 1/α is odd" (Ge and Liu,
arXiv:2606.29392v1, Conjecture 5.1): `N_{1/7}(d) ≤ max(1128, ⌊4(d-1)/3⌋)`. `Statement` states
this bound for the configurations of unit vectors with pairwise inner products `±1/7` that
admit a Perron switching (a choice of signs for which the Gram form has a nonnegative maximizer on
the unit sphere) whose graph of the pairs with inner product `-1/7` has no triangle.
-/

set_option autoImplicit false

namespace EquiangularSeventh

open scoped InnerProductSpace

/-- Unit vectors with pairwise inner products `1/7` or `-1/7`. -/
def IsCode {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ⟪v i, v i⟫_ℝ = 1) ∧ ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 1 / 7 ∨ ⟪v i, v j⟫_ℝ = -1 / 7

/-- The graph of the pairs of vectors with inner product `-1/7`. -/
def negGraph {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ⟪v i, v j⟫_ℝ = -1 / 7
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- A Perron switching: the Gram form `z ↦ ‖∑ z_i v_i‖²` has a nonnegative maximizer on the unit
sphere. -/
def PerronCode {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i ^ 2 = 1 ∧
    ∀ z : Fin n → ℝ, ‖∑ i, z i • v i‖ ^ 2 ≤ ‖∑ i, x i • v i‖ ^ 2 * ∑ i, z i ^ 2

/-- **Balla's bound for angle `1/7` in the triangle-free class.** If `n` unit vectors in `ℝ^d` have
pairwise inner products `±1/7`, and for some choice of signs that is a Perron switching the graph of
the pairs with inner product `-1/7` has no triangle, then `n ≤ max 1128 ⌊4(d-1)/3⌋`. -/
def Statement : Prop :=
  ∀ (n d : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)), IsCode v →
    (∃ σ : Fin n → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ PerronCode (fun i => σ i • v i) ∧
      (negGraph (fun i => σ i • v i)).CliqueFree 3) →
    n ≤ max 1128 (4 * (d - 1) / 3)

end EquiangularSeventh

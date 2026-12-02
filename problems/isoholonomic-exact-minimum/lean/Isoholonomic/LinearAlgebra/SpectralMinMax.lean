import Isoholonomic.LinearAlgebra.UnitaryTransition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Individual ordered eigenvalue bounds from actual spectral subspaces -/
noncomputable section
namespace Isoholonomic.LinearAlgebra.SpectralMinMax
open Isoholonomic UnitaryTransition
open scoped BigOperators InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- Two subspaces whose dimensions exceed the ambient dimension meet nontrivially. -/
theorem exists_intersection_ne_zero (V W : Submodule 𝕜 E)
    (h : Module.finrank 𝕜 E < Module.finrank 𝕜 V + Module.finrank 𝕜 W) :
    ∃ x : E, x ∈ V ∧ x ∈ W ∧ x ≠ 0 := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hu := Submodule.finrank_le (V ⊔ W)
  have hp : 0 < Module.finrank 𝕜 (V ⊓ W : Submodule 𝕜 E) := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  exact ⟨x, x.property.1, x.property.2, fun hz => hx (Subtype.ext hz)⟩

/-- Strictly separated Rayleigh bounds prohibit a dimension-forced intersection. -/
theorem rayleigh_separation (D : E →ₗ[𝕜] E) (V W : Submodule 𝕜 E) (a b : ℝ)
    (hlow : ∀ x ∈ V, a * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (D x)))
    (hupp : ∀ x ∈ W, RCLike.re (inner 𝕜 x (D x)) ≤ b * ‖x‖ ^ 2)
    (hdim : Module.finrank 𝕜 E < Module.finrank 𝕜 V + Module.finrank 𝕜 W) : a ≤ b := by
  obtain ⟨x, hxV, hxW, hx⟩ := exists_intersection_ne_zero V W hdim
  have hn : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have h := (hlow x hxV).trans (hupp x hxW)
  nlinarith

/-- Coordinates outside a leading spectral span vanish literally. -/
theorem leading_coefficient_zero {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E)
    (k : ℕ) {x : E} (hx : x ∈ leadingSubspace b k) (i : Fin n) (hi : k ≤ i.val) :
    inner 𝕜 (b i) x = 0 := by
  have hp := Submodule.inner_starProjection_left_eq_right (leadingSubspace b k) (b i) x
  rw [leadingSubspace_starProjection_basis, if_neg (Nat.not_lt.mpr hi),
    (leadingSubspace b k).starProjection_eq_self_iff.mpr hx, inner_zero_left] at hp
  exact hp.symm

/-- Coordinates in the discarded complement vanish inside the leading span. -/
theorem trailing_coefficient_zero {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E)
    (k : ℕ) {x : E} (hx : x ∈ (leadingSubspace b k)ᗮ) (i : Fin n) (hi : i.val < k) :
    inner 𝕜 (b i) x = 0 := by
  rw [Submodule.mem_orthogonal] at hx
  apply hx (b i)
  exact (leadingSubspace b k).starProjection_eq_self_iff.mp
    (by rw [leadingSubspace_starProjection_basis, if_pos hi])

/-- Every vector in the first `k+1` eigenvectors has Rayleigh quotient at least lambda_k. -/
theorem leading_rayleigh (D : E →ₗ[𝕜] E) (hD : D.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) {x : E}
    (hx : x ∈ leadingSubspace (hD.eigenvectorBasis rfl) (k.val + 1)) :
    hD.eigenvalues rfl k * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (D x)) := by
  rw [diagonal_quadratic (hD.eigenvectorBasis rfl) D _ (hD.apply_eigenvectorBasis rfl),
    ← (hD.eigenvectorBasis rfl).sum_sq_norm_inner_right, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val ≤ k.val
  · exact mul_le_mul_of_nonneg_right (hD.eigenvalues_antitone rfl hi) (sq_nonneg _)
  · rw [leading_coefficient_zero _ _ hx i (by omega), norm_zero, zero_pow (by decide)]
    simp

/-- Every vector orthogonal to the first `k` eigenvectors has quotient at most lambda_k. -/
theorem trailing_rayleigh (D : E →ₗ[𝕜] E) (hD : D.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) {x : E}
    (hx : x ∈ (leadingSubspace (hD.eigenvectorBasis rfl) k.val)ᗮ) :
    RCLike.re (inner 𝕜 x (D x)) ≤ hD.eigenvalues rfl k * ‖x‖ ^ 2 := by
  rw [diagonal_quadratic (hD.eigenvectorBasis rfl) D _ (hD.apply_eigenvectorBasis rfl),
    ← (hD.eigenvectorBasis rfl).sum_sq_norm_inner_right, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : k.val ≤ i.val
  · exact mul_le_mul_of_nonneg_right (hD.eigenvalues_antitone rfl hi) (sq_nonneg _)
  · rw [trailing_coefficient_zero _ _ hx i (by omega), norm_zero, zero_pow (by decide)]
    simp

/-- Courant--Fischer upper bound in the canonical ordered eigenvalues. -/
theorem eigenvalue_le_of_subspace (D : E →ₗ[𝕜] E) (hD : D.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) (W : Submodule 𝕜 E) (a : ℝ)
    (hW : Module.finrank 𝕜 E ≤ k.val + Module.finrank 𝕜 W)
    (hupper : ∀ x ∈ W, RCLike.re (inner 𝕜 x (D x)) ≤ a * ‖x‖ ^ 2) :
    hD.eigenvalues rfl k ≤ a := by
  apply rayleigh_separation D (leadingSubspace (hD.eigenvectorBasis rfl) (k.val + 1)) W
    (hD.eigenvalues rfl k) a (fun _ hx => leading_rayleigh D hD k hx) hupper
  rw [finrank_leadingSubspace, Nat.min_eq_left k.isLt]
  omega

/-- Courant--Fischer lower bound, retaining arbitrary internal spectral multiplicities. -/
theorem le_eigenvalue_of_subspace (D : E →ₗ[𝕜] E) (hD : D.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) (V : Submodule 𝕜 E) (a : ℝ)
    (hV : k.val < Module.finrank 𝕜 V)
    (hlower : ∀ x ∈ V, a * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (D x))) :
    a ≤ hD.eigenvalues rfl k := by
  apply rayleigh_separation D V (leadingSubspace (hD.eigenvectorBasis rfl) k.val)ᗮ
    a (hD.eigenvalues rfl k) hlower (fun _ hx => trailing_rayleigh D hD k hx)
  have hd := Submodule.finrank_add_finrank_orthogonal
    (leadingSubspace (hD.eigenvectorBasis rfl) k.val)
  rw [finrank_leadingSubspace, Nat.min_eq_left k.isLt.le] at hd
  omega

end Isoholonomic.LinearAlgebra.SpectralMinMax

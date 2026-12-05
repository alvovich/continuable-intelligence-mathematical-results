import Mathlib

set_option autoImplicit false

/-!
# Exact stabilizer rank of two, three and four copies of the T state

A vector of `m` qubits is a function `ψ : (Fin m → ZMod 2) → ℂ`, its values being the amplitudes in
the computational basis. Norms play no role: the stabilizer rank does not change under nonzero
scalars, so stabilizer states and the T state are not normalized.
-/

namespace StabRankGalois

/-- The labels of the computational basis of `m` qubits: bit strings with addition modulo two. -/
abbrev Bits (m : ℕ) : Type := Fin m → ZMod 2

/-- The Pauli operator `Z^v X^u`: `(Z^v X^u ψ) x = (-1) ^ (v · x) * ψ (x + u)`. -/
noncomputable def pauli {m : ℕ} (u v : Bits m) (ψ : Bits m → ℂ) : Bits m → ℂ :=
  fun x => (-1) ^ (v ⬝ᵥ x).val * ψ (x + u)

/-- A (not normalized) stabilizer state of `m` qubits: a nonzero common eigenvector of the Pauli
operators `Z^v X^u` with `(u, v)` in some `m`-dimensional subspace of `𝔽₂^m × 𝔽₂^m`. (Pauli
operators with a common eigenvector commute, so the subspace is a maximal isotropic one, and the
operators with their eigenvalues as phases form a stabilizer group with `2 ^ m` elements.) -/
def IsStabilizer {m : ℕ} (ψ : Bits m → ℂ) : Prop :=
  ψ ≠ 0 ∧ ∃ L : Submodule (ZMod 2) (Bits m × Bits m), Module.finrank (ZMod 2) L = m ∧
    ∀ p ∈ L, ∃ μ : ℂ, pauli p.1 p.2 ψ = μ • ψ

/-- `ψ` is a linear combination, with complex coefficients, of `r` stabilizer states. -/
def IsCombination {m : ℕ} (ψ : Bits m → ℂ) (r : ℕ) : Prop :=
  ∃ φ : Fin r → Bits m → ℂ, (∀ j, IsStabilizer (φ j)) ∧ ∃ c : Fin r → ℂ, ψ = ∑ j, c j • φ j

/-- The stabilizer rank: the least number of stabilizer states with `ψ` in their complex span. -/
noncomputable def stabRank {m : ℕ} (ψ : Bits m → ℂ) : ℕ :=
  sInf {r : ℕ | IsCombination ψ r}

/-- The tensor power `T^{⊗ m}` of the vector `T = |0⟩ + e^{iπ/4} |1⟩` (not normalized): the
amplitude at `x` is the product over the qubits of the amplitudes of `T`. -/
noncomputable def magic (m : ℕ) : Bits m → ℂ :=
  fun x => ∏ j, if x j = 0 then 1 else Complex.exp (Real.pi * Complex.I / 4)

/-- The stabilizer rank of two, three and four copies of the T state is two, three and four. -/
def Statement : Prop :=
  stabRank (magic 2) = 2 ∧ stabRank (magic 3) = 3 ∧ stabRank (magic 4) = 4

end StabRankGalois

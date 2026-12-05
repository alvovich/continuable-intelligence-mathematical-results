import Mathlib

/-!
# Composition of two PPT maps with cyclic sign covariance, dimension four

The cyclic sign group `CDO(d)` consists of the permutation matrices of the cyclic shifts with the
entries `1` replaced by signs (arXiv:2501.04786v2, Definition IV.1). A linear map `Φ` of the
complex `4 × 4` matrices is covariant if `Φ (U X Uᵀ) = U (Φ X) Uᵀ` for every `U` of `CDO(4)`; its
Choi matrix is then invariant as in Definition IV.3 of that paper. The rows and the columns are
indexed by `ℤ/4`.
-/

set_option autoImplicit false

namespace CyclicSignPPT

open Matrix
open scoped ComplexOrder

/-- The `4 × 4` complex matrices. -/
abbrev Mat := Matrix (ZMod 4) (ZMod 4) ℂ

/-- The signed cyclic permutation: the entry at `(i, j)` is the sign `ε i` if `i = j + k`, and `0`
otherwise. -/
def signedShift (k : ZMod 4) (ε : ZMod 4 → ℤˣ) : Mat :=
  Matrix.of fun i j => if i = j + k then ((ε i : ℤ) : ℂ) else 0

/-- Covariance for the cyclic sign group. -/
def CyclicSignCovariant (Φ : Mat →ₗ[ℂ] Mat) : Prop :=
  ∀ (k : ZMod 4) (ε : ZMod 4 → ℤˣ) (X : Mat),
    Φ (signedShift k ε * X * (signedShift k ε)ᵀ) =
      signedShift k ε * Φ X * (signedShift k ε)ᵀ

/-- The Choi matrix `∑ E_{ij} ⊗ Φ (E_{ij})`: the entry at `((i, k), (j, l))` is
`Φ (E_{ij})_{kl}`. -/
def choi (Φ : Mat →ₗ[ℂ] Mat) : Matrix (ZMod 4 × ZMod 4) (ZMod 4 × ZMod 4) ℂ :=
  Matrix.of fun x y => Φ (Matrix.single x.1 y.1 1) x.2 y.2

/-- The partial transpose in the second factor. -/
def partialTranspose (M : Matrix (ZMod 4 × ZMod 4) (ZMod 4 × ZMod 4) ℂ) :
    Matrix (ZMod 4 × ZMod 4) (ZMod 4 × ZMod 4) ℂ :=
  Matrix.of fun x y => M (x.1, y.2) (y.1, x.2)

/-- The Choi matrix and its partial transpose are positive semidefinite. -/
def IsPPT (Φ : Mat →ₗ[ℂ] Mat) : Prop :=
  (choi Φ).PosSemidef ∧ (partialTranspose (choi Φ)).PosSemidef

/-- The Choi matrix is a finite sum of the projections `(v ⊗ w) (v ⊗ w)ᴴ` on product vectors. -/
def EntanglementBreaking (Φ : Mat →ₗ[ℂ] Mat) : Prop :=
  ∃ (n : ℕ) (v w : Fin n → ZMod 4 → ℂ), ∀ i k j l : ZMod 4,
    choi Φ (i, k) (j, l) = ∑ r, v r i * w r k * star (v r j * w r l)

/-- The composition of two PPT maps with cyclic sign covariance is entanglement breaking. -/
def Statement : Prop :=
  ∀ Φ Ψ : Mat →ₗ[ℂ] Mat, CyclicSignCovariant Φ → CyclicSignCovariant Ψ → IsPPT Φ → IsPPT Ψ →
    EntanglementBreaking (Φ ∘ₗ Ψ)

end CyclicSignPPT

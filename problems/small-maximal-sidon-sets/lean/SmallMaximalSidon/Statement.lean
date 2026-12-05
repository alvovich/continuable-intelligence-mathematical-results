import Mathlib

set_option autoImplicit false

namespace SmallMaximalSidon

/-- The linear code `C` has minimum distance `d`. -/
def HasMinDist {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) : Prop :=
  (∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) ∧ ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = d

/-- The linear code `C` has covering radius `R`. -/
def HasCoveringRadius {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (R : ℕ) : Prop :=
  (∀ v : Fin n → ZMod 2, ∃ c ∈ C, hammingDist v c ≤ R) ∧
    ∃ v : Fin n → ZMod 2, ∀ c ∈ C, R ≤ hammingDist v c

/-- There is a binary linear code of length `n`, redundancy `r`, minimum distance `d` and
covering radius `R`. -/
def LinearCodeExists (n r d R : ℕ) : Prop :=
  ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2),
    Module.finrank (ZMod 2) C + r = n ∧ HasMinDist C d ∧ HasCoveringRadius C R

/-- Linear codes with the parameters `(2^m + 2^(m-1) - 2, 2^(2^m + 2^(m-1) - 2 - (3m - 2)), 5) 3`
exist for every even `m ≥ 4`. -/
def StatementStruik : Prop :=
  ∀ m : ℕ, 4 ≤ m → Even m → LinearCodeExists (2 ^ m + 2 ^ (m - 1) - 2) (3 * m - 2) 5 3

/-- Linear codes with distance 5 and covering radius 3 of redundancy `3 m`, `m ≥ 3` odd. -/
def StatementThree : Prop :=
  ∀ m : ℕ, 3 ≤ m → Odd m → LinearCodeExists (3 * 2 ^ m - 3) (3 * m) 5 3

/-- Linear codes with distance 5 and covering radius 3 of redundancy `3 m + 2`, `m ≥ 5` odd. -/
def StatementFive : Prop :=
  ∀ m : ℕ, 5 ≤ m → Odd m → LinearCodeExists (3 * 2 ^ m - 1) (3 * m + 2) 5 3

/-- A Sidon set in a group of exponent two: the sums of two distinct elements are distinct. -/
def IsSidon {G : Type*} [Add G] (A : Set G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → c ≠ d → a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- A Sidon set that is not contained in a larger Sidon set. -/
def IsMaximalSidon {G : Type*} [Add G] (A : Set G) : Prop :=
  IsSidon A ∧ ∀ B : Set G, IsSidon B → A ⊆ B → B = A

/-- For `r` congruent to 3, 4 or 5 modulo 6 the space `F₂ʳ` has a maximal Sidon set of size at
most `3 · 2^(r/3)`. -/
def StatementSidon : Prop :=
  ∀ r : ℕ, r % 6 = 3 ∨ r % 6 = 4 ∨ r % 6 = 5 →
    ∃ A : Finset (Fin r → ZMod 2),
      IsMaximalSidon (A : Set (Fin r → ZMod 2)) ∧ A.card ^ 3 ≤ 27 * 2 ^ r

end SmallMaximalSidon

import Mathlib

/-!
# Exact T-count of layered products of Pauli rotations, and exact T-depth for long layers

Qubits are numbered by `Fin n`; a computational basis vector is a function `Fin n → Fin 2`.
A circuit is ancilla-free; Clifford unitaries (with all global phases) are free.
-/

set_option autoImplicit false

namespace PauliLayers

open Matrix Complex

/-- Labels of the `n`-qubit Pauli operators: a pair `(a, b)` of bits at every qubit. -/
abbrev Label (n : ℕ) := Fin n → ZMod 2 × ZMod 2

/-- The computational basis of `n` qubits. -/
abbrev Index (n : ℕ) := Fin n → Fin 2

/-- The four one-qubit Pauli matrices: `(0,0) ↦ 1`, `(1,0) ↦ X`, `(0,1) ↦ Z`, `(1,1) ↦ Y`. -/
def sigma (p : ZMod 2 × ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if p = (0, 0) then 1
  else if p = (1, 0) then !![0, 1; 1, 0]
  else if p = (0, 1) then !![1, 0; 0, -1]
  else !![0, -I; I, 0]

/-- The Pauli operator with label `p`: the tensor product of the one-qubit matrices. -/
def pauli {n : ℕ} (p : Label n) : Matrix (Index n) (Index n) ℂ :=
  Matrix.of fun u v => ∏ j, sigma (p j) (u j) (v j)

/-- The symplectic form on labels: `0` if the two Pauli operators commute, `1` if they
anticommute. -/
def symp {n : ℕ} (p q : Label n) : ZMod 2 :=
  ∑ j, ((p j).1 * (q j).2 + (p j).2 * (q j).1)

/-- The Pauli rotation `exp(-i s π P / 8)` with sign `s = ±1` about the Pauli operator `P`. -/
noncomputable def rot {n : ℕ} (a : Label n × ℤˣ) : Matrix (Index n) (Index n) ℂ :=
  (Real.cos (Real.pi / 8) : ℂ) • 1 - (((a.2 : ℤ) : ℂ) * Real.sin (Real.pi / 8) * I) • pauli a.1

/-- A Clifford unitary: a unitary that maps every Pauli operator, by conjugation, to a Pauli
operator up to sign. -/
def IsClifford {n : ℕ} (C : Matrix (Index n) (Index n) ℂ) : Prop :=
  C ∈ unitaryGroup (Index n) ℂ ∧
    ∀ p : Label n, ∃ (q : Label n) (s : ℤˣ), C * pauli p * Cᴴ = ((s : ℤ) : ℂ) • pauli q

/-- The product of the gates `T = diag(1, exp(iπ/4))` on the qubits of `S`. -/
noncomputable def tLayer {n : ℕ} (S : Finset (Fin n)) : Matrix (Index n) (Index n) ℂ :=
  diagonal fun u => ∏ j ∈ S, if u j = 1 then exp (I * (Real.pi / 4)) else 1

/-- `TCircuit m U`: the unitary `U` is a product of Clifford unitaries and `m` gates `T`, each on
one qubit. -/
inductive TCircuit {n : ℕ} : ℕ → Matrix (Index n) (Index n) ℂ → Prop
  | clifford {C : Matrix (Index n) (Index n) ℂ} : IsClifford C → TCircuit 0 C
  | gate {m : ℕ} {U C : Matrix (Index n) (Index n) ℂ} (j : Fin n) :
      TCircuit m U → IsClifford C → TCircuit (m + 1) (U * tLayer {j} * C)

/-- `TDepthCircuit d U`: the unitary `U` is a product of Clifford unitaries and `d` layers, each a
product of gates `T` on some set of qubits. -/
inductive TDepthCircuit {n : ℕ} : ℕ → Matrix (Index n) (Index n) ℂ → Prop
  | clifford {C : Matrix (Index n) (Index n) ℂ} : IsClifford C → TDepthCircuit 0 C
  | layer {d : ℕ} {U C : Matrix (Index n) (Index n) ℂ} (S : Finset (Fin n)) :
      TDepthCircuit d U → IsClifford C → TDepthCircuit (d + 1) (U * tLayer S * C)

/-- A word: a list of layers, each a list of signed Pauli labels. -/
abbrev Word (n : ℕ) := List (List (Label n × ℤˣ))

/-- The product of the rotations of a word, in the order of writing. -/
noncomputable def wordUnitary {n : ℕ} (w : Word n) : Matrix (Index n) (Index n) ℂ :=
  (w.flatten.map rot).prod

/-- The span over `F₂` of the labels of a layer: the labels of all products of its operators. -/
def layerSpan {n : ℕ} (L : List (Label n × ℤˣ)) : Submodule (ZMod 2) (Label n) :=
  Submodule.span (ZMod 2) {p | ∃ a ∈ L, a.1 = p}

/-- A layer: pairwise commuting Pauli operators, no nonempty product of which is a multiple of the
identity. -/
def IsLayer {n : ℕ} (L : List (Label n × ℤˣ)) : Prop :=
  (∀ a ∈ L, ∀ b ∈ L, symp a.1 b.1 = 0) ∧
    LinearIndependent (ZMod 2) fun i : Fin L.length => (L.get i).1

/-- `L'` is linked to `L`: every nontrivial product of operators of `L'` anticommutes with some
operator of `L`. -/
def Linked {n : ℕ} (L L' : List (Label n × ℤˣ)) : Prop :=
  ∀ q ∈ layerSpan L', q ≠ 0 → ∃ a ∈ L, symp a.1 q = 1

/-- A layered word: every layer is linked to the preceding one. -/
def IsLayered {n : ℕ} (w : Word n) : Prop :=
  (∀ L ∈ w, IsLayer L) ∧ w.IsChain Linked

/-- The number of rotations of a layered word, or of a word that is layered when read backwards,
is the exact T-count of its product. If this number is larger than `n` times the number of layers
minus one (for example, if there is at least one layer and every layer consists of `n ≥ 1`
operators), the number of layers is the exact T-depth. -/
def Statement : Prop :=
  ∀ (n : ℕ) (w : Word n), IsLayered w ∨ IsLayered (w.reverse) →
    IsLeast {m | TCircuit m (wordUnitary w)} w.flatten.length ∧
      (n * (w.length - 1) < w.flatten.length →
        IsLeast {d | TDepthCircuit d (wordUnitary w)} w.length)

/-! ### Arbitrary words: residues modulo `√2` -/

/-- The action of one rotation about `P_p` on residues: `F₂`-valued functions of Pauli labels. -/
def step {n : ℕ} (p : Label n) (v : Label n → ZMod 2) (q : Label n) : ZMod 2 :=
  if symp p q = 1 then v q + v (q + p) else 0

/-- The action of a list of rotations on residues. -/
def run {n : ℕ} (l : List (Label n × ℤˣ)) (v : Label n → ZMod 2) : Label n → ZMod 2 :=
  l.foldl (fun v a => step a.1 v) v

/-- The coefficients of `X` in the Pauli operators are of the form `(a + b √2) / √2 ^ k` with
integers `a`, `b`. -/
def DenominatorLE {n : ℕ} (k : ℕ) (X : Matrix (Index n) (Index n) ℂ) : Prop :=
  ∃ a b : Label n → ℤ, ((√2 : ℝ) : ℂ) ^ k • X =
    ∑ q, ((a q : ℂ) + (b q : ℂ) * ((√2 : ℝ) : ℂ)) • pauli q

/-- For the product `U` of `N ≥ 1` rotations, `N` is a denominator exponent of all operators
`U* P U`, and it is the least one exactly when the product of the residue maps is not zero; in this
case the T-count of `U` is `N`. -/
def StatementCriterion : Prop :=
  ∀ (n : ℕ) (l : List (Label n × ℤˣ)), l ≠ [] →
    (∀ q, DenominatorLE l.length (((l.map rot).prod)ᴴ * pauli q * (l.map rot).prod)) ∧
      ((∀ q, DenominatorLE (l.length - 1) (((l.map rot).prod)ᴴ * pauli q * (l.map rot).prod)) ↔
        ∀ q, run l (Pi.single q 1) = 0) ∧
      ((∃ q, run l (Pi.single q 1) ≠ 0) → IsLeast {m | TCircuit m ((l.map rot).prod)} l.length)

end PauliLayers

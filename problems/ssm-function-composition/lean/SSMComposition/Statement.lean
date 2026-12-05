import Mathlib

set_option autoImplicit false

/-!
# Function composition by multi-layer state space models

The generalized `L`-layer state space model (SSM) with state dimension `d`, its finite precision
`p`, the `K`-function composition task in the blockwise table encoding, and four statements:

* `WidthStatement`: at no depth `L` is `d p` bounded below by a constant times `N`;
* `SquareStatement`: tasks whose complexity is `d² p`, solvable with `d p = O(√N)`;
* `DepthStatement`: the deterministic lower bound `N ≤ 2 L (d² + d) p + 1` for every `K ≥ L`;
* `DiagonalStatement`: the same with `2 d p` for diagonal transitions, and a construction at
  `K = L` with `d = N`.

Elements of `[N]` are the numbers `0, …, N - 1`; times start at `1`, as in the stream encoding.
-/

namespace SSMComposition

open Matrix

/-- A generalized SSM with `L` layers, state dimension `d` and layer width `m`, for one fixed input
length (so every component may depend on the length). Tokens are natural numbers. Layers are
`1, …, L`; the components at other layer indices are never used. No relation between the components
is required. -/
structure SSM (L d m : ℕ) where
  /-- The embedding `emb(x_t, t)`. -/
  emb : ℕ → ℕ → Fin m → ℝ
  /-- The fixed initial state `h_{ℓ,0}`. -/
  init : ℕ → Fin d → ℝ
  /-- The transition matrix of layer `ℓ` at time `t`, a function of the layer input. -/
  A : ℕ → ℕ → (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℝ
  /-- The input matrix of layer `ℓ` at time `t`, a function of the layer input. -/
  B : ℕ → ℕ → (Fin m → ℝ) → Matrix (Fin d) (Fin m) ℝ
  /-- The readout `out_{ℓ,t}`. -/
  out : ℕ → ℕ → (Fin d → ℝ) → (Fin m → ℝ) → Fin m → ℝ

namespace SSM

variable {L d m : ℕ} (S : SSM L d m)

/-- The states of layer `ℓ` on the sequence `u` of layer inputs:
`h_t = A_{ℓ,t} h_{t-1} + B_{ℓ,t} u_t`. -/
noncomputable def scan (ℓ : ℕ) (u : ℕ → Fin m → ℝ) : ℕ → Fin d → ℝ
  | 0 => S.init ℓ
  | t + 1 => S.A ℓ (t + 1) (u (t + 1)) *ᵥ scan ℓ u t + S.B ℓ (t + 1) (u (t + 1)) *ᵥ u (t + 1)

/-- The output `y_{ℓ,t}` of layer `ℓ` at time `t` on the token stream `x`; `y_{0,t}` is the
embedding of the token. -/
noncomputable def y (x : ℕ → ℕ) : ℕ → ℕ → Fin m → ℝ
  | 0, t => S.emb (x t) t
  | ℓ + 1, t => S.out (ℓ + 1) t (S.scan (ℓ + 1) (y x ℓ) t) (y x ℓ t)

/-- The state `h_{ℓ,t}` of layer `ℓ ≥ 1` at time `t` on the token stream `x`. -/
noncomputable def h (x : ℕ → ℕ) (ℓ t : ℕ) : Fin d → ℝ := S.scan ℓ (S.y x (ℓ - 1)) t

/-- The composed affine map `v ↦ M v + w` of layer `ℓ ≥ 1` over the times `s + 1, …, s + k` on the
token stream `x`, given as the pair `(M, w)`. -/
noncomputable def segment (x : ℕ → ℕ) (ℓ s : ℕ) : ℕ → Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)
  | 0 => (1, 0)
  | k + 1 =>
    (S.A ℓ (s + k + 1) (S.y x (ℓ - 1) (s + k + 1)) * (segment x ℓ s k).1,
      S.A ℓ (s + k + 1) (S.y x (ℓ - 1) (s + k + 1)) *ᵥ (segment x ℓ s k).2 +
        S.B ℓ (s + k + 1) (S.y x (ℓ - 1) (s + k + 1)) *ᵥ S.y x (ℓ - 1) (s + k + 1))

/-- The transition matrices of the layers are diagonal. -/
def IsDiagonal : Prop := ∀ ℓ t v, (S.A ℓ t v).IsDiag

end SSM

/-- A task: instances, the common length of their token streams, the stream of an instance (token
at time `t`, for `1 ≤ t ≤ length`) and the answer. -/
structure Task where
  /-- The instances. -/
  Instance : Type
  /-- The input length `n`. -/
  length : ℕ
  /-- The token at a time. -/
  stream : Instance → ℕ → ℕ
  /-- The required answer. -/
  answer : Instance → ℕ

/-- The network output at the final time determines the answer, on every instance. -/
def Solves {L d m : ℕ} (S : SSM L d m) (T : Task) : Prop :=
  ∃ dec : (Fin m → ℝ) → ℕ, ∀ I, dec (S.y (T.stream I) L T.length) = T.answer I

/-- Precision `p` of the interval summaries: some set of at most `2 ^ p` reals contains all entries
of the composed affine maps of all nonempty time intervals, for all layers and instances (arithmetic
is exact). With intervals of length one this covers the transition matrices and the vectors
`B_{ℓ,t} y_{ℓ-1,t}`. The lower bounds assume only this. -/
def HasPrecision {L d m : ℕ} (S : SSM L d m) (T : Task) (p : ℕ) : Prop :=
  ∃ V : Finset ℝ, V.card ≤ 2 ^ p ∧
    ∀ (I : T.Instance) (ℓ s k : ℕ), 1 ≤ ℓ → ℓ ≤ L → 1 ≤ k → s + k ≤ T.length →
      (∀ i j, (S.segment (T.stream I) ℓ s k).1 i j ∈ V) ∧
        ∀ i, (S.segment (T.stream I) ℓ s k).2 i ∈ V

/-- Full precision `p`: some set of at most `2 ^ p` reals contains the entries of all interval
summaries, and also all entries of the matrices `B`, all states and all layer outputs (embeddings
included) that occur on the instances. The constructions have this stronger property. -/
def HasFullPrecision {L d m : ℕ} (S : SSM L d m) (T : Task) (p : ℕ) : Prop :=
  ∃ V : Finset ℝ, V.card ≤ 2 ^ p ∧
    ∀ I : T.Instance,
      (∀ ℓ s k : ℕ, 1 ≤ ℓ → ℓ ≤ L → 1 ≤ k → s + k ≤ T.length →
        (∀ i j, (S.segment (T.stream I) ℓ s k).1 i j ∈ V) ∧
          ∀ i, (S.segment (T.stream I) ℓ s k).2 i ∈ V) ∧
      (∀ ℓ t : ℕ, 1 ≤ ℓ → ℓ ≤ L → 1 ≤ t → t ≤ T.length →
        (∀ i j, S.B ℓ t (S.y (T.stream I) (ℓ - 1) t) i j ∈ V) ∧
          ∀ i, S.h (T.stream I) ℓ t i ∈ V) ∧
      (∀ ℓ i, 1 ≤ ℓ → ℓ ≤ L → S.init ℓ i ∈ V) ∧
      ∀ ℓ t i, ℓ ≤ L → 1 ≤ t → t ≤ T.length → S.y (T.stream I) ℓ t i ∈ V

/-- The canonical blockwise stream: the token at time `1` is `a`, then the tables follow one after
another, each in the order of its `N` arguments. With `i` and `j` counted from `0`, the entry `j` of
table `i` is the token at time `2 + i N + j`. -/
def tableStream (N a : ℕ) (table : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  if t ≤ 1 then a else table ((t - 2) / N) ((t - 2) % N)

/-- The pointers `x_0 = a`, `x_{i+1} = f_i(x_i)`. -/
def pointer {N K : ℕ} (a : Fin N) (f : Fin K → Fin N → Fin N) : ℕ → Fin N
  | 0 => a
  | i + 1 => if hi : i < K then f ⟨i, hi⟩ (pointer a f i) else pointer a f i

/-- The `K`-function composition task on `[N]`: an element `a` and functions `f_0, …, f_{K-1}`, the
answer is `f_{K-1}(⋯ f_0(a) ⋯)`. -/
def composition (N K : ℕ) : Task where
  Instance := Fin N × (Fin K → Fin N → Fin N)
  length := 1 + K * N
  stream I := tableStream N I.1 fun i j =>
    if hij : i < K ∧ j < N then I.2 ⟨i, hij.1⟩ ⟨j, hij.2⟩ else 0
  answer I := pointer I.1 I.2 K

/-- The composition task with a Boolean last table: an element `a`, functions `f_0, …, f_{k-1}` on
`[N]` and a table `g : [N] → {0, 1}`, the answer is the bit `g(f_{k-1}(⋯ f_0(a) ⋯))`. There are
`k + 1` tables. -/
def booleanComposition (N k : ℕ) : Task where
  Instance := Fin N × (Fin k → Fin N → Fin N) × (Fin N → Bool)
  length := 1 + (k + 1) * N
  stream I := tableStream N I.1 fun i j =>
    if hij : i < k ∧ j < N then I.2.1 ⟨i, hij.1⟩ ⟨j, hij.2⟩
    else if hj : j < N then (I.2.2 ⟨j, hj⟩).toNat else 0
  answer I := (I.2.2 (pointer I.1 I.2.1 k)).toNat

/-- `L` layers solve the composition of `L + 3` functions on `[N]` with state dimension `9 ρ ^ 15`
whenever `N ≤ ρ ^ 16`, with at most `log₂ N + 1` bits. Hence for no depth `L ≥ 1` is there a
constant `C` such that `N ≤ C d p` for all `N ≥ 2` and all `L`-layer SSMs solving the
`(L + 3)`-function composition task on `[N]`. -/
def WidthStatement : Prop :=
  (∀ L N ρ : ℕ, 1 ≤ L → 1 ≤ N → N ≤ ρ ^ 16 →
    ∃ (m : ℕ) (S : SSM L (9 * ρ ^ 15) m), Solves S (composition N (L + 3)) ∧
      HasFullPrecision S (composition N (L + 3)) (Nat.log 2 N + 1)) ∧
  ∀ L : ℕ, 1 ≤ L → ¬ ∃ C : ℝ, ∀ (N d m p : ℕ) (S : SSM L d m), 2 ≤ N →
    Solves S (composition N (L + 3)) → HasFullPrecision S (composition N (L + 3)) p →
      (N : ℝ) ≤ C * (d * p)

/-- For every depth `k + 1` the composition task with `k` functions and a Boolean last table has
`d² p` as its resource: every SSM of depth `k + 1` solving it satisfies
`N ≤ 2 (k + 1) (d² + d) p + 1`, and some SSM of depth `k + 1` solves it with `d² ≤ 36 N` and
`p = 1`, so that `d² p = O(N)` and `d p = O(√N)`. -/
def SquareStatement : Prop :=
  ∀ k : ℕ,
    (∀ (N d m p : ℕ) (S : SSM (k + 1) d m), Solves S (booleanComposition N k) →
      HasPrecision S (booleanComposition N k) p → N ≤ 2 * (k + 1) * (d ^ 2 + d) * p + 1) ∧
    ∀ N : ℕ, 1 ≤ N → ∃ (d m : ℕ) (S : SSM (k + 1) d m), d ^ 2 ≤ 36 * N ∧
      Solves S (booleanComposition N k) ∧ HasFullPrecision S (booleanComposition N k) 1

/-- For every `K ≥ L ≥ 1`, an `L`-layer SSM solving the `K`-function composition task on `[N]`
satisfies `N ≤ 2 L (d² + d) p + 1`. -/
def DepthStatement : Prop :=
  ∀ (K L N d m p : ℕ) (S : SSM L d m), 1 ≤ L → L ≤ K → Solves S (composition N K) →
    HasPrecision S (composition N K) p → N ≤ 2 * L * (d ^ 2 + d) * p + 1

/-- Diagonal transitions. For every `K ≥ L ≥ 1`, an `L`-layer diagonal SSM solving the `K`-function
composition task satisfies `N ≤ 4 L d p + 1`; and at `K = L` a diagonal SSM with `d = N` and at most
`log₂ N + 1` bits solves it. -/
def DiagonalStatement : Prop :=
  (∀ (K L N d m p : ℕ) (S : SSM L d m), S.IsDiagonal → 1 ≤ L → L ≤ K →
    Solves S (composition N K) → HasPrecision S (composition N K) p →
      N ≤ 4 * L * d * p + 1) ∧
  ∀ L N : ℕ, 1 ≤ L → 1 ≤ N → ∃ (m : ℕ) (S : SSM L N m), S.IsDiagonal ∧
    Solves S (composition N L) ∧ HasFullPrecision S (composition N L) (Nat.log 2 N + 1)

end SSMComposition

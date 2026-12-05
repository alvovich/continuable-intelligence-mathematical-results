import BCMPK11.Games

/-!
# The residual-index theorem

The statement is ours. The game notions are those of arXiv:2611.10136v1 (Definition 10 and the
strategies with memory of Section 4.1), in the module `BCMPK11.Games`.

For a strategy `σ` of a player `pl` and a history `h` consistent with `σ` that ends at a position
`v`, the residual `σ|h` is the strategy that `σ` plays after `h`: it sends a continuation `g` (a
finite path from `v` that ends at a position of `pl`) to the edge `σ(h g)`. The residual index
`ι_σ(v)` is the number of distinct residuals `σ|h` over the σ-histories `h` that end at `v`.

**Theorem (residual index).** For every game `G` on a tree-like arena (Definition 1, Item 1 of
arXiv:2611.10136v1), with the strategies and memory of Definition 10 and Section 4.1 of
arXiv:2611.10136v1 (any winning condition), every player
`pl` and every `k : ℕ`: `pl` wins `G` with
at most `k` memory states iff `pl` has a winning strategy
`σ` with `ι_σ(v) ≤ k` at every position `v`.

Encoding.
* A continuation from `x` is a finite list of edges read from `x` (`IsPathFrom`); its end
  position is `endFrom A x g` (`x` for the empty list). `endPos A h` is `endFrom A A.init h`
  by definition, and `endPos (h ++ g) = endFrom (endPos h) g` (`endPos_append`).
* The residual `residual σ h` is a function `List A.Edge → Option A.Edge`: on a continuation `g`
  from `endPos h` that ends at a position of `pl` it is `some (σ.move (h ++ g) _)`, on every other
  list it is `none`. The set of admissible `g` depends on `endPos h` only. So two residuals at the
  same position are equal as functions iff they agree on every continuation from that position that
  ends at a position of `pl`; this is the equality "pointwise on all such `g`".
* `residualIndex σ v` is the `Set.encard` of the set of residuals `residual σ h` over σ-histories
  `h` with `endPos h = v`; positions reached by no σ-history have index `0`.

No finiteness of `D`, `Q` or `Λ` is assumed: the theorem holds for every game of Definition 10 of
arXiv:2611.10136v1 with
these types arbitrary, and the finite cases of the source are instances.

Degenerate values of `k`. At `k = 0` both sides are false for every game: a memory set contains
`m0`, and the empty history is a σ-history ending at the initial position, so its residual makes
`ι_σ(A.init) ≥ 1` (`BCMPK8.statement_zero` in `BCMPK11.K8.Sanity`). At `k = 1` the left side is
winning with a memoryless strategy, and its residuals do not depend on the history
(`BCMPK8.residual_eq_of_subsingleton` in `BCMPK11.K8.Sanity`).
-/

set_option autoImplicit false

namespace BCMPK8

open BCMP

section Defs

variable {D Q Λ : Type}

/-- The end position of a finite list of edges read from the position `x`: `x` for the empty list,
otherwise the target of the last edge. `endPos A h` is `endFrom A A.init h` by definition. -/
def endFrom (A : Arena D Q Λ) (x : Pos D Q) (g : List A.Edge) : Pos D Q :=
  (g.getLast?.map Arena.Edge.target).getD x

/-- A finite path from the position `x`: edge `i` starts where the first `i` edges end. A history
(`Arena.IsHistory`) is a path from the initial position. -/
def IsPathFrom (A : Arena D Q Λ) (x : Pos D Q) (g : List A.Edge) : Prop :=
  ∀ (i : ℕ) (hi : i < g.length), (g[i]'hi).src = endFrom A x (g.take i)

/-- The end position of `h ++ g` is the end position of `g` read from the end of `h`. -/
theorem endPos_append (A : Arena D Q Λ) (h g : List A.Edge) :
    A.endPos (h ++ g) = endFrom A (A.endPos h) g := by
  unfold Arena.endPos endFrom
  rw [List.getLast?_append]
  cases g.getLast? <;> rfl

/-- A σ-history for the player `pl`: a history from the initial position in which every edge that
leaves a position of `pl` is the edge chosen by `σ` on the prefix before it (the finite form of
`Strategy.Consistent`). -/
def IsSigmaHistory (A : Arena D Q Λ) {pl : Player} (σ : Strategy A pl) (h : List A.Edge) : Prop :=
  A.IsHistory h ∧
    ∀ (i : ℕ) (hi : i < h.length) (ho : A.owner (A.endPos (h.take i)) = pl),
      h[i]'hi = σ.move (h.take i) ho

/-- The residual `σ|h` of the strategy `σ` after the finite list `h`: on a continuation `g` (a path
from `endPos h` that ends at a position of `pl`) it is `some (σ.move (h ++ g) _)`; on every other
list it is `none`. -/
noncomputable def residual {A : Arena D Q Λ} {pl : Player} (σ : Strategy A pl)
    (h : List A.Edge) : List A.Edge → Option A.Edge := by
  classical
  exact fun g =>
    if hg : IsPathFrom A (A.endPos h) g ∧ A.owner (endFrom A (A.endPos h) g) = pl then
      some (σ.move (h ++ g) (by rw [endPos_append]; exact hg.2))
    else none

/-- The residuals of `σ` at the position `v`: the residuals `σ|h` over the σ-histories `h` that end
at `v`. -/
def residuals {A : Arena D Q Λ} {pl : Player} (σ : Strategy A pl) (v : Pos D Q) :
    Set (List A.Edge → Option A.Edge) :=
  {r | ∃ h : List A.Edge, IsSigmaHistory A σ h ∧ A.endPos h = v ∧ residual σ h = r}

/-- The residual index `ι_σ(v)`: the number of distinct residuals of `σ` at `v`, in `ℕ∞`. -/
noncomputable def residualIndex {A : Arena D Q Λ} {pl : Player} (σ : Strategy A pl)
    (v : Pos D Q) : ℕ∞ :=
  (residuals σ v).encard

end Defs

/-- **The residual-index theorem.** For every game `G` on a tree-like arena (Definition 1, Item 1
of arXiv:2611.10136v1), with the strategies and memory of Definition 10 and Section 4.1 of
arXiv:2611.10136v1 (directions, states and labels of
any types, any winning condition), every player
`pl` and every `k : ℕ`: `pl` wins `G`
with at most `k` memory states iff `pl` has a winning strategy `σ` whose residual index is at most
`k` at every position. -/
def Statement : Prop :=
  ∀ (D Q Λ : Type) (G : Game D Q Λ) (pl : Player) (k : ℕ),
    WinsWithMemoryBound G pl k ↔
      ∃ σ : Strategy G.arena pl, G.IsWinning σ ∧ ∀ v : Pos D Q, residualIndex σ v ≤ k

end BCMPK8

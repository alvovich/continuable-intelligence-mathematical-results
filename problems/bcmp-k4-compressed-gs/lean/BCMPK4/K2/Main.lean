import BCMPK4.K2.Borel
import BCMPK4.K2.Upper
import BCMPK4.K2.Lower

/-!
# `m(G_s) = s + 1`

The three conjuncts of `Statement`: the sets `W1, W2, W3` of `G_s` are Borel (`isBorel`), Eve wins
with `s + 1` memory states (`upper`, the parenthesis of p. 29), and with no memory set of at most
`s` elements (`lower`, Lemma 42, p. 30).
-/

set_option autoImplicit false

namespace BCMPK2

open BCMP

theorem main : Statement := fun s hs => ⟨isBorel s hs, upper s hs, lower s hs⟩

end BCMPK2

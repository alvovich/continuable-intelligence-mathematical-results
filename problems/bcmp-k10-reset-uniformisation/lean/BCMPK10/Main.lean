import BCMPK10.Reset

/-!
# The theorem

`main : Statement`: the witness is the reset map `muLand S`, and `reset_wins` applies to the winning
condition of a prioritized game, which depends only on the branch and on the maximal label seen
infinitely often (`wonBy_congr`).
-/

set_option autoImplicit false

namespace BCMPK10

open BCMP

/-- **Theorem (reset at top-priority edges).** -/
theorem main : Statement := by
  intro D Q _ _ k G pl M S hS
  exact ⟨muLand S, fun π hπ hc =>
    reset_wins S hπ hc (G.toGame.WonBy pl) (fun _ _ hb hm => wonBy_congr G pl hb hm) hS⟩

end BCMPK10

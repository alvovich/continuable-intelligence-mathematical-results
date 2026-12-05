import BCMPK4.Binary
import BCMPK4.K5.Simulation

/-!
# The statement

`FlatMemory` is `flatMemory` (the theorem `m(G_s) = s + 1` transferred to `G♭_s` through reachable
positions); `BinaryLowerBound` is `binaryLowerBound_of_sim` applied to the binary simulation
`BCMPK5.binarySimulation` (Section 5.3, p. 28).
-/

set_option autoImplicit false

namespace BCMPK4

theorem main : Statement := ⟨flatMemory, binaryLowerBound_of_sim BCMPK5.binarySimulation⟩

end BCMPK4

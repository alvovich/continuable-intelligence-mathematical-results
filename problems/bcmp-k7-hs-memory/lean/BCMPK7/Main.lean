import BCMPK7.Binary

/-!
# The statement

`HsMemory` is `hsMemory`; `BinaryLowerBoundN` is `binaryLowerBoundN_of_sim` applied to the binary
simulation `BCMPK5.binarySimulation` (Section 5.3, p. 28).
-/

set_option autoImplicit false

namespace BCMPK7

theorem main : Statement := ⟨hsMemory, binaryLowerBoundN_of_sim BCMPK5.binarySimulation⟩

end BCMPK7

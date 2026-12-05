import BCMPK7.K5.Memory
import BCMPK7.K5.Statement

/-!
# The binary simulation

`binarySimulation`: every prioritized game on `D^* × Q` with `D` finite is simulated by the
binary game `binGame G K hk` with the same states and priorities (Section 5.3, p. 28), for the
block code of length `b = max 1 ⌈log₂ |D|⌉`.
-/

set_option autoImplicit false

namespace BCMPK5

open BCMP

theorem binarySimulation : BinarySimulation := by
  intro D Q _ k G
  obtain ⟨b, hb, ⟨c⟩⟩ := exists_code D
  obtain ⟨l, d0, -, -⟩ := G.arena.total G.arena.init
  let K : BlockCode D b := ⟨c, c.injective, d0, hb⟩
  have hk : 0 < k := l.pos
  exact ⟨binGame G K hk, decB K.c K.d0, continuous_decB _ _, fun _ => rfl,
    fun pl M => winsWithMemory_bin_iff pl M⟩

end BCMPK5

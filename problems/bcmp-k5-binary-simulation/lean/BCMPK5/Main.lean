import BCMPK5.Memory
import BCMPK5.Sanity
import BCMPK5.K2.Main
import BCMPK5.K2.Sanity

/-!
# The binary simulation and Proposition 41 on the binary tree

* `binarySimulation`: every prioritized game on `D^* × Q` with `D` finite is simulated by the
  binary game `binGame G K hk` with the same states and priorities (Section 5.3, p. 28), for the
  block code of length `b = max 1 ⌈log₂ |D|⌉`.
* `prop41Binary`: for `s ≥ 1`, the binary game of `G_s` (the game of Proposition 41 on the tree
  with branching `2s`, pp. 29–30) has `2s + 1` states and three priorities, `W1 = 2^ω`, `W2 = ∅`,
  and Eve wins it with `s + 1` memory states and with no memory of at most `s` states, by the
  theorem `m(G_s) = s + 1` of the accompanying note on `G_s` (modules `BCMPK5/K2`); for `s = 0`
  the one-state game of the sanity file.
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

theorem prop41Binary : Prop41Binary := by
  intro s
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact prop41Binary_zero
  · obtain ⟨G', dec, hdec, hW, hmem⟩ :=
      binarySimulation (Fin (2 * s)) (BCMPK2.GsState s) 3 (BCMPK2.Gs s hs)
    obtain ⟨hB, hU, hE⟩ := pullback_class _ G' dec hdec hW
    obtain ⟨hbor, hup, hlow⟩ := BCMPK2.main s hs
    exact ⟨BCMPK2.GsState s, inferInstance, G', BCMPK2.card_gsState s, hB hbor, hU 0 rfl,
      hE 1 rfl, (hmem .eve _).mp hup, fun M _ hM hw => hlow M hM ((hmem .eve M).mpr hw)⟩

/-- The binary simulation of p. 28 and Proposition 41 on the binary tree. -/
theorem main : Statement := ⟨binarySimulation, prop41Binary⟩

end BCMPK5

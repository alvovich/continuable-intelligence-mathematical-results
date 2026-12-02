import WignerDilation.OperatorProofs.ContourTreeSize
import Mathlib.GroupTheory.Perm.Fin

namespace WignerDilation.OperatorProofs

open Equiv SimpleGraph

open Classical in
/-- A one-face Wick pairing has at most one more rotation orbit than pair edges. -/
theorem card_wick_rotation_orbits_le {D : Type*} [Fintype D] [Nonempty D]
    {p : ℕ} (hD : Fintype.card D = 2 * p) {a gamma : Perm D} (ha : IsWickPair a)
    (hCycle : ∀ u v, gamma.SameCycle u v) :
    Nat.card (RotationVertex (gamma * a)) ≤ p + 1 := by
  obtain ⟨T, hT, ht⟩ := exists_ribbon_spanningTree ha.1 hCycle
  have hTree := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  have hKeep := card_retainedRibbonDarts ha T hT
  have hRange := Finset.card_le_univ (retainedRibbonDarts ha T hT)
  rw [hKeep, hD] at hRange
  omega

/-- Specialized to the actual cyclic index advance of a nonempty even trace word. -/
theorem card_coloredTrace_wick_rotation_orbits_le {m p : ℕ} (hm : m + 1 = 2 * p)
    {a : Perm (Fin (m + 1))} (ha : IsWickPair a) :
    Nat.card (RotationVertex (finRotate (m + 1) * a)) ≤ p + 1 := by
  have h₂ : 2 ≤ m + 1 := by omega
  have hh := isCycle_finRotate_of_le h₂
  have hn (i : Fin (m + 1)) : finRotate (m + 1) i ≠ i := by
    rw [← Perm.mem_support, support_finRotate_of_le h₂]
    exact Finset.mem_univ _
  apply card_wick_rotation_orbits_le (by simpa only [Fintype.card_fin] using hm) ha
  exact fun u v ↦ hh.sameCycle (hn u) (hn v)

end WignerDilation.OperatorProofs

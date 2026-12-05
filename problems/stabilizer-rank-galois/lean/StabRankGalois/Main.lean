import StabRankGalois.Four
import StabRankGalois.Upper

set_option autoImplicit false

/-!
# The theorem
-/

namespace StabRankGalois

lemma stabRank_eq {m r : ℕ} {ψ : Bits m → ℂ} (hu : IsCombination ψ r)
    (hl : ∀ s, IsCombination ψ s → r ≤ s) : stabRank ψ = r :=
  le_antisymm (Nat.sInf_le hu) (le_csInf ⟨r, hu⟩ hl)

/-- **The stabilizer rank of two, three and four copies of the T state.** -/
theorem main : Statement :=
  ⟨stabRank_eq isCombination_two fun _ => two_le,
    stabRank_eq isCombination_three fun _ => three_le,
    stabRank_eq isCombination_four fun _ => four_le⟩

end StabRankGalois

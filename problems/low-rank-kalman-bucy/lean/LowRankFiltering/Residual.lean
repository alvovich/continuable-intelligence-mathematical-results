import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LowRankFiltering

open Set

/-- A first crossing contradicts a strict radius certificate for a continuous error. -/
theorem residual_barrier {d : ℝ → ℝ} {T h b r : ℝ}
    (hc : ContinuousOn d (Icc 0 T)) (hinit : d 0 ≤ h)
    (hmajor : ∀ t ∈ Icc 0 T, ∀ q : ℝ, (∀ s ∈ Icc 0 t, d s ≤ q) →
      d t ≤ h + b * q ^ 2)
    (hr : h < r) (hstrict : h + b * r ^ 2 < r) :
    ∀ t ∈ Icc 0 T, d t < r := by
  intro t ht
  by_contra! hbad
  have hhit : r ∈ d '' Icc 0 t :=
    intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
      ⟨hinit.trans hr.le, hbad⟩
  obtain ⟨x, hx, hxd⟩ := hhit
  have hclosed : IsCompact (Icc 0 t ∩ d ⁻¹' {r}) :=
    isCompact_Icc.of_isClosed_subset
      ((hc.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨a, ha, hmin⟩ := hclosed.exists_isMinOn ⟨x, hx, hxd⟩ continuous_id.continuousOn
  have haT : a ∈ Icc 0 T := ⟨ha.1.1, ha.1.2.trans ht.2⟩
  have hbelow : ∀ s ∈ Icc 0 a, d s ≤ r := by
    intro s hs
    by_contra! hsbad
    have hhit' : r ∈ d '' Icc 0 s :=
      intermediate_value_Icc hs.1 (hc.mono (Icc_subset_Icc_right (hs.2.trans haT.2)))
        ⟨hinit.trans hr.le, hsbad.le⟩
    obtain ⟨y, hy, hyd⟩ := hhit'
    have hyt : y ∈ Icc 0 t := ⟨hy.1, hy.2.trans (hs.2.trans ha.1.2)⟩
    have hay : a ≤ y := hmin ⟨hyt, hyd⟩
    have hsa : s = a := le_antisymm hs.2 (hay.trans hy.2)
    have had : d a = r := ha.2
    exact hsbad.ne (hsa ▸ had.symm)
  have hbound := hmajor a haT r hbelow
  have had : d a = r := ha.2
  linarith

theorem residual_twice_bound {d : ℝ → ℝ} {T h b : ℝ}
    (hc : ContinuousOn d (Icc 0 T)) (hinit : d 0 ≤ h)
    (hmajor : ∀ t ∈ Icc 0 T, ∀ q : ℝ, (∀ s ∈ Icc 0 t, d s ≤ q) →
      d t ≤ h + b * q ^ 2)
    (hh : 0 < h) (hsmall : 4 * b * h < 1) :
    ∀ t ∈ Icc 0 T, d t < 2 * h := by
  apply residual_barrier hc hinit hmajor (by linarith)
  nlinarith [mul_pos hh (sub_pos.mpr hsmall)]

/-- The smaller root of the quadratic majorant bounds the continuous error. -/
theorem residual_root_bound {d : ℝ → ℝ} {T h b : ℝ}
    (hc : ContinuousOn d (Icc 0 T)) (hinit : d 0 ≤ h)
    (hmajor : ∀ t ∈ Icc 0 T, ∀ q : ℝ, (∀ s ∈ Icc 0 t, d s ≤ q) →
      d t ≤ h + b * q ^ 2)
    (hb : 0 ≤ b) (hsmall : 4 * b * h < 1) :
    ∀ t ∈ Icc 0 T, d t ≤ 2 * h / (1 + Real.sqrt (1 - 4 * b * h)) := by
  let a := Real.sqrt (1 - 4 * b * h)
  let r := 2 * h / (1 + a)
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha₂ : a ^ 2 = 1 - 4 * b * h := Real.sq_sqrt (by linarith)
  have hr : r * (1 + a) = 2 * h := by
    dsimp only [r]
    exact div_mul_cancel₀ _ (by positivity)
  have hlin : 2 * b * r = 1 - a := by
    have hz : (2 * b * r - (1 - a)) * (1 + a) = 0 := by
      calc
        _ = 2 * b * (r * (1 + a)) - (1 - a ^ 2) := by ring
        _ = 0 := by rw [hr, ha₂]; ring
    rcases mul_eq_zero.mp hz with hz | hz
    · linarith
    · linarith
  have hquad : h + b * r ^ 2 = r := by
    nlinarith [congrArg (fun x : ℝ => x * r) hlin]
  have hle : h ≤ r := by
    linarith [mul_nonneg hb (sq_nonneg r)]
  intro t ht
  change d t ≤ r
  by_contra! hbad
  let δ := min ((d t - r) / 2) (a / (2 * (b + 1)))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ₁ : δ ≤ (d t - r) / 2 := min_le_left _ _
  have hδ₂ : δ * (2 * (b + 1)) ≤ a :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hsmallδ : 0 < a - b * δ := by nlinarith
  have hdiff : r + δ - (h + b * (r + δ) ^ 2) = δ * (a - b * δ) := by
    calc
      _ = r - (h + b * r ^ 2) + δ * (1 - 2 * b * r - b * δ) := by ring
      _ = _ := by rw [hquad, hlin]; ring
  have hstrict : h + b * (r + δ) ^ 2 < r + δ := by
    linarith [mul_pos hδ hsmallδ]
  have hlt := residual_barrier hc hinit hmajor (r := r + δ) (by linarith) hstrict t ht
  linarith

end LowRankFiltering

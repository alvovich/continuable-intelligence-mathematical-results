import WitsenhausenRate.Three
import WitsenhausenRate.Asymptotic
import WitsenhausenRate.Thresholds

set_option autoImplicit false

namespace WitsenhausenRate

open MeasureTheory ProbabilityTheory Filter Topology Real

/-- The three-level clause: for `s > 1/2`, the gap is at least `k ^ (θ₃(s) + ε)` near `0`. -/
theorem three_clause (s : ℝ) (hs : 1 / 2 < s) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in 𝓝[>] (0 : ℝ), k ^ (theta3 s + ε) ≤ Gstar s k := by
  have hs0 : 0 < s := by linarith
  have hd : 0 < 4 * s ^ 2 - 1 := by nlinarith
  set A₁ := 16 * s ^ 2 / (4 * s ^ 2 - 1) with hA₁
  have hA₁pos : 0 < A₁ := by positivity
  have hA₁d : A₁ * (4 * s ^ 2 - 1) = 16 * s ^ 2 := by
    rw [hA₁, div_mul_cancel₀ _ hd.ne']
  set η := min 1 (4 * s ^ 2 * ε / (2 * A₁ + 1)) with hη
  have hηpos : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η * (2 * A₁ + 1) ≤ 4 * s ^ 2 * ε := by
    have := min_le_right 1 (4 * s ^ 2 * ε / (2 * A₁ + 1))
    rwa [← hη, le_div_iff₀ (by positivity)] at this
  set A := A₁ + η with hA
  have hApos : 0 < A := by positivity
  have hθ3 : theta3 s = A₁ ^ 2 / (8 * s ^ 2) := theta3_eq s hs
  set c₁ := A ^ 2 / (8 * s ^ 2) with hc₁
  set c₂ := A ^ 2 * (4 * s ^ 2 + 1) ^ 2 / (128 * s ^ 4) - 2 with hc₂
  set β := A * (1 + s) / (2 * s ^ 2) with hβdef
  set γ := (1 + s) ^ 2 / (2 * s ^ 2) with hγdef
  have hβ : 0 ≤ β := by positivity
  have hγ : 0 ≤ γ := by positivity
  have h8 : 0 < 8 * s ^ 2 := by positivity
  have h1 : c₁ < theta3 s + ε := by
    have hsplit : c₁ = A₁ ^ 2 / (8 * s ^ 2) + (A ^ 2 - A₁ ^ 2) / (8 * s ^ 2) := by
      rw [hc₁]; ring
    have hdiff : A ^ 2 - A₁ ^ 2 ≤ 4 * s ^ 2 * ε := by
      have : A ^ 2 - A₁ ^ 2 = η * (2 * A₁ + η) := by rw [hA]; ring
      nlinarith
    have hhalf : (A ^ 2 - A₁ ^ 2) / (8 * s ^ 2) ≤ ε / 2 := by
      rw [div_le_iff₀ h8]; nlinarith
    rw [hsplit, hθ3]
    linarith
  have h2 : c₁ < c₂ := by
    have hX : 16 * s ^ 2 < A * (4 * s ^ 2 - 1) := by
      rw [hA]; nlinarith
    have hgap : c₂ - c₁ = ((A * (4 * s ^ 2 - 1)) ^ 2 - (16 * s ^ 2) ^ 2) / (128 * s ^ 4) := by
      rw [hc₁, hc₂]; field_simp; ring
    have hnum : 0 < (A * (4 * s ^ 2 - 1)) ^ 2 - (16 * s ^ 2) ^ 2 := by
      have h16 : 0 < 16 * s ^ 2 := by positivity
      nlinarith
    have : 0 < c₂ - c₁ := by rw [hgap]; positivity
    linarith
  have hev := asymp_bound (θ := theta3 s + ε) hApos hβ hγ h1 h2
  apply eventually_nhdsGT_of_atTop
  filter_upwards [hev, eventually_ge_atTop 0] with r hr hr0
  set k := rexp (-r ^ 2) with hkdef
  have hk : 0 < k := exp_pos _
  have hkθ : k ^ (theta3 s + ε) = rexp (-((theta3 s + ε) * r ^ 2)) := by
    rw [rpow_def_of_pos hk, hkdef, log_exp]; ring_nf
  set a := A * r with hadef
  set z₀ := a * (4 * s ^ 2 + 1) / (8 * s ^ 2) with hz₀
  have ha : 0 ≤ a := by positivity
  have hz : 0 ≤ z₀ := by positivity
  have hza : z₀ ≤ a := by
    rw [hz₀, div_le_iff₀ h8]; nlinarith
  have hg := gap_three s k a z₀ hs0 hk ha hz hza
  have e1 : -(a / 2 + 1 + s) ^ 2 / (2 * s ^ 2) = -(c₁ * r ^ 2 + β * r + γ) := by
    rw [hc₁, hβdef, hγdef, hadef]; field_simp; ring
  have e2 : rexp (-(a / 2) ^ 2 / (2 * s ^ 2)) * rexp (-(a - z₀) ^ 2 / 2) =
      rexp (-z₀ ^ 2 / 2) := by
    rw [← exp_add]; congr 1; rw [hz₀]; field_simp; ring
  have e3 : rexp (-z₀ ^ 2 / 2) = rexp (-(c₂ * r ^ 2)) * k ^ 2 := by
    rw [hkdef, sq (rexp _), ← exp_add, ← exp_add]; congr 1
    rw [hz₀, hadef, hc₂]; field_simp; ring
  have hX : (a ^ 2 * (2 * rexp (-z₀ ^ 2 / 2)) +
        4 * a ^ 2 * ((2 * rexp (-(a / 2) ^ 2 / (2 * s ^ 2))) * (2 * rexp (-(a - z₀) ^ 2 / 2)))) /
        k ^ 2 = 18 * A ^ 2 * r ^ 2 * rexp (-(c₂ * r ^ 2)) := by
    have h4 : (2 * rexp (-(a / 2) ^ 2 / (2 * s ^ 2))) * (2 * rexp (-(a - z₀) ^ 2 / 2)) =
        4 * rexp (-z₀ ^ 2 / 2) := by rw [← e2]; ring
    rw [h4, e3, hadef]
    field_simp
    ring
  rw [hkθ]
  refine le_trans hr (le_trans (le_of_eq ?_) hg)
  rw [hX, e1, hadef]
  ring

/-- The main theorem: both clauses of `Statement`. -/
theorem main : Statement :=
  ⟨fun s k hs hk ↦ gaussian_clause s k hs hk, fun s hs ε hε ↦ three_clause s hs ε hε⟩

end WitsenhausenRate

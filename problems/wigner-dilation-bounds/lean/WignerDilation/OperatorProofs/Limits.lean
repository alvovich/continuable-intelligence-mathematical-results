import WignerDilation.OperatorProofs.Effects
import WignerDilation.OperatorProofs.Support.BinaryAttainment
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.GroupWithZero

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-!
# Transfer from convergent scalar bounds

The inputs are convergence of the normalized square traces, the sign-sum
norm envelope, and the square-sum upper estimate.
-/

namespace WignerDilation.OperatorProofs

open Filter
open scoped Topology

/-- Strict scalar bounds hold eventually on the two sides of the dilation constants. -/
theorem limitTransfer {d : ℝ} (hd : 0 < d) {a b u c : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 d))
    (hb : Tendsto b atTop (𝓝 (2 * Real.sqrt d)))
    (hu : Tendsto u atTop (𝓝 ((1 + Real.sqrt d) / 2)))
    (hlower : ∀ᶠ k in atTop, a k / (2 * b k) ≤ c k)
    (hupper : ∀ᶠ k in atTop, c k ≤ u k) :
    (∀ q < Real.sqrt d / 4, ∀ᶠ k in atTop, q < c k) ∧
      (∀ q > (1 + Real.sqrt d) / 2, ∀ᶠ k in atTop, c k < q) := by
  have hs := Real.sqrt_pos.2 hd
  have hden : 2 * (2 * Real.sqrt d) ≠ 0 := by positivity
  have hvalue : d / (2 * (2 * Real.sqrt d)) = Real.sqrt d / 4 := by
    apply (div_eq_iff hden).2
    nlinarith [Real.sq_sqrt hd.le]
  have ht := ha.div (tendsto_const_nhds.mul hb) hden
  rw [hvalue] at ht
  constructor
  · intro q hq
    filter_upwards [(tendsto_order.1 ht).1 q hq, hlower] with k hk hck
    exact hk.trans_le hck
  · intro q hq
    filter_upwards [(tendsto_order.1 hu).2 q hq, hupper] with k hk hck
    exact hck.trans_lt hk

/-- The lower endpoint exceeds one from seventeen coordinates onward. -/
theorem lowerEndpoint_gt_one {d : ℕ} (hd : 17 ≤ d) :
    1 < Real.sqrt (d : ℝ) / 4 := by
  have hd' : (17 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : (4 : ℝ) < Real.sqrt (d : ℝ) :=
    (Real.lt_sqrt (by norm_num)).2 (by linarith)
  linarith

/-- Under the two scalar bounds, the dilation constants cannot converge to one. -/
theorem not_tendsto_one {d : ℕ} (hd : 17 ≤ d) {a b u c : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 (d : ℝ)))
    (hb : Tendsto b atTop (𝓝 (2 * Real.sqrt (d : ℝ))))
    (hu : Tendsto u atTop (𝓝 ((1 + Real.sqrt (d : ℝ)) / 2)))
    (hlower : ∀ᶠ k in atTop, a k / (2 * b k) ≤ c k)
    (hupper : ∀ᶠ k in atTop, c k ≤ u k) :
    ¬ Tendsto c atTop (𝓝 1) := by
  intro hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let q := (1 + Real.sqrt (d : ℝ) / 4) / 2
  have hq₁ : 1 < q := by dsimp [q]; linarith [lowerEndpoint_gt_one hd]
  have hq₂ : q < Real.sqrt (d : ℝ) / 4 := by
    dsimp [q]
    linarith [lowerEndpoint_gt_one hd]
  have he := (limitTransfer hd' ha hb hu hlower hupper).1 q hq₂
  obtain ⟨k, hk, hk'⟩ := (he.and ((tendsto_order.1 hc).2 q hq₁)).exists
  exact (lt_asymm hk hk')

open scoped BigOperators ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}

/-- The square-sum parent gives the attained minimum and a common projection dilation. -/
theorem squareSumEffects_attainment_dilation {Y : Fin m → Matrix n n ℂ}
    (hY : ∀ i, (Y i).IsHermitian) (hR : (1 - ∑ i, Y i * Y i).PosSemidef) :
    let P : Fin m → Matrix n n ℂ := fun i => (2 : ℝ)⁻¹ • (1 + Y i)
    IsLeast (BinaryAttainment.energyValues P) (BinaryAttainment.baseline P) ∧
      BinaryAttainment.HasCommutingDilation P := by
  dsimp only
  have hP (i : Fin m) : (((2 : ℝ)⁻¹ • (1 + Y i)) : Matrix n n ℂ).IsHermitian :=
    (Matrix.isHermitian_one.add (hY i)).smul (IsSelfAdjoint.all _)
  have hJ := joint_compatible (squareSumEffects_joint hY hR)
  have hCriterion := BinaryAttainment.joint_attainment_criterion _ hP
  exact ⟨hCriterion.1.mpr hJ, hCriterion.2.mp hJ⟩

end WignerDilation.OperatorProofs

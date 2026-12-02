import Mathlib

open Filter
open scoped Topology InnerProductSpace

namespace IsoholonomicWeakHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weak convergence tested against each fixed Hilbert-space vector. -/
def WeaklyTendsto (u : ℕ → E) (x : E) : Prop :=
  ∀ y : E, Tendsto (fun n => ⟪u n, y⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ)

/-- Bounded sequences in a separable real Hilbert space have weakly convergent subsequences. -/
theorem weakSubsequence [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → E) (R : ℝ) (hR : ∀ n, ‖u n‖ ≤ R) :
    ∃ (x : E) (φ : ℕ → ℕ), StrictMono φ ∧ WeaklyTendsto (u ∘ φ) x ∧ ‖x‖ ≤ R := by
  let u' (n : ℕ) : WeakDual ℝ E := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (u n))
  have hu' (n : ℕ) : u' n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) R := by
    simpa [u', Metric.mem_closedBall, dist_zero_right] using hR n
  obtain ⟨x', hx', φ, hφ, hconv⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ E (0 : StrongDual ℝ E) R) hu'
  let x := (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual x')
  refine ⟨x, φ, hφ, ?_, ?_⟩
  · intro y
    have hy := ((WeakDual.eval_continuous y).tendsto x').comp hconv
    simpa [x, u', Function.comp_def, InnerProductSpace.toDual_symm_apply] using hy
  · simpa [x, Metric.mem_closedBall, dist_zero_right] using hx'

/-- The norm is weakly sequentially lower semicontinuous on a bounded sequence. -/
theorem norm_le_liminf_of_weaklyTendsto
    (u : ℕ → E) (x : E) (R : ℝ) (hR : ∀ n, ‖u n‖ ≤ R)
    (h : WeaklyTendsto u x) : ‖x‖ ≤ liminf (fun n => ‖u n‖) atTop := by
  have hlow : atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ => ‖u n‖) :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n => norm_nonneg (u n))
  have hupp : atTop.IsCoboundedUnder (· ≥ ·) (fun n : ℕ => ‖u n‖) :=
    IsCoboundedUnder.of_frequently_le (Frequently.of_forall hR)
  apply (le_liminf_iff hupp hlow).2
  intro a ha
  by_cases hx : x = 0
  · rw [hx, norm_zero] at ha
    exact Eventually.of_forall fun n => ha.trans_le (norm_nonneg (u n))
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have ha' : a * ‖x‖ < ⟪x, x⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, pow_two]
      exact mul_lt_mul_of_pos_right ha hxpos
    have he := (tendsto_order.mp (h x)).1 _ ha'
    filter_upwards [he] with n hn
    exact lt_of_mul_lt_mul_right (hn.trans_le (real_inner_le_norm (u n) x)) (norm_nonneg x)


/-- A weakly convergent subsequence can be chosen along the liminf of the original norms. -/
theorem weakSubsequence_along_liminf [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → E) (R : ℝ) (hR : ∀ n, ‖u n‖ ≤ R) :
    ∃ (x : E) (φ : ℕ → ℕ), StrictMono φ ∧ WeaklyTendsto (u ∘ φ) x ∧
      Tendsto (fun n => ‖u (φ n)‖) atTop (𝓝 (liminf (fun n => ‖u n‖) atTop)) ∧
      ‖x‖ ≤ liminf (fun n => ‖u n‖) atTop := by
  have hlow : atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ => ‖u n‖) :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n => norm_nonneg (u n))
  have hupp : atTop.IsCoboundedUnder (· ≥ ·) (fun n : ℕ => ‖u n‖) :=
    IsCoboundedUnder.of_frequently_le (Frequently.of_forall hR)
  obtain ⟨α, hnorm, hα⟩ := exists_seq_tendsto_liminf hupp hlow
  obtain ⟨β, hβ, hαβ⟩ := strictMono_subseq_of_tendsto_atTop hα
  obtain ⟨x, γ, hγ, hx, _⟩ :=
    weakSubsequence (u ∘ (α ∘ β)) R (fun n => hR (α (β n)))
  let φ := (α ∘ β) ∘ γ
  have hnorm' : Tendsto (fun n => ‖u (φ n)‖) atTop (𝓝 (liminf (fun n => ‖u n‖) atTop)) :=
    (hnorm.comp hβ.tendsto_atTop).comp hγ.tendsto_atTop
  refine ⟨x, φ, hαβ.comp hγ, hx, hnorm', ?_⟩
  have hle := norm_le_liminf_of_weaklyTendsto (u ∘ φ) x R (fun n => hR (φ n)) hx
  simpa only [Function.comp_apply, hnorm'.liminf_eq] using hle

end IsoholonomicWeakHilbert

#print axioms IsoholonomicWeakHilbert.weakSubsequence
#print axioms IsoholonomicWeakHilbert.norm_le_liminf_of_weaklyTendsto
#print axioms IsoholonomicWeakHilbert.weakSubsequence_along_liminf

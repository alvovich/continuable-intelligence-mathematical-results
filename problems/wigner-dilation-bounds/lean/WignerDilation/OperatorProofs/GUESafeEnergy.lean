import WignerDilation.OperatorProofs.BoundaryEnergyTransfer
import WignerDilation.OperatorProofs.GUEUnnormalized
import WignerDilation.OperatorProofs.GUESweepEvents

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

/-- The exact sweep observations control all quadratic forms of the unnormalized
matrix, preserving one reserved off-diagonal contribution at its first coordinate. -/
theorem boundaryEnergyBound_of_gueSafeSweep (N : ℕ) (a b : ℝ) (hb : 0 ≤ b) :
    ∀ n : ℕ, ∀ g : Fin (n + 1) × Fin (n + 1) → ℝ, g ∈ gueSafeSweep N a b (n + 1) →
      boundaryEnergyBound (unnormalizedGUE g) (a * Real.sqrt N) (b * Real.sqrt N)
  | 0, g, h => by
    apply boundaryEnergyBound_singleton (mul_nonneg hb (Real.sqrt_nonneg _))
    rw [unnormalizedGUE_topDiag, Complex.norm_real, Real.norm_eq_abs]
    exact h
  | n + 1, g, h => by
    let x : GUEBoundary (n + 1) → ℝ := fun p ↦ g p.val
    let Q := gueSweepUnitary x
    let z : ℂ := g (0, 0)
    let w := -(Real.sqrt (n + 2 : ℕ) • complexColumnAnchor 0 (gueBoundaryColumn x))
    let t := gueSweepTail x (gueTailCoordinates g)
    have hx : x ∈ gueSafeBoundary N (n + 1) a b ∧ t ∈ gueSafeSweep N a b (n + 1) := h
    have hD : ‖z‖ ≤ a * Real.sqrt N := by
      change ‖(g (0, 0) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hx.1.1
    have hW : ‖w‖ ≤ b * Real.sqrt N := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      have hB := hx.1.2
      change (∑ p : Fin (n + 1) × Bool, x (gueEdgeIndex p) ^ 2) ≤
        2 * (N : ℝ) * b ^ 2 at hB
      change ‖-(Real.sqrt (n + 2 : ℕ) • complexColumnAnchor 0 (gueBoundaryColumn x))‖ ^ 2 ≤ _
      rw [unnormalizedGUE_link_normSq, mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have hU := complexColumnRotation_unitary 0 (gueBoundaryColumn x)
    exact boundaryEnergyBound_of_block_conjugation hU.1 hU.2
      (by positivity) z w hD hW (boundaryEnergyBound_of_gueSafeSweep N a b hb n t hx.2)
      (unnormalizedGUE_singleSweep g)

/-- This links the actual convergent operator scale to the exact finite Gaussian sweep event. -/
theorem norm_gueMatrix_le_of_gueSafeSweep {n : ℕ} (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (g : Fin (n + 1) × Fin (n + 1) → ℝ)
    (hs : g ∈ gueSafeSweep (n + 1) a b (n + 1)) :
    ‖gueMatrix g‖ ≤ a + 2 * b := by
  have hp : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := by positivity
  have hEnergy := boundaryEnergyBound_of_gueSafeSweep (n + 1) a b hb n g hs
  have h := norm_le_of_boundaryEnergyBound (unnormalizedGUE_isHermitian g)
    (mul_nonneg ha hp.le) (mul_nonneg hb hp.le) hEnergy
  rw [unnormalizedGUE, norm_smul, Real.norm_of_nonneg hp.le] at h
  rw [(by ring : a * Real.sqrt (n + 1 : ℕ) + 2 * (b * Real.sqrt (n + 1 : ℕ)) =
    Real.sqrt (n + 1 : ℕ) * (a + 2 * b))] at h
  exact le_of_mul_le_mul_left h hp

end

end WignerDilation.OperatorProofs

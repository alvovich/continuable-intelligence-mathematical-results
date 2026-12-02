import QuantumOutputControl.CellKernels
import QuantumOutputControl.EndpointContinuity
import QuantumOutputControl.NominalHamiltonian

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral WithLp
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {ι j m n c : Type*} [Fintype ι] [Fintype j]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype c]

/-- The exact quadratic constant in the fixed-cell certificate. -/
def cellRemainderConstant (T : ℝ) (O : m → Matrix n n ℂ) (B : j → Matrix n n ℂ) : ℝ :=
  2 * T * Real.sqrt (∑ l, ‖O l‖ ^ 2) * (∑ k, ‖B k‖ ^ 2)

/-- The exact amplitude row of the Moore–Penrose right inverse. -/
def cellAmplitudeRowNorm {p : Type*} [Fintype p] (K : Matrix m p ℝ) (avg : m → p → ℝ)
    (cell : p) : ℝ :=
  ‖(toLp 2 ((gramian K)⁻¹ *ᵥ fun l ↦ avg l cell) : EuclideanSpace ℝ m)‖

/-- The minimum of the original positive-denominator physical amplitude ratios. -/
def cellRadiusCap {p : Type*} [Fintype p] (K : Matrix m p ℝ) (avg : m → p → ℝ)
    (cap : p → ℝ) : ℝ :=
  sInf {v | ∃ cell, cellAmplitudeRowNorm K avg cell ≠ 0 ∧
    v = cap cell / cellAmplitudeRowNorm K avg cell}

omit [Fintype n] [DecidableEq n] in
theorem row_bound_of_le_cellRadiusCap {p : Type*} [Fintype p] (K : Matrix m p ℝ)
    (avg : m → p → ℝ) (cap : p → ℝ) (hcap : ∀ c, 0 < cap c) {r : ℝ}
    (hr : r ≤ cellRadiusCap K avg cap) (cell : p) :
    r * cellAmplitudeRowNorm K avg cell ≤ cap cell := by
  have hRow : 0 ≤ cellAmplitudeRowNorm K avg cell := norm_nonneg _
  by_cases he : cellAmplitudeRowNorm K avg cell = 0
  · rw [he, mul_zero]
    exact (hcap cell).le
  have hB : BddBelow {v | ∃ i, cellAmplitudeRowNorm K avg i ≠ 0 ∧
      v = cap i / cellAmplitudeRowNorm K avg i} := by
    refine ⟨0, ?_⟩
    rintro v ⟨i, _, rfl⟩
    exact div_nonneg (hcap i).le (norm_nonneg _)
  exact (le_div_iff₀ (lt_of_le_of_ne hRow (Ne.symm he))).mp
    (hr.trans (csInf_le hB ⟨cell, he, rfl⟩))

set_option backward.isDefEq.respectTransparency false in
/-- The finite-cell certificate for the actual controlled Schrödinger trajectories. -/
theorem physical_cell_box_reachable
    {T : ℝ} (hT : 0 ≤ T) (G : ControlGrid ι T)
    (B : j → Matrix n n ℂ) (hB : ∀ k, (B k)ᴴ = B k)
    {A : ℝ → Matrix n n ℂ} (hA : IntervalIntegrable A volume 0 T)
    (hAskew : ∀ᵐ t, t ∈ Icc 0 T → (A t)ᴴ = -A t) (U : FundamentalSolution A 0 T)
    (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) (O : m → Matrix n n ℂ)
    (cap : ι × j → ℝ) (hcap : ∀ p, 0 < cap p) {w r : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
    (hG : ∀ x : m → ℝ, w * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (gramian (cellMatrix (fun p ↦ G.length p.1) (terminalCellAverage U G ψ O B)) *ᵥ x))
    (hrCap : r ≤ cellRadiusCap
      (cellMatrix (fun p ↦ G.length p.1) (terminalCellAverage U G ψ O B))
      (terminalCellAverage U G ψ O B) cap)
    (y : EuclideanSpace ℝ m) (hy : ‖y‖ ≤ r - cellRemainderConstant T O B * r ^ 2 / w) :
    ∃ x : EuclideanSpace ℝ (ι × j),
      actualTerminalOutput ψ O (U.sol T) ((cellEvolution hT G B A hA x).sol T) = y ∧
      ∀ p, |x p / Real.sqrt (G.length p.1)| ≤ cap p := by
  let avg := terminalCellAverage U G ψ O B
  let len (p : ι × j) := G.length p.1
  let F x := actualTerminalOutput ψ O (U.sol T) ((cellEvolution hT G B A hA x).sol T)
  have hf : Continuous F := (continuous_actualTerminalOutput ψ O (U.sol T)).comp
    (cell_evolution_terminal_continuous hT G B hB hA hAskew)
  apply finite_cell_box_reachable len avg F cap (cellRemainderConstant T O B) w r
    (fun p ↦ G.length_pos p.1) (by unfold cellRemainderConstant; positivity) hw hr hG _ hf _ y hy
  · intro x
    rw [← first_order_integrated_eq_cellMatrix hT U G ψ O B x]
    exact physical_endpoint_quadratic hT G B hB hA hAskew U ψ hψ O x
  · exact row_bound_of_le_cellRadiusCap (cellMatrix len avg) avg cap hcap hrCap

/-- The actual nominal Schrödinger propagator from the stated square-integrable real controls. -/
def nominalEvolution {T : ℝ} (hT : 0 ≤ T) (H₀ : Matrix n n ℂ) (H : c → Matrix n n ℂ)
    (u : c → ℝ → ℝ) (hu : ∀ k, MemLp (u k) 2 (volume.restrict (Ioc 0 T))) :
    FundamentalSolution (fun t ↦ Complex.I • nominalHamiltonian H₀ H u t) 0 T :=
  Classical.choice (exists_fundamentalSolution hT
    ((nominalHamiltonian_integrable hT H₀ H u hu).smul Complex.I))

set_option backward.isDefEq.respectTransparency false in
/-- Theorem 1 of the note, evaluated on the actual original nominal and perturbed trajectories. -/
theorem fixed_cell_output_reachability_of_gramian
    {T : ℝ} (hT : 0 < T) (G : ControlGrid ι T)
    (H₀ : Matrix n n ℂ) (hH₀ : H₀ᴴ = H₀) (H : c → Matrix n n ℂ)
    (hH : ∀ k, (H k)ᴴ = H k) (selected : j ↪ c)
    (u : c → ℝ → ℝ) (hu : ∀ k, MemLp (u k) 2 (volume.restrict (Ioc 0 T)))
    (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) (O : m → Matrix n n ℂ)
    (cap : ι × j → ℝ) (hcap : ∀ p, 0 < cap p)
    {w r : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
    (hG : ∀ x : m → ℝ, w * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (gramian (cellMatrix (fun p ↦ G.length p.1)
        (terminalCellAverage (nominalEvolution hT.le H₀ H u hu) G ψ O (H ∘ selected))) *ᵥ x))
    (hrCap : r ≤ cellRadiusCap (cellMatrix (fun p ↦ G.length p.1)
        (terminalCellAverage (nominalEvolution hT.le H₀ H u hu) G ψ O (H ∘ selected)))
      (terminalCellAverage (nominalEvolution hT.le H₀ H u hu) G ψ O (H ∘ selected)) cap)
    (y : EuclideanSpace ℝ m)
    (hy : ‖y‖ ≤ r - cellRemainderConstant T O (H ∘ selected) * r ^ 2 / w) :
    let A (t : ℝ) := Complex.I • nominalHamiltonian H₀ H u t
    let hA : IntervalIntegrable A volume 0 T :=
      (nominalHamiltonian_integrable hT.le H₀ H u hu).smul Complex.I
    let U := nominalEvolution hT.le H₀ H u hu
    ∃ x : EuclideanSpace ℝ (ι × j),
      actualTerminalOutput ψ O (U.sol T) ((cellEvolution hT.le G (H ∘ selected) A hA x).sol T) = y ∧
      ∀ p, |x p / Real.sqrt (G.length p.1)| ≤ cap p := by
  let A (t : ℝ) := Complex.I • nominalHamiltonian H₀ H u t
  have hA : IntervalIntegrable A volume 0 T :=
    (nominalHamiltonian_integrable hT.le H₀ H u hu).smul Complex.I
  have hS : ∀ᵐ t, t ∈ Icc 0 T → (A t)ᴴ = -A t :=
    schrodinger_coefficient_skew
      (Eventually.of_forall fun t _ ↦ nominalHamiltonian_hermitian H₀ hH₀ H hH u t)
  exact physical_cell_box_reachable hT.le G (H ∘ selected) (fun k ↦ hH (selected k))
    hA hS (nominalEvolution hT.le H₀ H u hu) ψ hψ O cap hcap hw hr hG hrCap y hy

/-- The original physical hypotheses specialize the stronger theorem. -/
theorem fixed_cell_output_reachability
    {T : ℝ} (hT : 0 < T) [Nonempty m] (G : ControlGrid ι T)
    (H₀ : Matrix n n ℂ) (hH₀ : H₀ᴴ = H₀) (H : c → Matrix n n ℂ)
    (hH : ∀ k, (H k)ᴴ = H k) (selected : j ↪ c)
    (u : c → ℝ → ℝ) (hu : ∀ k, MemLp (u k) 2 (volume.restrict (Ioc 0 T)))
    (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) (O : m → Matrix n n ℂ)
    (_hO : ∀ l, (O l)ᴴ = O l) (cap : ι × j → ℝ) (hcap : ∀ p, 0 < cap p)
    {w r : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
    (hG : ∀ x : m → ℝ, w * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (gramian (cellMatrix (fun p ↦ G.length p.1)
        (terminalCellAverage (nominalEvolution hT.le H₀ H u hu) G ψ O (H ∘ selected))) *ᵥ x))
    (hrCap : r ≤ cellRadiusCap (cellMatrix (fun p ↦ G.length p.1)
        (terminalCellAverage (nominalEvolution hT.le H₀ H u hu) G ψ O (H ∘ selected)))
      (terminalCellAverage (nominalEvolution hT.le H₀ H u hu) G ψ O (H ∘ selected)) cap)
    (y : EuclideanSpace ℝ m)
    (hy : ‖y‖ ≤ r - cellRemainderConstant T O (H ∘ selected) * r ^ 2 / w) :
    let A (t : ℝ) := Complex.I • nominalHamiltonian H₀ H u t
    let hA : IntervalIntegrable A volume 0 T :=
      (nominalHamiltonian_integrable hT.le H₀ H u hu).smul Complex.I
    let U := nominalEvolution hT.le H₀ H u hu
    ∃ x : EuclideanSpace ℝ (ι × j),
      actualTerminalOutput ψ O (U.sol T) ((cellEvolution hT.le G (H ∘ selected) A hA x).sol T) = y ∧
      ∀ p, |x p / Real.sqrt (G.length p.1)| ≤ cap p :=
  fixed_cell_output_reachability_of_gramian
    hT G H₀ hH₀ H hH selected u hu ψ hψ O cap hcap hw hr hG hrCap y hy

end

end QuantumOutputControl

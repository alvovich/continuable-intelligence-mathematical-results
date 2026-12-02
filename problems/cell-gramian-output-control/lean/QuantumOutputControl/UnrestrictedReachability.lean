import QuantumOutputControl.KernelSynthesis
import Mathlib.MeasureTheory.Function.L2Space

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral WithLp
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {j m n : Type*} [Fintype j] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The prescribed output ball for unrestricted selected-channel square-integrable inputs.
The witnesses are the continuous minimum-energy lifts used in the note. -/
theorem unrestricted_output_reachability {T : ℝ} (hT : 0 < T)
    (B : j → Matrix n n ℂ) (hB : ∀ k, (B k)ᴴ = B k)
    {A : ℝ → Matrix n n ℂ} (hA : IntervalIntegrable A volume 0 T)
    (hAskew : ∀ᵐ t, t ∈ Icc 0 T → (A t)ᴴ = -A t) (U : FundamentalSolution A 0 T)
    (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) (O : m → Matrix n n ℂ)
    {w r : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
    (hG : ∀ x : m → ℝ, w * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (continuousKernelGramian T (terminalReadoutKernel hT.le U ψ O B) *ᵥ x))
    (y : EuclideanSpace ℝ m) (hy : ‖y‖ ≤ r - cellRemainderConstant T O B * r ^ 2 / w) :
    ∃ (v : ℝ → EuclideanSpace ℝ j) (hv : Continuous v),
      MemLp v 2 (volume.restrict (Ioc 0 T)) ∧
      actualTerminalOutput ψ O (U.sol T)
        ((continuousControlEvolution hT.le B A hA v hv).sol T) = y ∧
      (∫ t in 0..T, ‖v t‖ ^ 2) ≤ r ^ 2 / w := by
  let K := terminalReadoutKernel hT.le U ψ O B
  have hK : ∀ k, Continuous (K k) := continuous_terminalReadoutKernel hT.le U ψ O B
  let v := continuousRightLift T K
  have hv (z : EuclideanSpace ℝ m) : Continuous (v z) :=
    continuous_continuousRightLift T K hK z
  let E (z : EuclideanSpace ℝ m) := (continuousControlEvolution hT.le B A hA (v z) (hv z)).sol T
  let F (z : EuclideanSpace ℝ m) := actualTerminalOutput ψ O (U.sol T) (E z)
  let C := cellRemainderConstant T O B
  have hC : 0 ≤ C := by dsimp [C, cellRemainderConstant]; positivity
  have hDet := continuous_gramian_det_unit hw K hK hG
  have hread (z : EuclideanSpace ℝ m) : unrestrictedFirstOrder U ψ O B (v z) = z := by
    rw [unrestrictedFirstOrder_eq_synthesis hT.le U ψ O B _ (hv z)]
    exact continuousRightLift_synthesis T K hK hDet z
  have hErr (z : EuclideanSpace ℝ m) : ‖F z - z‖ ≤ C * (‖z‖ ^ 2 / w) := by
    have hb := unrestricted_endpoint_quadratic hT B hB hA hAskew U ψ hψ O (v z) (hv z)
    rw [hread z] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (continuousRightLift_energy_le hw K hK hG z) hC)
  have hE : Continuous E := by
    let M : ℝ := T * (∑ k, ‖B k‖ ^ 2) / w
    have hM : 0 ≤ M := by dsimp [M]; positivity
    let L : NNReal := ⟨Real.sqrt M, Real.sqrt_nonneg _⟩
    apply LipschitzWith.continuous (K := L)
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [dist_eq_norm, dist_eq_norm]
    have hD := unrestricted_terminal_stability hT.le B hB hA hAskew (v x) (v z) (hv x) (hv z)
    have hDiff : (fun t ↦ v x t - v z t) = v (x - z) := funext fun t ↦
      (continuousRightLift_sub T K x z t).symm
    rw [hDiff] at hD
    refine hD.trans ?_
    change (∫ t in 0..T, ‖continuousControlHamiltonian B (v (x - z)) t‖) ≤
      Real.sqrt M * ‖x - z‖
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow, Real.sq_sqrt hM]
    refine (continuousControl_mass_sq_bound hT B (v (x - z)) (hv (x - z))).trans ?_
    have hN := mul_le_mul_of_nonneg_left (continuousRightLift_energy_le hw K hK hG (x - z))
      (show 0 ≤ T * ∑ k, ‖B k‖ ^ 2 by positivity)
    exact hN.trans_eq (by dsimp [M]; ring)
  have hF : Continuous F := (continuous_actualTerminalOutput ψ O (U.sol T)).comp hE
  let g (z : EuclideanSpace ℝ m) := y - (F z - z)
  have hg : Continuous g := continuous_const.sub (hF.sub continuous_id)
  have hgR (z : EuclideanSpace ℝ m) (hz : ‖z‖ ≤ r) : ‖g z‖ ≤ r := by
    have hPower := pow_le_pow_left₀ (norm_nonneg z) hz 2
    have hs : C * (‖z‖ ^ 2 / w) ≤ C * (r ^ 2 / w) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hPower hw.le) hC
    exact ((norm_sub_le _ _).trans (add_le_add hy ((hErr z).trans hs))).trans_eq (by ring)
  obtain ⟨z, hz, hFixed⟩ := finite_euclidean_ball_fixed_point r hr g hg hgR
  refine ⟨v z, hv z, ?_, ?_,
    (continuousRightLift_energy_le hw K hK hG z).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz 2) hw.le)⟩
  · apply (memLp_two_iff_integrable_sq_norm (hv z).aestronglyMeasurable).mpr
    exact (((hv z).norm.pow 2).intervalIntegrable 0 T).1
  · change F z = y
    change y - (F z - z) = z at hFixed
    calc
      F z = z + (F z - z) := by abel
      _ = y := (sub_eq_iff_eq_add.mp hFixed).symm

variable {c : Type*} [Fintype c]

/-- Unrestricted selected-channel reachability for the original real L² nominal input. -/
theorem unrestricted_schrodinger_output_reachability {T : ℝ} (hT : 0 < T)
    (H₀ : Matrix n n ℂ) (hH₀ : H₀ᴴ = H₀) (H : c → Matrix n n ℂ)
    (hH : ∀ k, (H k)ᴴ = H k) (selected : j ↪ c)
    (u : c → ℝ → ℝ) (hu : ∀ k, MemLp (u k) 2 (volume.restrict (Ioc 0 T)))
    (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) (O : m → Matrix n n ℂ)
    {w r : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
    (hG : ∀ x : m → ℝ, w * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (continuousKernelGramian T
        (terminalReadoutKernel hT.le (nominalEvolution hT.le H₀ H u hu) ψ O (H ∘ selected)) *ᵥ x))
    (y : EuclideanSpace ℝ m)
    (hy : ‖y‖ ≤ r - cellRemainderConstant T O (H ∘ selected) * r ^ 2 / w) :
    let A (t : ℝ) := Complex.I • nominalHamiltonian H₀ H u t
    let hA : IntervalIntegrable A volume 0 T :=
      (nominalHamiltonian_integrable hT.le H₀ H u hu).smul Complex.I
    ∃ (v : ℝ → EuclideanSpace ℝ j) (hv : Continuous v),
      MemLp v 2 (volume.restrict (Ioc 0 T)) ∧
      actualTerminalOutput ψ O ((nominalEvolution hT.le H₀ H u hu).sol T)
        ((continuousControlEvolution hT.le (H ∘ selected) A hA v hv).sol T) = y ∧
      (∫ t in 0..T, ‖v t‖ ^ 2) ≤ r ^ 2 / w := by
  have hA := (nominalHamiltonian_integrable hT.le H₀ H u hu).smul Complex.I
  have hSkew := schrodinger_coefficient_skew
    (a := 0) (b := T) (H := nominalHamiltonian H₀ H u)
    (Eventually.of_forall fun t _ ↦ nominalHamiltonian_hermitian H₀ hH₀ H hH u t)
  exact unrestricted_output_reachability hT (H ∘ selected) (fun k ↦ hH (selected k))
    hA hSkew (nominalEvolution hT.le H₀ H u hu) ψ hψ O hw hr hG y hy

end

end QuantumOutputControl

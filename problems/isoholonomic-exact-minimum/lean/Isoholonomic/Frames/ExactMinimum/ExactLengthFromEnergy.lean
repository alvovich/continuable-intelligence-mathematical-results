import Isoholonomic.Frames.ExactMinimum.AmbientCompletionL2
import Isoholonomic.Frames.ExactMinimum.ExactLengthUpper
import Isoholonomic.Frames.ExactMinimum.MatrixControlMinimizer
import Isoholonomic.Frames.ExactMinimum.NearConstantSpeed

/-! The exact length theorem follows from the canonical lower bound on body-control energy. -/

namespace Isoholonomic.ExactLength

open Matrix Set Filter
open Isoholonomic.Frames
open IsoholonomicBridge IsoholonomicSourceClass
open Isoholonomic.AmbientCompletionL2 Isoholonomic.MatrixControlFlow
open Isoholonomic.MatrixControlMinimizer Isoholonomic.NearConstantSpeed
open scoped Interval Topology

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- The canonical body-control energy inequality in a given complementary dimension. -/
def CanonicalEnergyLower (κ ν : Type*) [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] : Prop :=
  ∀ Γ : Matrix κ κ ℂ, Γ ∈ unitary (Matrix κ κ ℂ) →
    Nonempty ν → ∀ u : Control κ ν, matrixEndpoint 1 u ∈ gateEndpoint Γ →
      candidateSq (Fintype.card ν) (nonunitPhases Γ) ≤ ‖u‖ ^ 2

omit [DecidableEq ι] in
/-- Every supplied horizontal loop has squared length at least the canonical
candidate as soon as all controls in the corresponding endpoint class obey the
energy inequality. -/
theorem candidateSq_le_length_sq_of_energy
    (henergy : CanonicalEnergyLower κ (Fin (Fintype.card ι - Fintype.card κ)))
    (Γ : Matrix κ κ ℂ) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ))
    (hN : Fintype.card κ < Fintype.card ι)
    {P P' : ℝ → Matrix ι ι ℂ} {F F' : ℝ → Matrix ι κ ℂ}
    (hL : HorizontalLoop P P' F F') (hgate : holonomy F = Γ) :
    candidateSq (Fintype.card ι - Fintype.card κ) (nonunitPhases Γ) ≤ length P' ^ 2 := by
  let d := Fintype.card ι - Fintype.card κ
  have hd : 0 < d := Nat.sub_pos_of_lt hN
  have hpositive (δ : ℝ) (hδ : 0 < δ) :
      candidateSq d (nonunitPhases Γ) ≤ (length P' + δ) ^ 2 := by
    obtain ⟨R, R', G, G', hR, hG₀, hG₁, hbound⟩ :=
      exists_reparametrized_loop_with_speed_bound hL hδ
    obtain ⟨u, hu, htop, _, hbottom⟩ := exists_control_of_horizontal_loop hR hN.le
    have hgate' : holonomy G = Γ := by
      unfold holonomy at hgate ⊢
      rw [hG₀, hG₁, hgate]
    have hlow := henergy Γ hΓ ⟨(⟨0, hd⟩ : Fin d)⟩ u ⟨htop.trans hgate', hbottom⟩
    rw [Fintype.card_fin, hu] at hlow
    let ρ (t : ℝ) := (1 / 2 : ℝ) * (R' t * R' t).trace.re
    have hR' : ContinuousOn R' (Icc (0 : ℝ) 1) :=
      continuousOn_pi.mpr fun i => continuousOn_pi.mpr (hR.continuous_Q' i)
    have hρ : ContinuousOn ρ (Icc (0 : ℝ) 1) := by
      dsimp [ρ]
      fun_prop
    have hρint : IntervalIntegrable ρ MeasureTheory.volume 0 1 :=
      hρ.intervalIntegrable_of_Icc zero_le_one
    have hρbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ρ t ≤ (length P' + δ) ^ 2 := by
      simpa only [ρ, hR.speed_eq ht] using hbound t ht
    have hint := intervalIntegral.integral_mono_on zero_le_one hρint
      (intervalIntegrable_const (c := (length P' + δ) ^ 2)) hρbound
    have hint' : (∫ t in (0 : ℝ)..1, ρ t) ≤ (length P' + δ) ^ 2 := by
      simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hint
    exact hlow.trans hint'
  have hcontinuous : Continuous (fun δ : ℝ => (length P' + δ) ^ 2) :=
    (continuous_const.add continuous_id).pow 2
  have hlimit : Tendsto (fun δ : ℝ => (length P' + δ) ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 ((length P' + 0) ^ 2)) :=
    (hcontinuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      candidateSq d (nonunitPhases Γ) ≤ (length P' + δ) ^ 2 :=
    (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi 0 from self_mem_nhdsWithin).mono hpositive
  have hle := ge_of_tendsto hlimit hbound
  simpa only [add_zero] using hle

omit [DecidableEq ι] in
/-- The exact minimum in the horizontal-loop class follows from the control lower bound
and the verified loop attaining the explicit formula. -/
theorem exactMinimumStatement_of_energy
    (henergy : CanonicalEnergyLower κ (Fin (Fintype.card ι - Fintype.card κ))) :
    ExactMinimumStatement (κ := κ) (ι := ι) := by
  intro E Γ hE hΓ hN
  refine ⟨candidateSq_mem_lengthSqSet E Γ hE hΓ hN, ?_⟩
  rintro l ⟨P, P', F, F', hLoop, -, hgate, rfl⟩
  exact candidateSq_le_length_sq_of_energy henergy Γ hΓ hN
    ((horizontalLoop_iff_horizontalLoopOn_one P P' F F').mpr hLoop) hgate

#print axioms candidateSq_le_length_sq_of_energy
#print axioms exactMinimumStatement_of_energy

end Isoholonomic.ExactLength

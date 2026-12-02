import OrderConvexMasses.DensityTransport
import MatrixMeasureSupport.AtomicPositiveMeasure

/-! # Exact masses on arbitrary measurable spaces with measurable singletons -/

namespace OrderConvexMasses

open Matrix MeasureTheory Set Filter
open MatrixMeasureSupport
open ExactAtomicMasses
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] ResolventParameters.matrixRealNormedSpace

variable {X n ι : Type*} [MeasurableSpace X] [Fintype n] [DecidableEq n]

private abbrev Mat (n : Type*) := Matrix n n ℂ

def MeasuredMass (H : ι → X → Mat n) (y : ι → ℝ) (x₀ : X) : Set (Mat n) :=
  {A | ∃ W : VectorMeasure X (Mat n), RepresentsMeasured H y W ∧ W {x₀} = A}

omit [DecidableEq n] [MeasurableSpace X] in
private theorem traceTest_add (H f g : X → Mat n) :
    traceTest H (f + g) = traceTest H f + traceTest H g := by
  funext x
  exact pair_add (H x) (f x) (g x)

omit [DecidableEq n] [MeasurableSpace X] in
private theorem traceTest_smul (H f : X → Mat n) (c : ℝ) :
    traceTest H (c • f) = c • traceTest H f := by
  funext x
  exact pair_smul (H x) (f x) c

theorem representsMeasured_add {H : ι → X → Mat n} {y z : ι → ℝ}
    {U V : VectorMeasure X (Mat n)} (hU : RepresentsMeasured H y U)
    (hV : RepresentsMeasured H z V) : RepresentsMeasured H (y + z) (U + V) := by
  obtain ⟨hUp,f,hf,hUf,hy⟩ := hU
  obtain ⟨hVp,g,hg,hVg,hz⟩ := hV
  let σ := matrixTraceMeasure U hUp
  let τ := matrixTraceMeasure V hVp
  let ρ := σ + τ
  let : IsFiniteMeasure ρ := by dsimp [ρ]; infer_instance
  have hσ : σ ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hτ : τ ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let M := liftedDensity σ ρ f
  let N := liftedDensity τ ρ g
  have hf' : Integrable M ρ := liftedDensity_integrable hσ hf
  have hg' : Integrable N ρ := liftedDensity_integrable hτ hg
  apply representsMeasured_of_density H (y + z) (U + V)
    (fun s hs => (hUp s hs).add (hVp s hs)) (hf'.add hg')
  · rw [withDensityᵥ_add hf' hg', liftedDensity_vectorMeasure hσ hf,
      liftedDensity_vectorMeasure hτ hg, hUf,hVg]
  · intro i
    have hf'' : Integrable (traceTest (H i) M) ρ :=
      (liftedTraceTest_integrable hσ (H i) f).mpr (hy i).1
    have hg'' : Integrable (traceTest (H i) N) ρ :=
      (liftedTraceTest_integrable hτ (H i) g).mpr (hz i).1
    rw [traceTest_add, integral_add' hf'' hg'', liftedTraceTest_integral hσ (H i) f,
      liftedTraceTest_integral hτ (H i) g, (hy i).2,(hz i).2]
    exact ⟨hf''.add hg'',rfl⟩

theorem representsMeasured_smul {H : ι → X → Mat n} {y : ι → ℝ}
    {U : VectorMeasure X (Mat n)} (hU : RepresentsMeasured H y U)
    {r : ℝ} (hr : 0 ≤ r) : RepresentsMeasured H (r • y) (r • U) := by
  obtain ⟨hUp,f,hf,hUf,hy⟩ := hU
  apply representsMeasured_of_density H (r • y) (r • U)
    (fun s hs => (hUp s hs).smul hr) (hf.smul r)
  · rw [withDensityᵥ_smul f r, hUf]
  · intro i
    rw [traceTest_smul]
    refine ⟨(hy i).1.smul r, ?_⟩
    change (∫ x, r • traceTest (H i) f x ∂matrixTraceMeasure U hUp) = r • y i
    rw [integral_smul, (hy i).2]

section Singletons

variable [MeasurableSingletonClass X]

omit [MeasurableSingletonClass X] in
private theorem withDensity_dirac (x : X) (A : Mat n) :
    (Measure.dirac x).withDensityᵥ (fun _ => A) = VectorMeasure.dirac x A := by
  ext s hs
  rw [withDensityᵥ_apply (integrable_const A) hs, setIntegral_const]
  by_cases h : x ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem hs h]
    simp [measureReal_def, Measure.dirac_apply' _ hs, h]
  · rw [VectorMeasure.dirac_apply_of_notMem h]
    simp [measureReal_def, Measure.dirac_apply' _ hs, h]

theorem representsMeasured_atom (H : ι → X → Mat n) (x : X) {A : Mat n} (hA : 0 ≤ A) :
    RepresentsMeasured H (fun i => pair (H i x) A) (VectorMeasure.dirac x A) := by
  apply representsMeasured_of_density H _ (VectorMeasure.dirac x A)
    (AtomicPositiveMeasure.dirac_positive x hA.posSemidef)
    (integrable_const A : Integrable (fun _ : X => A) (Measure.dirac x))
  · exact withDensity_dirac x A
  · intro i
    exact ⟨integrable_dirac (by simp), integral_dirac _ x⟩

private theorem setIntegral_singleton_at {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ν : Measure X) (f : X → E) (x : X) :
    ∫ a in {x}, f a ∂ν = ν.real {x} • f x := by
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, measureReal_def]

theorem oneMeasuredTest_mass_iff {H : X → Mat n} (hH : ∀ x, (H x).PosSemidef)
    {x₀ x₁ : X} (hx : x₁ ≠ x₀) {C : Mat n} (hC : 0 ≤ C)
    (hc : 0 < pair (H x₁) C) (t : ℝ) (A : Mat n) :
    A ∈ MeasuredMass (fun _ : Unit => H) (fun _ => t) x₀ ↔
      0 ≤ A ∧ pair (H x₀) A ≤ t := by
  constructor
  · rintro ⟨W,hW,rfl⟩
    obtain ⟨hWp,f,hf,hD,hpos,hI⟩ := representsMeasured_posDensity _ _ hW
    let ν := matrixTraceMeasure W hWp
    have hW0 : W {x₀} = ν.real {x₀} • f x₀ := by
      rw [← hD, withDensityᵥ_apply hf (measurableSet_singleton _), setIntegral_singleton_at]
    have hN : 0 ≤ᵐ[ν] traceTest H f :=
      hpos.mono (fun x hp => pair_nonneg_of_nonneg (hH x) hp.posSemidef)
    have hr : 0 ≤ ∫ x in {x₀}ᶜ, traceTest H f x ∂ν :=
      integral_nonneg_of_ae (ae_restrict_of_ae hN)
    have hIeq : (∫ x in {x₀}, traceTest H f x ∂ν) +
        (∫ x in {x₀}ᶜ, traceTest H f x ∂ν) = t := by
      rw [integral_add_compl (measurableSet_singleton _) (hI ()).1]
      exact (hI ()).2
    refine ⟨(hWp _ (measurableSet_singleton _)).nonneg, ?_⟩
    rw [hW0, pair_smul]
    rw [setIntegral_singleton_at] at hIeq
    change ν.real {x₀} * pair (H x₀) (f x₀) + _ = t at hIeq
    linarith
  · rintro ⟨hA,ht⟩
    let r := (t - pair (H x₀) A) / pair (H x₁) C
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr ht) hc.le
    let U := VectorMeasure.dirac x₀ A
    let V := VectorMeasure.dirac x₁ (r • C)
    refine ⟨U + V, ?_, ?_⟩
    · have h := representsMeasured_add
        (representsMeasured_atom (fun _ : Unit => H) x₀ hA)
        (representsMeasured_atom (fun _ : Unit => H) x₁ (smul_nonneg hr hC))
      have he : (fun _ : Unit => pair (H x₀) A) +
          (fun _ : Unit => pair (H x₁) (r • C)) = fun _ => t := by
        funext i
        change pair (H x₀) A + pair (H x₁) (r • C) = t
        rw [pair_smul, div_mul_cancel₀ _ hc.ne']
        ring
      exact he ▸ h
    · change U {x₀} + V {x₀} = A
      simp [U, V, hx]

theorem oneMeasuredTest_orderConvex {H : X → Mat n} (hH : ∀ x, (H x).PosSemidef)
    {x₀ x₁ : X} (hx : x₁ ≠ x₀) {C : Mat n} (hC : 0 ≤ C)
    (hc : 0 < pair (H x₁) C) (t : ℝ) :
    OrderConvex (MeasuredMass (fun _ : Unit => H) (fun _ => t) x₀) := by
  intro A B Q hA hB hAQ hQB
  have ha := (oneMeasuredTest_mass_iff hH hx hC hc t A).mp hA
  have hb := (oneMeasuredTest_mass_iff hH hx hC hc t B).mp hB
  exact (oneMeasuredTest_mass_iff hH hx hC hc t Q).mpr
    ⟨ha.1.trans hAQ, (pair_mono (hH x₀) hQB).trans hb.2⟩

end Singletons

end OrderConvexMasses

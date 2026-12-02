import UnitaryDilation.ChronologicalGram
import UnitaryDilation.Completion
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The exact continuity criterion for a unitary dilation of a contractive evolution family. -/

open ContinuousLinearMap Filter Topology

namespace UnitaryDilation

universe u v v'
variable {𝕜 : Type v} [RCLike 𝕜]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private abbrev Times (b : ℝ) := Set.Icc (0 : ℝ) b

/-- Strong continuity of the adjoints in the initial time, at each fixed final time. -/
def HasContinuousAdjointSlices (b : ℝ) (T : ℝ → ℝ → H →L[𝕜] H) : Prop :=
  ∀ c, 0 < c → c ≤ b → ∀ v, ContinuousOn (fun s => (T c s).adjoint v) (Set.Icc 0 c)

private theorem gram_diag {b : ℝ} {T : ℝ → ℝ → H →L[𝕜] H}
    (hT : IsEvolutionFamily b T) (t : Times b) : chronologicalGram b T t t = 1 := by
  rw [chronologicalGram_apply_of_le le_rfl, hT.diag t t.2]

private theorem continuous_gram_column {b : ℝ} {T : ℝ → ℝ → H →L[𝕜] H}
    (hT : IsEvolutionFamily b T) (ha : HasContinuousAdjointSlices b T) (s : Times b) (v : H) :
    Continuous (fun t : Times b => chronologicalGram b T t s v) := by
  have hforward : ContinuousOn (fun t : Times b => T t s v) {t | (s : ℝ) ≤ t} :=
    (hT.sot v).comp (continuous_subtype_val.prodMk continuous_const).continuousOn
      fun t ht => ⟨s.2.1, ht, t.2.2⟩
  have hbackward : ContinuousOn (fun t : Times b => (T s t).adjoint v) {t | (t : ℝ) ≤ s} := by
    by_cases hs : 0 < (s : ℝ)
    · exact (ha s hs s.2.2 v).comp continuous_subtype_val.continuousOn fun t ht => ⟨t.2.1, ht⟩
    · have hs0 : (s : ℝ) = 0 := le_antisymm (le_of_not_gt hs) s.2.1
      refine (continuousOn_const (c := v)).congr fun t ht => ?_
      have ht0 : (t : ℝ) = s := le_antisymm ht (hs0 ▸ t.2.1)
      rw [ht0, hT.diag s s.2, adjoint_one, one_apply_eq_self]
  have hjoin := continuous_if_le (f := fun _ : Times b => (s : ℝ)) (g := Subtype.val)
    continuous_const continuous_subtype_val hforward hbackward (fun t ht => by
      rw [← ht, hT.diag s s.2, adjoint_one])
  exact hjoin.congr fun t => by
    change (if (s : ℝ) ≤ t then T t s v else (T s t).adjoint v) =
      chronologicalGram b T t s v
    by_cases h : (s : ℝ) ≤ (t : ℝ)
    · rw [if_pos h, chronologicalGram_apply_of_le (show s ≤ t from h)]
    · rw [if_neg h, chronologicalGram_apply_of_lt (show t < s from lt_of_not_ge h)]

private theorem continuous_feature_adjoint {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (f : X → H →L[𝕜] F)
    (hcolumn : ∀ s x, Continuous (fun t => (f t).adjoint (f s x)))
    (hd : Dense (Submodule.span 𝕜 (Set.range fun p : X × H => f p.1 p.2) : Set F))
    (hnorm : ∀ t x, ‖f t x‖ = ‖x‖) (y : F) :
    Continuous (fun t => (f t).adjoint y) := by
  have hL (t : X) : LipschitzWith 1 ((f t).adjoint : F → H) := by
    apply ContinuousLinearMap.lipschitzWith_of_opNorm_le
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (f t).opNorm_le_bound zero_le_one fun x => by simp [hnorm]
  have hspan (z : F) (hz : z ∈ Submodule.span 𝕜 (Set.range fun p : X × H => f p.1 p.2)) :
      Continuous (fun t => (f t).adjoint z) := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨s, x⟩, rfl⟩ := hz
      exact hcolumn s x
    | zero =>
      simpa only [map_zero] using (continuous_const : Continuous (fun _ : X => (0 : H)))
    | add x z _ _ hx hz =>
      simp only [map_add]
      exact hx.add hz
    | smul a x _ hx =>
      simp only [map_smul]
      exact hx.const_smul a
  rw [continuous_iff_continuousAt]
  intro t₀
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp (hd y) (ε / 3) (by positivity)
  have hcont := ((hspan z hz).continuousAt (x := t₀)).tendsto
  have ht := Metric.tendsto_nhds.mp hcont (ε / 3) (by positivity)
  filter_upwards [ht] with t ht
  have h₁ : dist ((f t).adjoint y) ((f t).adjoint z) ≤ dist y z := by
    simpa using (hL t).dist_le_mul y z
  have h₂ : dist ((f t₀).adjoint z) ((f t₀).adjoint y) ≤ dist y z := by
    simpa [dist_comm] using (hL t₀).dist_le_mul y z
  exact (dist_triangle4 _ ((f t).adjoint z) ((f t₀).adjoint z) _).trans_lt (by linarith)

private theorem dilation_of_features {F : Type v'} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [CompleteSpace F] {b : ℝ} {T : ℝ → ℝ → H →L[𝕜] H}
    (f : Times b → H →L[𝕜] F) (hf : ∀ t, (f t).adjoint ∘L f t = 1)
    (hcompression : ∀ t s, s ≤ t → (f t).adjoint ∘L f s = T t s)
    (hfa : ∀ y : F, Continuous (fun t => (f t).adjoint y)) :
    HasUnitaryDilation.{max u v'} b T := by
  have hnorm (t : Times b) (x : H) : ‖f t x‖ = ‖x‖ :=
    (f t).norm_map_iff_adjoint_comp_self.mpr (hf t) x
  have hfc (x : H) : Continuous (fun t => f t x) := by
    rw [continuous_iff_continuousAt]
    intro s
    have hinner : Continuous (fun t => inner 𝕜 x ((f t).adjoint (f s x))) :=
      (continuous_const (y := x)).inner (hfa (f s x))
    have hc : Continuous (fun t => ‖x‖ ^ 2 -
        2 * RCLike.re (inner 𝕜 x ((f t).adjoint (f s x))) + ‖x‖ ^ 2) :=
      (continuous_const.sub ((RCLike.continuous_re.comp hinner).const_mul 2)).add continuous_const
    have heq (t : Times b) : ‖f t x - f s x‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * RCLike.re (inner 𝕜 x ((f t).adjoint (f s x))) + ‖x‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := 𝕜), hnorm, hnorm, adjoint_inner_right]
    have hs := (Real.continuous_sqrt.comp hc).continuousAt (x := s)
    simp only [Function.comp_def, ← heq, Real.sqrt_sq (norm_nonneg _)] at hs
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using hs.tendsto)
  let E := WithLp 2 (H × F)
  let W (t : Times b) : E →L[𝕜] E := featureFlip (f t)
  have hW (t : Times b) : W t ∈ unitary (E →L[𝕜] E) := featureFlip_mem_unitary _ (hf t)
  have hWc (z : E) : Continuous (fun t => W t z) := continuous_featureFlip f hf hfc hfa z
  let W₀ (t : ℝ) : E →L[𝕜] E := if h : t ∈ Set.Icc 0 b then W ⟨t, h⟩ else 1
  have hW₀ (t : Times b) : W₀ t = W t := dif_pos t.2
  let U (t s : ℝ) := W₀ t * star (W₀ s)
  let r : H →ₗᵢ[𝕜] E := firstSummand
  refine ⟨E, inferInstance, inferInstance, inferInstance, r, U, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    change W₀ t * star (W₀ t) = 1
    rw [hW₀ ⟨t, ht⟩]
    exact Unitary.mul_star_self_of_mem (hW ⟨t, ht⟩)
  · intro t s q hq hqs hst htb
    have hs : s ∈ Set.Icc 0 b := ⟨hq.trans hqs, hst.trans htb⟩
    have hw := Unitary.star_mul_self_of_mem (hW ⟨s, hs⟩)
    change (W₀ t * star (W₀ s)) * (W₀ s * star (W₀ q)) = _
    rw [hW₀ ⟨s, hs⟩]
    simp only [U, mul_assoc]
    rw [← mul_assoc (star (W ⟨s, hs⟩)) (W ⟨s, hs⟩), hw, one_mul]
  · intro z
    rw [continuousOn_iff_continuous_domRestrict]
    let t (p : Delta b) : Times b := ⟨p.1.1, p.2.1.trans p.2.2.1, p.2.2.2⟩
    let s (p : Delta b) : Times b := ⟨p.1.2, p.2.1, p.2.2.1.trans p.2.2.2⟩
    have ht : Continuous t := continuous_subtype_val.fst.subtype_mk _
    have hs : Continuous s := continuous_subtype_val.snd.subtype_mk _
    have hWL (i : Times b) : LipschitzWith 1 (W i : E → E) :=
      (W i).lipschitzWith_of_opNorm_le ((W i).opNorm_le_bound zero_le_one fun x => by
        simp [norm_map_of_mem_unitary (hW i)])
    have happ := continuous_prod_of_continuous_lipschitzWith'
      (fun p : Times b × E => W p.1 p.2) 1 hWL hWc
    refine (happ.comp (ht.prodMk ((hWc z).comp hs))).congr fun p => ?_
    change W (t p) (W (s p) z) = U p.1.1 p.1.2 z
    change _ = (W₀ (t p) * star (W₀ (s p))) z
    rw [hW₀ (t p), hW₀ (s p), mul_apply_eq_comp]
    change _ = W (t p) ((star (featureFlip (f (s p)))) z)
    rw [featureFlip_star]
  · intro p hp
    let t : Times b := ⟨p.1, hp.1.trans hp.2.1, hp.2.2⟩
    let s : Times b := ⟨p.2, hp.1, hp.2.1.trans hp.2.2⟩
    change W₀ t * star (W₀ s) ∈ _
    rw [hW₀ t, hW₀ s]
    exact (unitary _).mul_mem (hW t) (Unitary.star_mem_iff.mpr (hW s))
  · intro p hp
    let t : Times b := ⟨p.1, hp.1.trans hp.2.1, hp.2.2⟩
    let s : Times b := ⟨p.2, hp.1, hp.2.1.trans hp.2.2⟩
    rw [← hcompression t s hp.2.1]
    ext x
    change (f t).adjoint (f s x) =
      r.toContinuousLinearMap.adjoint ((W₀ t * star (W₀ s)) (r x))
    rw [hW₀ t, hW₀ s, mul_apply_eq_comp, featureFlip_star (f s)]
    change (f t).adjoint (f s x) =
      (firstSummand (𝕜 := 𝕜) (E := H) (F := F)).toContinuousLinearMap.adjoint
        (featureFlip (f t) (featureFlip (f s) (WithLp.toLp 2 (x, (0 : F)))))
    rw [firstSummand_adjoint_apply, featureFlip_apply, featureFlip_apply]
    simp [WithLp.fst, WithLp.snd]

/-- Construct a dilation by completing the isometries of the positive chronological kernel. -/
theorem hasUnitaryDilation_of_continuousAdjointSlices {b : ℝ} {T : ℝ → ℝ → H →L[𝕜] H}
    (hT : IsEvolutionFamily b T) (hC : IsContractiveOn b T)
    (ha : HasContinuousAdjointSlices b T) : HasUnitaryDilation.{max u v} b T := by
  let K := chronologicalGram b T
  let _ : Fact K.PosSemidef := ⟨chronologicalGram_posSemidef hT hC⟩
  let F := KernelSpace K
  let f : Times b → H →L[𝕜] F := kernelFeature K
  have hgram (t s : Times b) : (f t).adjoint ∘L f s = K t s :=
    (kernel_factorization K t s).symm
  have hf (t : Times b) : (f t).adjoint ∘L f t = 1 := (hgram t t).trans (gram_diag hT t)
  have hnorm (t : Times b) (x : H) : ‖f t x‖ = ‖x‖ :=
    (f t).norm_map_iff_adjoint_comp_self.mpr (hf t) x
  have hd : Dense (Submodule.span 𝕜
      (Set.range fun p : Times b × H => f p.1 p.2) : Set F) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (kernelFeature_dense K)
  exact dilation_of_features f hf
    (fun t s h => (hgram t s).trans (chronologicalGram_apply_of_le h))
    (continuous_feature_adjoint f (fun s x =>
      (continuous_gram_column hT ha s x).congr fun t =>
        congrArg (fun A : H →L[𝕜] H => A x) (hgram t s).symm) hd hnorm)

/-- The exact criterion, over real or complex Hilbert spaces. -/
theorem hasUnitaryDilation_iff_continuousAdjointSlices {b : ℝ}
    {T : ℝ → ℝ → H →L[𝕜] H} (hT : IsEvolutionFamily b T) (hC : IsContractiveOn b T) :
    HasUnitaryDilation.{max u v} b T ↔ HasContinuousAdjointSlices b T :=
  ⟨fun h c hc hcb v => adjoint_continuousOn_of_hasUnitaryDilation h c hc hcb v,
    hasUnitaryDilation_of_continuousAdjointSlices hT hC⟩

/-- In finite dimension strong continuity of the evolution already controls its adjoints. -/
theorem hasUnitaryDilation_of_finiteDimensional [FiniteDimensional 𝕜 H] {b : ℝ}
    {T : ℝ → ℝ → H →L[𝕜] H} (hT : IsEvolutionFamily b T) (hC : IsContractiveOn b T) :
    HasUnitaryDilation.{max u v} b T := by
  apply hasUnitaryDilation_of_continuousAdjointSlices hT hC
  intro c _ hcb x
  have hnorm : ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Delta b) :=
    continuousOn_clm_apply.mpr hT.sot
  have hslice : ContinuousOn (fun s => T c s) (Set.Icc 0 c) :=
    hnorm.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs => ⟨hs.1, hs.2, hcb⟩)
  exact (ContinuousLinearMap.apply 𝕜 H x).continuous.comp_continuousOn
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hslice)

end UnitaryDilation

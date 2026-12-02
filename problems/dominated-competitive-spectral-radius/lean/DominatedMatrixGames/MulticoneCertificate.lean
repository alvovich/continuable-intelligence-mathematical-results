import DominatedMatrixGames.MulticoneGrowth

namespace DominatedMatrixGames

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

private abbrev Space (d : Type*) [Fintype d] := EuclideanSpace ℝ d

omit [Nonempty d] in
theorem continuous_act :
    Continuous (fun p : RealMatrix d × Space d ↦ act p.1 p.2) := by
  have h : Continuous (Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ)) :=
    (Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  exact (h.comp continuous_fst).clm_apply continuous_snd

omit [Nonempty d] in
private theorem act_one (x : Space d) : act (1 : RealMatrix d) x = x := by
  simp [act]

omit [Nonempty d] in
theorem act_injective_of_isUnit {M : RealMatrix d} (hM : IsUnit M) :
    Function.Injective (act M) := by
  obtain ⟨U, rfl⟩ := hM
  intro x y h
  have h' := congrArg (act (↑U⁻¹ : RealMatrix d)) h
  simpa only [← act_mul, Units.inv_mul, act_one] using h'

omit [Nonempty d] in
theorem act_smul (M : RealMatrix d) (r : ℝ) (x : Space d) :
    act M (r • x) = r • act M x := by simp [act]

private theorem exists_cthickening_mapsTo {X Y Z : Type*} [MetricSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z]
    {K U : Set X} {V : Set Y} {W : Set Z} {f : X × Y → Z}
    (hK : IsCompact K) (hV : IsCompact V) (hU : IsOpen U) (hW : IsOpen W)
    (hKU : K ⊆ U) (hf : Continuous f) (hKV : MapsTo f (K ×ˢ V) W) :
    ∃ r > 0, Metric.cthickening r K ⊆ U ∧ MapsTo f (Metric.cthickening r K ×ˢ V) W := by
  obtain ⟨U', V', hU', _, hKU', hVV', hUV⟩ := generalized_tube_lemma hK hV (hW.preimage hf) hKV
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open (hU'.inter hU)
    (subset_inter hKU' hKU)
  refine ⟨r, hr, fun x hx ↦ (hsub hx).2, fun p hp ↦ ?_⟩
  exact hUV ⟨(hsub hp.1).1, hVV' hp.2⟩

omit [Nonempty d] in
/-- Open cone trapping on a compact set of unit directions persists on a compact closed
thickening of the matrix family. -/
theorem strict_trapping_on_closed_thickening {K₀ : Set (RealMatrix d)}
    (hK₀ : IsCompact K₀) (hU : ∀ M ∈ K₀, IsUnit M)
    {V W : Set (Space d)} (hV : IsCompact V) (hW : IsOpen W)
    (htrap : ∀ M ∈ K₀, ∀ x ∈ V, act M x ∈ W) :
    ∃ r > 0, ∀ M ∈ Metric.cthickening r K₀, IsUnit M ∧ ∀ x ∈ V, act M x ∈ W := by
  have hUnits : IsOpen {M : RealMatrix d | IsUnit M} := Units.isOpen
  have hpre : MapsTo (fun p : RealMatrix d × Space d ↦ act p.1 p.2) (K₀ ×ˢ V) W :=
    fun p hp ↦ htrap p.1 hp.1 p.2 hp.2
  obtain ⟨r, hr, hsub, hmaps⟩ := exists_cthickening_mapsTo hK₀ hV hUnits hW
    hU (continuous_act (d := d)) hpre
  refine ⟨r, hr, fun M hM ↦ ⟨hsub hM, fun x hx ↦ ?_⟩⟩
  exact hmaps (x := (M, x)) ⟨hM, hx⟩

/-- The strict cone mechanism yields a common product control on a compact closed thickening.
The cone input records strict projective trapping and a separating hyperplane in homogeneous
vector coordinates. -/
theorem exists_productControl_of_strict_cone {K₀ : Set (RealMatrix d)}
    (hK₀ : IsCompact K₀) (hKne : K₀.Nonempty) (hU : ∀ M ∈ K₀, IsUnit M)
    {C C₀ : Set (Space d)}
    (hC : IsOpen C) (hsub : C₀ ⊆ C) (hne : C₀.Nonempty) (hnz : ∀ x ∈ C₀, x ≠ 0)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x ∈ C₀, r • x ∈ C₀)
    (hcompact : IsCompact {x ∈ C₀ | ‖x‖ = 1})
    (htrap : ∀ M ∈ K₀, ∀ x ∈ C, act M x ∈ interior C₀)
    (l : Space d →L[ℝ] ℝ) (hsep : ∀ x ∈ C₀, l x ≠ 0) :
    ∃ r > 0, ∃ G : ProductControl (Metric.cthickening r K₀),
      G.cone = C₀ ∧ G.kappa < 1 ∧
      (∃ M ∈ Metric.cthickening r K₀, G.minNorm = ‖M‖) ∧
      (∃ M ∈ Metric.cthickening r K₀, G.maxNorm = ‖M‖) := by
  let W : Set (Space d) := {x ∈ C₀ | ‖x‖ = 1}
  have hW (x : Space d) (hx : x ∈ C₀) : ‖x‖⁻¹ • x ∈ W := by
    have hpos := norm_pos_iff.mpr (hnz x hx)
    refine ⟨hhom _ (inv_pos.mpr hpos) _ hx, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hWne : W.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, hW x hx⟩
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hWne l.continuous.abs.continuousOn
  let η := |l p|
  have hη : 0 < η := abs_pos.mpr (hsep p hp.1)
  have hl : l ≠ 0 := by
    intro hz
    exact hsep p hp.1 (by simp [hz])
  have hlin (x : Space d) (hx : x ∈ C₀) : η * ‖x‖ ≤ |l x| := by
    have hg := hmin (hW x hx)
    change η ≤ |l (‖x‖⁻¹ • x)| at hg
    have hx' := norm_pos_iff.mpr (hnz x hx)
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hx'.le)] at hg
    exact (le_div_iff₀ hx').mp (by rwa [← div_eq_inv_mul] at hg)
  obtain ⟨s, hs, hSC⟩ := hcompact.exists_cthickening_subset_open hC (fun _ h ↦ hsub h.1)
  let V := Metric.cthickening s W
  let δ := min s (1 / 2)
  have hδ : 0 < δ := lt_min hs (by norm_num)
  have hδ₁ : δ < 1 := (min_le_right s (1 / 2)).trans_lt (by norm_num)
  have hδs : δ ≤ s := min_le_left _ _
  obtain ⟨r, hr, hKr⟩ := strict_trapping_on_closed_thickening hK₀ hU hcompact.cthickening
    isOpen_interior (fun M hM x hx ↦ htrap M hM x (hSC hx))
  let K := Metric.cthickening r K₀
  have hnorm (u : Space d) (hu : u ∈ C₀) (x : Space d) (hx : ‖x - u‖ ≤ δ * ‖u‖) :
      ‖u‖⁻¹ • x ∈ V := by
    apply Metric.mem_cthickening_of_dist_le _ _ _ _ (hW u hu)
    have hp := norm_pos_iff.mpr (hnz u hu)
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    apply le_trans _ hδs
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hp).mpr hx
  have hscale (M : RealMatrix d) (hM : M ∈ K) (u : Space d) (hu : u ∈ C₀)
      (x : Space d) (hx : ‖x - u‖ ≤ δ * ‖u‖) : act M x ∈ C₀ := by
    have ht := interior_subset ((hKr M hM).2 _ (hnorm u hu x hx))
    have hu' := norm_pos_iff.mpr (hnz u hu)
    have h := hhom ‖u‖ hu' _ ht
    rwa [act_smul, smul_smul, mul_inv_cancel₀ hu'.ne', one_smul] at h
  have hinv (M : RealMatrix d) (hM : M ∈ K) (x : Space d) (hx : x ∈ C₀) :
      act M x ∈ C₀ := hscale M hM x hx x (by simpa using mul_nonneg hδ.le (norm_nonneg x))
  have hprod : ∀ w : List (RealMatrix d), w ≠ [] → (∀ M ∈ w, M ∈ K) →
      ∀ u ∈ C₀, ∀ x, ‖x - u‖ ≤ δ * ‖u‖ → act w.prod x ∈ C₀ := by
    intro w
    induction w with
    | nil => simp
    | cons M w ih =>
      intro _ hw u hu x hx
      have hM := hw M (by simp)
      cases w with
      | nil => simpa using hscale M hM u hu x hx
      | cons N w =>
        rw [List.prod_cons, act_mul]
        exact hinv M hM _ (ih (by simp) (fun P hP ↦ hw P (List.mem_cons_of_mem _ hP)) u hu x hx)
  let κ := min (1 / 2) (δ * η / ‖l‖)
  have hκ : 0 < κ := lt_min (by norm_num) (div_pos (mul_pos hδ hη) (norm_pos_iff.mpr hl))
  have hκ₁ : κ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hgrow (w : List (RealMatrix d)) (hw : ∀ M ∈ w, M ∈ K) (u : Space d) (hu : u ∈ C₀) :
      κ * ‖w.prod‖ * ‖u‖ ≤ ‖act w.prod u‖ := by
    by_cases h0 : w = []
    · subst w
      simpa [act_one] using mul_le_mul_of_nonneg_right hκ₁.le (norm_nonneg u)
    · let P := Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) w.prod
      have hP : Function.Injective P :=
        act_injective_of_isUnit (List.prod_isUnit fun M hM ↦ (hKr M (hw M hM)).1)
      have hg := norm_growth_of_transverse_ball P hP l hl (hnz u hu) hδ hδ₁ hη
        (fun x hx ↦ hlin _ (hprod w h0 hw u hu x hx))
      have hle : κ * ‖w.prod‖ * ‖u‖ ≤ (δ * η / ‖l‖) * ‖w.prod‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
          (norm_nonneg _)
      exact hle.trans (by simpa only [P, act, Matrix.cstar_norm_def] using hg)
  obtain ⟨G, hG, hk, hlo, hhi⟩ := ProductControl.exists_of_compact_growth
    hK₀.cthickening (hKne.mono (Metric.self_subset_cthickening K₀)) (fun M hM ↦ (hKr M hM).1)
    C₀ hne hnz hinv hκ hκ₁.le hgrow
  exact ⟨r, hr, G, hG, hk ▸ hκ₁, hlo, hhi⟩

end

end DominatedMatrixGames

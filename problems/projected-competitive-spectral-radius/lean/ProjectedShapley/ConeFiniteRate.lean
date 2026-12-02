import ProjectedShapley.ChronologicalValue

/-! # The literal proper-cone game and its finite-action logarithmic rate -/

open Set Filter Function
open scoped Topology

namespace ProjectedShapley

variable {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Invariance of the original cone yields invariance of its mass-one section. -/
theorem invariant_massOneSection
    (C K : ProperCone ℝ E) (mass : E →L[ℝ] ℝ)
    (T : E →L[ℝ] E) (hK : ∀ x ∈ K, T x ∈ K) (hKC : K ≤ C)
    (x : ↥((K : Set E) ∩ massOneSection C mass)) (hpos : 0 < mass (T x.val)) :
    (mass (T x.val))⁻¹ • T x.val ∈ (K : Set E) ∩ massOneSection C mass := by
  have h := K.smul_mem (hK _ x.property.1) (inv_nonneg.mpr hpos.le)
  exact ⟨h, hKC h, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']⟩

/-- The original unnormalized escape payoff has the same rate as the normalized game. -/
theorem proper_cone_finite_escape_rate
    (C : ProperCone ℝ E) (mass : E →L[ℝ] ℝ) (hmass : ∀ z ∈ C, 0 ≤ mass z)
    (X : Set E) (hX : IsCompact X) (x₀ : X)
    (hsmall : X ⊆ intrinsicInterior ℝ (massOneSection C mass))
    (hsolid : (interior (C : Set E)).Nonempty)
    (as : Finset A) (bs : Finset B) (ha : as.Nonempty) (hb : bs.Nonempty)
    (T : A → B → E →L[ℝ] E)
    (hT : ∀ a b z, z ∈ C → T a b z ∈ C)
    (hTi : ∀ a b z, z ∈ interior (C : Set E) → T a b z ∈ interior (C : Set E))
    (hInv : ∀ a b (x : X), (mass (T a b x.val))⁻¹ • T a b x.val ∈ X) :
    let hn : ∀ x : X, mass x.val = 1 := fun x => (intrinsicInterior_subset (hsmall x.property)).2
    let hi : ∀ x : X, x.val ∈ interior (C : Set E) := fun x =>
      intrinsicInterior_massOneSection_subset C mass hmass hsolid x₀.val (hn x₀)
        (hsmall x.property)
    let hp := fun a b (x : X) => mass_pos_on_interior C mass hmass x₀.val (hn x₀)
      (hTi a b x.val (hi x))
    let r := fun x a b => coneReward mass X (T a b) (hp a b) x
    let next := fun x a b => coneNext mass X (T a b) (hp a b) (hInv a b) x
    ∃ v : C(X, ℝ), ∃ ρ : ℝ,
      (∀ x, shapley as bs ha hb r next v x = v x + ρ) ∧
      (∀ x y : X, v x - v y ≤ coneFunk C x.val y.val) ∧
      ∀ x : X, Tendsto (fun n : ℕ =>
        wordValue as bs ha hb n (fun w => coneFunk C (rawProduct T x.val w) x.val) / (n : ℝ))
          atTop (𝓝 ρ) := by
  intro hn hi hp r next
  let := isCompact_iff_compactSpace.mp hX
  obtain ⟨v, ρ, hEq, hdir⟩ :=
    proper_cone_additive_eigenfunction C mass hmass X hX x₀ hsmall hsolid as bs ha hb T hT hTi hInv
  refine ⟨v, ρ, hEq, hdir, fun x => ?_⟩
  have hrescale (y : X) a b : T a b y.val =
      Real.exp (r y a b) • (next y a b).val := by
    change T a b y.val = Real.exp (Real.log (mass (T a b y.val))) •
      ((mass (T a b y.val))⁻¹ • T a b y.val)
    rw [Real.exp_log (hp a b y), smul_smul, mul_inv_cancel₀ (hp a b y).ne', one_smul]
  have pos (y : X) : 0 < mass y.val := hn y ▸ zero_lt_one
  have hcont : Continuous (fun y : X => coneFunk C y.val x.val) :=
    (continuous_coneFunk_on_compact C mass hmass X hX
      (fun z hz => hi ⟨z, hz⟩) (fun z hz => hn ⟨z, hz⟩)).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : X => x)))
  obtain ⟨D, hD⟩ := (isCompact_range hcont).bddAbove
  obtain ⟨lo, hlo⟩ := (isCompact_range v.continuous).bddBelow
  obtain ⟨hiV, hhi⟩ := (isCompact_range v.continuous).bddAbove
  have he := escape_value_tendsto as bs ha hb r next v ρ lo hiV hEq
    (fun z => hlo (mem_range_self z)) (fun z => hhi (mem_range_self z))
    (fun y => coneFunk C y.val x.val) D (fun z =>
      ⟨coneFunk_nonneg_of_normalized C mass hmass (hi x) (hn z) (hn x), hD (mem_range_self z)⟩) x
  simpa only [wordValue_coneFunk C mass hmass as bs ha hb Subtype.val T r next hi pos hrescale]
    using he

end ProjectedShapley

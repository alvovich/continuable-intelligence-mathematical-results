import ProjectedShapley.ConeTransition
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology

/-! # The small-cone section and its original normalized transitions -/

open Set Metric
open scoped Topology Pointwise BoundedContinuousFunction

namespace ProjectedShapley

variable {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (C : ProperCone ℝ E) (mass : E →L[ℝ] ℝ)

def massOneSection : Set E := {x | x ∈ C ∧ mass x = 1}

theorem positive_smul_mem_cone_interior {x : E} (hx : x ∈ interior (C : Set E))
    {r : ℝ} (hr : 0 < r) : r • x ∈ interior (C : Set E) := by
  have hsub : r • (C : Set E) ⊆ (C : Set E) := by
    rintro y ⟨z, hz, rfl⟩
    exact C.smul_mem hz hr.le
  apply interior_mono hsub
  rw [interior_smul₀ hr.ne']
  exact smul_mem_smul_set hx

variable (hmass : ∀ z ∈ C, 0 ≤ mass z)
include hmass

theorem intrinsicInterior_massOneSection_subset
    (hsolid : (interior (C : Set E)).Nonempty) (x₀ : E) (hx₀ : mass x₀ = 1) :
    intrinsicInterior ℝ (massOneSection C mass) ⊆ interior (C : Set E) := by
  obtain ⟨p, hp⟩ := hsolid
  have hp' := mass_pos_on_interior C mass hmass x₀ hx₀ hp
  let q := (mass p)⁻¹ • p
  have hq : q ∈ interior (C : Set E) := positive_smul_mem_cone_interior C hp (inv_pos.mpr hp')
  let Δ := massOneSection C mass
  have hqΔ : q ∈ Δ := by
    refine ⟨interior_subset hq, ?_⟩
    change mass ((mass p)⁻¹ • p) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hp'.ne']
  intro x hx
  obtain ⟨u, hu, heq⟩ := mem_intrinsicInterior.mp hx
  let span := affineSpan ℝ Δ
  have hU : ((↑) ⁻¹' Δ : Set span) ∈ 𝓝 u := mem_interior_iff_mem_nhds.mp hu
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let t := r / (‖x - q‖ + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hxS : x ∈ span := heq ▸ u.property
  have hqS : q ∈ span := subset_affineSpan ℝ Δ hqΔ
  have hrS : x - q ∈ span.direction := AffineSubspace.vsub_mem_direction hxS hqS
  have hvS : x + t • (x - q) ∈ span := by
    simpa only [vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction (span.direction.smul_mem t hrS) hxS
  let v : span := ⟨x + t • (x - q), hvS⟩
  have hv : v ∈ Metric.ball u r := by
    change dist (x + t • (x - q)) (u : E) < r
    rw [heq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have hvC : (v : E) ∈ C := ((hball hv) : (v : E) ∈ Δ).1
  have hs : x ∈ openSegment ℝ q (v : E) := by
    rw [mem_openSegment_iff_div]
    refine ⟨t, 1, ht, zero_lt_one, ?_⟩
    change _ • q + _ • (x + t • (x - q)) = x
    match_scalars <;> field_simp [show (t + 1) ≠ 0 by positivity] <;> ring
  exact C.convex.openSegment_interior_self_subset_interior hq hvC hs

/-- The reward from the original continuous linear product. -/
noncomputable def coneReward (X : Set E) (T : E →L[ℝ] E)
    (hp : ∀ x : X, 0 < mass (T x.val)) : C(X, ℝ) :=
  ⟨fun x => Real.log (mass (T x.val)),
    (mass.continuous.comp (T.continuous.comp continuous_subtype_val)).log
      (fun x => (hp x).ne')⟩

/-- The actual normalized successor in the invariant section. -/
noncomputable def coneNext (X : Set E) (T : E →L[ℝ] E)
    (hp : ∀ x : X, 0 < mass (T x.val))
    (hInv : ∀ x : X, (mass (T x.val))⁻¹ • T x.val ∈ X) : C(X, X) :=
  ⟨fun x => ⟨(mass (T x.val))⁻¹ • T x.val, hInv x⟩, by
    apply Continuous.subtype_mk
    exact (((mass.continuous.comp (T.continuous.comp continuous_subtype_val))).inv₀
      (fun x => (hp x).ne')).smul (T.continuous.comp continuous_subtype_val)⟩

/-- The directed eigenfunction for the actual invariant small-cone game. -/
theorem proper_cone_additive_eigenfunction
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
    ∃ v : C(X, ℝ), ∃ ρ : ℝ,
      (∀ x : X, orderedValue as bs ha hb (fun a b => coneReward mass X (T a b) (hp a b) x +
        v (coneNext mass X (T a b) (hp a b) (hInv a b) x)) = v x + ρ) ∧
      ∀ x y : X, v x - v y ≤ coneFunk C x.val y.val := by
  intro hn hi hp
  let := isCompact_iff_compactSpace.mp hX
  let reward := fun a b => coneReward mass X (T a b) (hp a b)
  let next := fun a b => coneNext mass X (T a b) (hp a b) (hInv a b)
  let D := fun x y : X => coneFunk C x.val y.val
  have cont : Continuous fun p : X × X => D p.1 p.2 :=
    continuous_coneFunk_on_compact C mass hmass X hX (fun x hx => hi ⟨x, hx⟩)
      (fun x hx => hn ⟨x, hx⟩)
  have diag : ∀ x : X, D x x = 0 := by
    intro x
    change Real.log (coneGauge C x.val x.val) = 0
    rw [coneGauge_diag C mass hmass (hi x) (hn x ▸ zero_lt_one), Real.log_one]
  have nonneg : ∀ x y : X, 0 ≤ D x y :=
    fun x y => coneFunk_nonneg_of_normalized C mass hmass (hi y) (hn x) (hn y)
  have rescale (x : X) (a : A) (b : B) :
      T a b x.val = mass (T a b x.val) • (next a b x).val := by
    change T a b x.val = mass (T a b x.val) • ((mass (T a b x.val))⁻¹ • T a b x.val)
    rw [smul_smul, mul_inv_cancel₀ (hp a b x).ne', one_smul]
  have cmp : ∀ (x y : X) a, a ∈ as → ∀ b, b ∈ bs →
      reward a b x - reward a b y + D (next a b x) (next a b y) ≤ D x y := by
    intro x y a _ b _
    exact cone_normalized_comparison C mass hmass _ (hT a b) (hi y) (hi (next a b y))
      (hn x) (hn y) (hn (next a b x)) (hn (next a b y)) (hp a b x) (hp a b y)
      (rescale x a b) (rescale y a b)
  obtain ⟨v, ρ, hv, hdir⟩ :=
    exists_directed_additive_eigenfunction as bs ha hb reward next x₀ D cont diag nonneg cmp
  exact ⟨v.toContinuousMap, ρ, hv, hdir⟩

end ProjectedShapley

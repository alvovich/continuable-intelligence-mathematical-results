import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Convex.Cone.Basic
import Mathlib.Tactic

/-! # Attained equality-constrained conic duality from geometric separation -/

namespace WignerDilation.OperatorProofs.Support.ConicEqualityDuality

open Set

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- The real cost epigraph of the actual positive variables and moment map. -/
def epigraph (K : ConvexCone ℝ X) (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) : Set (Y × ℝ) :=
  {z | ∃ x ∈ K, A x = z.1 ∧ c x ≤ z.2}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
/-- Its convexity is inherited directly from the variable cone. -/
theorem epigraph_convex (K : ConvexCone ℝ X) (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) :
    Convex ℝ (epigraph K A c) := by
  rintro u ⟨x, hx, hAx, hcx⟩ v ⟨y, hy, hAy, hcy⟩ a b ha hb hab
  refine ⟨a • x + b • y, K.convex hx hy ha hb hab, ?_, ?_⟩
  · change A (a • x + b • y) = a • u.1 + b • v.1
    rw [map_add, map_smul, map_smul, hAx, hAy]
  · change c (a • x + b • y) ≤ a * u.2 + b * v.2
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hcx ha) (mul_le_mul_of_nonneg_left hcy hb)

omit [FiniteDimensional ℝ X] in
/-- Surjective equality constraints preserve a nonempty interior of the cost epigraph. -/
theorem epigraph_interior_nonempty (K : ConvexCone ℝ X) (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ)
    (hA : Function.Surjective A) (hK : (interior (K : Set X)).Nonempty) :
    (interior (epigraph K A c)).Nonempty := by
  let L : X × ℝ →ₗ[ℝ] Y × ℝ :=
    (A.comp (LinearMap.fst ℝ X ℝ)).prod
      ((c.comp (LinearMap.fst ℝ X ℝ)) + LinearMap.snd ℝ X ℝ)
  have hL : Function.Surjective L := by
    rintro ⟨y, t⟩
    obtain ⟨x, hx⟩ := hA y
    exact ⟨(x, t - c x), by simp [L, hx]⟩
  let U := (interior (K : Set X)) ×ˢ Ioi (0 : ℝ)
  have hopen : IsOpen (L '' U) :=
    L.isOpenMap_of_finiteDimensional hL U (isOpen_interior.prod isOpen_Ioi)
  have hsub : L '' U ⊆ epigraph K A c := by
    rintro z ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    refine ⟨x, interior_subset hx, rfl, ?_⟩
    change c x ≤ c x + t
    exact le_add_of_nonneg_right ht.le
  obtain ⟨x, hx⟩ := hK
  exact ⟨L (x, 1), (interior_maximal hsub hopen) ⟨(x, 1), ⟨hx, by norm_num⟩, rfl⟩⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
/-- A minimum on a fixed fiber lies on the actual epigraph boundary. -/
theorem minimum_not_interior (K : ConvexCone ℝ X) (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ)
    (b : Y) (v : ℝ) (hmin : ∀ x ∈ K, A x = b → v ≤ c x) :
    (b, v) ∉ interior (epigraph K A c) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (b, v) h
  have hy : (b, v - ε / 2) ∈ Metric.ball (b, v) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
    have he : v - ε / 2 - v = -(ε / 2) := by ring
    rw [he, abs_neg, abs_of_pos (by positivity : 0 < ε / 2), max_eq_right (by positivity)]
    linarith
  obtain ⟨x, hx, hAx, hcx⟩ := interior_subset (hball hy)
  have hh := hmin x hx hAx
  linarith

omit [FiniteDimensional ℝ X] in
/-- A real linear functional nonnegative on a cone and zero at an interior point is zero. -/
theorem functional_zero_of_interior_min (K : ConvexCone ℝ X) (f : X →L[ℝ] ℝ)
    (x : X) (hx : x ∈ interior (K : Set X)) (hf : ∀ y ∈ K, 0 ≤ f y) (hz : f x = 0) : f = 0 := by
  by_contra hn
  have ho : IsOpen (f '' interior (K : Set X)) := f.isOpenMap_of_ne_zero hn _ isOpen_interior
  have hm : (0 : ℝ) ∈ f '' interior (K : Set X) := ⟨x, hx, hz⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 hm
  have he : -ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith : -ε / 2 < 0)]
    linarith
  obtain ⟨y, hy, hfy⟩ := hball he
  have hnon := hf y (interior_subset hy)
  linarith

/-- Finite-dimensional equality conic duality with a genuine interior feasible point.
The only optimization input is an attained primal minimum; dual existence is proved here. -/
theorem attained_dual (K : ConvexCone ℝ X) (hzero : (0 : X) ∈ K)
    (A : X →ₗ[ℝ] Y) (c : X →ₗ[ℝ] ℝ) (hA : Function.Surjective A) (b : Y)
    (x₀ : X) (hx₀ : x₀ ∈ interior (K : Set X)) (hA₀ : A x₀ = b)
    (xstar : X) (hstar : xstar ∈ K) (hAstar : A xstar = b)
    (hmin : ∀ x ∈ K, A x = b → c xstar ≤ c x) :
    ∃ y : Y →ₗ[ℝ] ℝ, y b = c xstar ∧ ∀ x ∈ K, y (A x) ≤ c x := by
  obtain ⟨f, hfne, hf⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (epigraph_convex K A c) (minimum_not_interior K A c b (c xstar) hmin)
    (epigraph_interior_nonempty K A c hA ⟨x₀, hx₀⟩)
  have hz : f (b, c xstar) = 0 := by
    have h₀ := hf (0, 0) ⟨0, hzero, by simp, by simp⟩
    have h₂ := hf ((2 : ℝ) • b, 2 * c xstar)
      ⟨(2 : ℝ) • xstar, K.smul_mem (by norm_num) hstar, by simp [hAstar], by simp⟩
    have he : f ((2 : ℝ) • b, 2 * c xstar) = 2 * f (b, c xstar) := by
      change f ((2 : ℝ) • (b, c xstar)) = _
      rw [map_smul, smul_eq_mul]
    rw [he] at h₂
    have h₀' : 0 ≤ f (b, c xstar) := by
      change f (0 : Y × ℝ) ≤ _ at h₀
      simpa only [map_zero] using h₀
    linarith
  have hf₀ : ∀ z ∈ epigraph K A c, f z ≤ 0 := fun z hz' => hz ▸ hf z hz'
  let β := f (0, 1)
  let ell : Y →ₗ[ℝ] ℝ := f.toLinearMap.comp (LinearMap.inl ℝ Y ℝ)
  have split (y : Y) (t : ℝ) : f (y, t) = ell y + t * β := by
    have he : (y, t) = (y, 0) + t • ((0, 1) : Y × ℝ) := by ext <;> simp
    rw [he, map_add, map_smul, smul_eq_mul]
    rfl
  have hβ : β ≤ 0 := hf₀ (0, 1) ⟨0, hzero, by simp, by simp⟩
  have hβne : β ≠ 0 := by
    intro hβ0
    let g : X →L[ℝ] ℝ := (ell.comp A).toContinuousLinearMap
    have hg : ∀ x ∈ K, 0 ≤ (-g) x := by
      intro x hx
      have hh := hf₀ (A x, c x) ⟨x, hx, rfl, le_rfl⟩
      rw [split, hβ0, mul_zero, add_zero] at hh
      simpa [g] using neg_nonneg.mpr hh
    have hg₀ : (-g) x₀ = 0 := by
      have hh := hz
      rw [split, hβ0, mul_zero, add_zero] at hh
      simpa [g, hA₀] using congrArg Neg.neg hh
    have hgz := functional_zero_of_interior_min K (-g) x₀ hx₀ hg hg₀
    apply hfne
    apply ContinuousLinearMap.ext
    intro z
    rcases z with ⟨y, t⟩
    obtain ⟨x, rfl⟩ := hA y
    have hh := congrArg (fun k : X →L[ℝ] ℝ => k x) hgz
    have he : ell (A x) = 0 := by simpa [g] using hh
    simp [split, he, hβ0]
  have hβneg : β < 0 := lt_of_le_of_ne hβ hβne
  refine ⟨(-β)⁻¹ • ell, ?_, ?_⟩
  · have hh := hz
    rw [split] at hh
    change (-β)⁻¹ * ell b = c xstar
    rw [inv_mul_eq_div]
    apply (div_eq_iff (neg_ne_zero.mpr hβne)).mpr
    linarith
  · intro x hx
    have hh := hf₀ (A x, c x) ⟨x, hx, rfl, le_rfl⟩
    rw [split] at hh
    change (-β)⁻¹ * ell (A x) ≤ c x
    rw [inv_mul_le_iff₀ (neg_pos.mpr hβneg)]
    linarith

end

end WignerDilation.OperatorProofs.Support.ConicEqualityDuality

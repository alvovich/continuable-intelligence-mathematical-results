import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# The level-four ternary-sextic locus

The first seven coordinates come from ternary cubics. The three remaining
coordinates are free. A polynomial curve supplies the boundary of this chart.
-/

open Filter Set
open scoped Topology

namespace ToricDualSextics

abbrev Coords (K : Type*) := Fin 10 → K

section Ring

variable {K : Type*} [CommRing K]

/-- Seven lexicographic cubic monomials and three freely chosen coordinates. -/
def prefixVector (x y z s t u : K) : Coords K :=
  ![x ^ 3, x ^ 2 * y, x ^ 2 * z, x * y ^ 2, x * y * z, x * z ^ 2, y ^ 3, s, t, u]

/-- The affine cone of actual prefix vectors before taking its closure. -/
def RawPrefix : Set (Coords K) :=
  {p | ∃ x y z s t u, p = prefixVector x y z s t u}

/-- Six homogeneous equations for the level-four locus. -/
def Equations (p : Coords K) : Prop :=
  p 0 * p 3 = p 1 ^ 2 ∧
  p 0 * p 4 = p 1 * p 2 ∧
  p 0 * p 5 = p 2 ^ 2 ∧
  p 0 ^ 2 * p 6 = p 1 ^ 3 ∧
  p 0 * p 6 ^ 2 = p 3 ^ 3 ∧
  p 3 * p 5 = p 4 ^ 2

theorem prefix_equations (x y z s t u : K) : Equations (prefixVector x y z s t u) := by
  unfold Equations prefixVector
  change x ^ 3 * (x * y ^ 2) = (x ^ 2 * y) ^ 2 ∧
    x ^ 3 * (x * y * z) = (x ^ 2 * y) * (x ^ 2 * z) ∧
    x ^ 3 * (x * z ^ 2) = (x ^ 2 * z) ^ 2 ∧
    (x ^ 3) ^ 2 * y ^ 3 = (x ^ 2 * y) ^ 3 ∧
    x ^ 3 * (y ^ 3) ^ 2 = (x * y ^ 2) ^ 3 ∧
    (x * y ^ 2) * (x * z ^ 2) = (x * y * z) ^ 2
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

theorem raw_equations {p : Coords K} (hp : p ∈ RawPrefix) : Equations p := by
  obtain ⟨x, y, z, s, t, u, rfl⟩ := hp
  exact prefix_equations x y z s t u

end Ring

section Field

variable {K : Type*} [Field K]

theorem nonzero_chart {p : Coords K} (hp : Equations p) (h0 : p 0 ≠ 0)
    {x : K} (hx : x ^ 3 = p 0) : p ∈ RawPrefix := by
  have hn : x ≠ 0 := by
    intro he
    simp [he] at hx
    exact h0 hx.symm
  obtain ⟨h3, h4, h5, h6, _, _⟩ := hp
  rw [← hx] at h3 h4 h5 h6
  refine ⟨x, p 1 / x ^ 2, p 2 / x ^ 2, p 7, p 8, p 9, ?_⟩
  ext i
  fin_cases i
  · simpa [prefixVector] using hx.symm
  · change p 1 = x ^ 2 * (p 1 / x ^ 2)
    field_simp
  · change p 2 = x ^ 2 * (p 2 / x ^ 2)
    field_simp
  · change p 3 = x * (p 1 / x ^ 2) ^ 2
    field_simp
    linear_combination h3
  · change p 4 = x * (p 1 / x ^ 2) * (p 2 / x ^ 2)
    field_simp
    linear_combination h4
  · change p 5 = x * (p 2 / x ^ 2) ^ 2
    field_simp
    linear_combination h5
  · change p 6 = (p 1 / x ^ 2) ^ 3
    field_simp
    linear_combination h6
  · simp [prefixVector]
  · simp [prefixVector]
  · simp [prefixVector]

theorem zero_chart {p : Coords K} (hp : Equations p) (h0 : p 0 = 0) :
    p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0 := by
  obtain ⟨h1, _, h2, _, h3, h4⟩ := hp
  rw [h0, zero_mul, eq_comm, pow_eq_zero_iff (by decide : 2 ≠ 0)] at h1 h2
  rw [h0, zero_mul, eq_comm, pow_eq_zero_iff (by decide : 3 ≠ 0)] at h3
  rw [h3, zero_mul, eq_comm, pow_eq_zero_iff (by decide : 2 ≠ 0)] at h4
  exact ⟨h1, h2, h3, h4⟩

/-- Polynomial form of the path obtained from x = d a² and z = 1/a. -/
def boundaryCurve (d y s t u a : K) : Coords K :=
  ![d ^ 3 * a ^ 6, d ^ 2 * y * a ^ 4, d ^ 2 * a ^ 3, d * y ^ 2 * a ^ 2,
    d * y * a, d, y ^ 3, s, t, u]

theorem boundaryCurve_raw (d y s t u : K) {a : K} (ha : a ≠ 0) :
    boundaryCurve d y s t u a ∈ RawPrefix := by
  refine ⟨d * a ^ 2, y, a⁻¹, s, t, u, ?_⟩
  ext i
  fin_cases i <;> norm_num [boundaryCurve, prefixVector] <;> field_simp

variable [TopologicalSpace K] [IsTopologicalRing K]

theorem continuous_boundaryCurve (d y s t u : K) :
    Continuous (boundaryCurve d y s t u) := by
  apply continuous_pi
  intro i
  fin_cases i <;> norm_num [boundaryCurve] <;> fun_prop

theorem equations_closed [T2Space K] : IsClosed {p : Coords K | Equations p} := by
  unfold Equations
  apply IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
  apply IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
  apply IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
  apply IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
  apply IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
  exact isClosed_eq (by fun_prop) (by fun_prop)

theorem closure_iff_equations [T2Space K] [NeBot (𝓝[≠] (0 : K))]
    (hcube : ∀ a : K, ∃ y, y ^ 3 = a) (p : Coords K) :
    p ∈ closure RawPrefix ↔ Equations p := by
  constructor
  · intro hm
    exact closure_minimal (fun (_ : Coords K) hp => raw_equations hp) equations_closed hm
  · intro hp
    by_cases h : p 0 = 0
    · obtain ⟨h1, h2, h3, h4⟩ := zero_chart hp h
      obtain ⟨y, hy⟩ := hcube (p 6)
      have he : boundaryCurve (p 5) y (p 7) (p 8) (p 9) 0 = p := by
        ext i
        fin_cases i <;> simp [boundaryCurve, h, h1, h2, h3, h4, hy]
      rw [← he]
      have ht : Tendsto (boundaryCurve (p 5) y (p 7) (p 8) (p 9))
          (𝓝[≠] (0 : K)) (𝓝 (boundaryCurve (p 5) y (p 7) (p 8) (p 9) 0)) :=
        (continuous_boundaryCurve (p 5) y (p 7) (p 8) (p 9)).continuousAt.continuousWithinAt
      apply mem_closure_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin (s := ({0} : Set K)ᶜ)] with a ha
      exact boundaryCurve_raw (p 5) y (p 7) (p 8) (p 9) (by simpa using ha)
    · obtain ⟨x, hx⟩ := hcube (p 0)
      exact subset_closure (nonzero_chart hp h hx)

end Field

theorem real_cube_root (a : ℝ) : ∃ x : ℝ, x ^ 3 = a := by
  rcases le_or_gt 0 a with ha | ha
  · exact ⟨a ^ ((3 : ℝ)⁻¹), Real.rpow_inv_natCast_pow ha (by decide : 3 ≠ 0)⟩
  · have h := Real.rpow_inv_natCast_pow (neg_nonneg.mpr ha.le) (by decide : 3 ≠ 0)
    refine ⟨-((-a) ^ ((3 : ℝ)⁻¹)), ?_⟩
    have he : ((-a) ^ ((3 : ℝ)⁻¹)) ^ 3 = -a := h
    rw [neg_pow, he]
    ring

theorem real_locus (p : Coords ℝ) :
    p ∈ closure RawPrefix ↔ Equations p :=
  closure_iff_equations real_cube_root p

theorem complex_locus (p : Coords ℂ) :
    p ∈ closure RawPrefix ↔ Equations p :=
  closure_iff_equations (fun a => IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 3)) p

end ToricDualSextics

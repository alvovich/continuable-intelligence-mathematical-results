import Mathlib

/-!
# Finitely many convex functions

The theorem of the alternative, the linear error bound in the presence of a point at which all
functions are negative, and kernels of linear functionals.
-/

set_option autoImplicit false

namespace APQuadratic

open Finset
open scoped InnerProductSpace

section Alternative

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The theorem of the alternative for finitely many convex functions. -/
theorem alternative {ι : Type*} (J : Finset ι) (f : ι → U → ℝ)
    (hf : ∀ j ∈ J, ConvexOn ℝ Set.univ (f j)) (hno : ¬ ∃ u, ∀ j ∈ J, f j u < 0) :
    ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧ (∃ j ∈ J, 0 < c j) ∧ ∀ u, 0 ≤ ∑ j ∈ J, c j * f j u := by
  classical
  set s : Set (J → ℝ) := {t | ∀ j, t j < 0} with hs
  set T : Set (J → ℝ) := {t | ∃ u, ∀ j : J, f j u ≤ t j} with hT
  have hs1 : Convex ℝ s := by
    intro x hx y hy a b ha hb hab j
    have h1 := hx j
    have h2 := hy j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.lt_or_eq with h | h
    · nlinarith
    · have : b = 1 := by linarith
      rw [← h, this]; linarith
  have hs2 : IsOpen s := by
    have : s = Set.pi Set.univ fun _ : J => Set.Iio (0 : ℝ) := by
      ext t; simp [hs]
    rw [this]
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio
  have hT1 : Convex ℝ T := by
    rintro x ⟨u, hu⟩ y ⟨v, hv⟩ a b ha hb hab
    refine ⟨a • u + b • v, fun j => ?_⟩
    have h := (hf j j.2).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    simp only [smul_eq_mul] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hu j) ha
    have h2 := mul_le_mul_of_nonneg_left (hv j) hb
    linarith
  have hdisj : Disjoint s T := by
    rw [Set.disjoint_left]
    rintro t ht ⟨u, hu⟩
    exact hno ⟨u, fun j hj => (hu ⟨j, hj⟩).trans_lt (ht ⟨j, hj⟩)⟩
  obtain ⟨F, a, hFs, hFT⟩ := geometric_hahn_banach_open hs1 hs2 hT1 hdisj
  set c : J → ℝ := fun j => F (Pi.single j 1) with hc
  have hF : ∀ t : J → ℝ, F t = ∑ j, c j * t j := by
    intro t
    have e : t = ∑ j, t j • (Pi.single j (1 : ℝ) : J → ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [e, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  -- the constant is nonnegative
  have ha0 : 0 ≤ a := by
    by_contra hneg
    push Not at hneg
    set q := ∑ j, c j with hq
    have h1 : ∀ e : ℝ, 0 < e → -(e * q) < a := by
      intro e he
      have h := hFs (fun _ => -e) (fun _ => by simpa using he)
      rw [hF] at h
      have e1 : ∑ j, c j * -e = -(e * q) := by rw [← sum_mul, hq]; ring
      rwa [e1] at h
    have h2 := h1 (-a / (2 * (|q| + 1))) (by
      have : 0 < |q| + 1 := by positivity
      have : 0 < -a := by linarith
      positivity)
    have h3 : -a / (2 * (|q| + 1)) * q ≤ -a / 2 := by
      have hq1 : 0 < |q| + 1 := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      have := le_abs_self q
      nlinarith
    linarith
  have hc0 : ∀ j, 0 ≤ c j := by
    intro j
    by_contra hneg
    push Not at hneg
    set q := ∑ j, c j with hq
    have h1 : ∀ e : ℝ, 0 ≤ e → -q - e * c j < a := by
      intro e he
      have h := hFs (fun i => -1 - e * (if i = j then 1 else 0)) (fun i => by
        simp only
        split_ifs <;> nlinarith)
      rw [hF] at h
      have e1 : ∑ i, c i * (-1 - e * (if i = j then 1 else 0)) = -q - e * c j := by
        simp only [mul_sub, sum_sub_distrib]
        rw [← sum_mul, ← hq]
        have : ∑ i, c i * (e * (if i = j then (1 : ℝ) else 0)) = e * c j := by
          rw [sum_eq_single j]
          · rw [if_pos rfl]; ring
          · intro i _ hi; rw [if_neg hi]; ring
          · intro h; exact absurd (mem_univ j) h
        rw [this]; ring
      rwa [e1] at h
    have h2 := h1 ((|a + q| + 1) / (-c j)) (by
      have : 0 < -c j := by linarith
      positivity)
    have h3 : (|a + q| + 1) / (-c j) * c j = -(|a + q| + 1) := by
      have : c j ≠ 0 := hneg.ne
      field_simp
    rw [h3] at h2
    have := le_abs_self (a + q)
    linarith
  set c' : ι → ℝ := fun j => if hj : j ∈ J then c ⟨j, hj⟩ else 0 with hc'
  have hsum : ∀ g : ι → ℝ, ∑ j ∈ J, c' j * g j = ∑ j : J, c j * g j := by
    intro g
    rw [← sum_coe_sort J fun j => c' j * g j]
    refine sum_congr rfl fun j _ => ?_
    simp only [hc']
    rw [dif_pos j.2]
  refine ⟨c', fun j => ?_, ?_, fun u => ?_⟩
  · simp only [hc']
    split_ifs
    · exact hc0 _
    · exact le_rfl
  · by_contra hall
    push Not at hall
    have hz : ∀ j : J, c j = 0 := by
      intro j
      have h := hall j j.2
      simp only [hc'] at h
      rw [dif_pos j.2] at h
      exact le_antisymm h (hc0 j)
    have h1 := hFs (fun _ => -1) (fun _ => by norm_num)
    have h2 := hFT (fun j => f j 0) ⟨0, fun _ => le_rfl⟩
    rw [hF] at h1 h2
    simp only [hz, zero_mul, sum_const_zero] at h1 h2
    linarith
  · rw [hsum fun j => f j u, ← hF fun j : J => f j u]
    exact ha0.trans (hFT _ ⟨u, fun _ => le_rfl⟩)

end Alternative

/-- The case of a point at which all functions are negative. -/
theorem slater_bound {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {ι : Type}
    (J : Finset ι) (f : ι → U → ℝ) (hf : ∀ j ∈ J, ConvexOn ℝ Set.univ (f j)) (u₀ : U)
    (h₀ : ∀ j ∈ J, f j u₀ < 0) (R : ℝ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : U, ‖u‖ ≤ R → ∀ ε : ℝ, 0 ≤ ε → (∀ j ∈ J, f j u ≤ ε) →
      ∃ v, (∀ j ∈ J, f j v ≤ 0) ∧ ‖u - v‖ ≤ c * ε := by
  obtain ⟨κ, hκ, hκf⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ j ∈ J, f j u₀ ≤ -κ := by
    rcases J.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun j hj => absurd hj (notMem_empty j)⟩
    · obtain ⟨j, hj, hmax⟩ := exists_max_image J (fun j => f j u₀) hne
      exact ⟨-f j u₀, by have := h₀ j hj; linarith, fun i hi => by have := hmax i hi; linarith⟩
  refine ⟨(R + ‖u₀‖) / κ, by positivity, fun u hu ε hε hfu => ?_⟩
  set t := ε / (ε + κ) with ht
  have hεκ : 0 < ε + κ := by linarith
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hεκ]; linarith
  refine ⟨(1 - t) • u + t • u₀, fun j hj => ?_, ?_⟩
  · have h1 := (hf j hj).2 (Set.mem_univ u) (Set.mem_univ u₀)
      (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
    simp only [smul_eq_mul] at h1
    have h2 : (1 - t) * f j u ≤ (1 - t) * ε :=
      mul_le_mul_of_nonneg_left (hfu j hj) (by linarith)
    have h3 : t * f j u₀ ≤ t * -κ := mul_le_mul_of_nonneg_left (hκf j hj) ht0
    have h4 : (1 - t) * ε + t * -κ = 0 := by rw [ht]; field_simp; ring
    linarith
  · have e : u - ((1 - t) • u + t • u₀) = t • (u - u₀) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [e, norm_smul, Real.norm_of_nonneg ht0]
    have h1 : ‖u - u₀‖ ≤ R + ‖u₀‖ := (norm_sub_le _ _).trans (by linarith)
    have h2 : t ≤ ε / κ := by
      rw [ht]
      gcongr
      linarith
    calc t * ‖u - u₀‖ ≤ ε / κ * (R + ‖u₀‖) := by gcongr
      _ = (R + ‖u₀‖) / κ * ε := by ring

/-- The distance to the kernel of a linear functional. -/
theorem exists_ker_functional {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (l : U →L[ℝ] ℝ) (hl : l ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, ∃ k, l k = 0 ∧ ‖h - k‖ ≤ C * |l h| := by
  obtain ⟨w, hw⟩ : ∃ w, l w ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hl (ContinuousLinearMap.ext hall)
  refine ⟨‖w‖ / |l w|, by positivity, fun h => ⟨h - (l h / l w) • w, ?_, ?_⟩⟩
  · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
  · have e : h - (h - (l h / l w) • w) = (l h / l w) • w := by abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_div]
    apply le_of_eq
    ring

theorem finrank_ker_le {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {p : ℕ} (hp : Module.finrank ℝ U ≤ p + 1) {V : Type}
    [AddCommGroup V] [Module ℝ V] (l : U →ₗ[ℝ] V) (hl : l ≠ 0) :
    Module.finrank ℝ (LinearMap.ker l) ≤ p := by
  have h : LinearMap.ker l ≠ ⊤ := fun h => hl (LinearMap.ker_eq_top.1 h)
  have := Submodule.finrank_lt h
  omega

end APQuadratic

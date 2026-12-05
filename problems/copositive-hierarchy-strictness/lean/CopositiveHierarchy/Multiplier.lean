import Mathlib

/-!
# The power of a multiplier lies in the interior of the cone of its neighbours

Binary forms of degree `r + 1` in `U, V` are written by their coefficients at `U^(r+1-k) V^k`.
A closed convex cone containing `U (U + s V)^r` and `V (U + s V)^r` for all `s ≥ a`, `a > 0`,
contains `(U + s V)^(r+1)` for all `s` near `a`, on both sides.
-/

set_option autoImplicit false

namespace CopositiveHierarchy

open Filter Topology

/-- Coefficients of `(U + s V)^(r+1)`. -/
noncomputable def powVec (r : ℕ) (s : ℝ) : Fin (r + 2) → ℝ :=
  fun k => ((r + 1).choose k : ℝ) * s ^ (k : ℕ)

/-- Coefficients of `U (U + s V)^r`. -/
noncomputable def leftVec (r : ℕ) (s : ℝ) : Fin (r + 2) → ℝ :=
  fun k => (r.choose k : ℝ) * s ^ (k : ℕ)

/-- Coefficients of `V (U + s V)^r`. -/
noncomputable def rightVec (r : ℕ) (s : ℝ) : Fin (r + 2) → ℝ :=
  fun k => ((k : ℕ) * (r + 1).choose k / (r + 1) : ℝ) * s ^ ((k : ℕ) - 1)

theorem powVec_eq (r : ℕ) (s : ℝ) : powVec r s = leftVec r s + s • rightVec r s := by
  ext k
  simp only [powVec, leftVec, rightVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hr : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hk : (k : ℕ) ≤ r + 1 := Nat.lt_succ_iff.1 k.2
  have h1 : ((r + 1).choose k : ℝ) = r.choose k + (k : ℕ) * (r + 1).choose k / (r + 1) := by
    have h := Nat.choose_mul_succ_eq r k
    have h' : (r.choose k : ℝ) * (r + 1) = (r + 1).choose k * ((r + 1) - (k : ℕ)) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) h
      push_cast [Nat.cast_sub hk] at this
      exact this
    field_simp
    linarith
  rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | h0
  · rw [h0]; simp
  · have h2 : s * (((k : ℕ) * (r + 1).choose k / (r + 1) : ℝ) * s ^ ((k : ℕ) - 1)) =
        ((k : ℕ) * (r + 1).choose k / (r + 1) : ℝ) * s ^ (k : ℕ) := by
      have h3 : s ^ (k : ℕ) = s * s ^ ((k : ℕ) - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel h0]
      rw [h3]
      ring
    rw [h2, ← add_mul, ← h1]

/-- A nonzero functional nonnegative at all neighbours is positive at the power. -/
theorem pos_of_nonneg {r : ℕ} {a : ℝ} (ha : 0 < a) {y : Fin (r + 2) → ℝ} (hy : y ≠ 0)
    (hu : ∀ s, a ≤ s → 0 ≤ ∑ k, y k * leftVec r s k)
    (hv : ∀ s, a ≤ s → 0 ≤ ∑ k, y k * rightVec r s k) :
    0 < ∑ k, y k * powVec r a k := by
  by_contra hle
  rw [not_lt] at hle
  set g : ℝ → ℝ := fun s => ∑ k, y k * powVec r s k with hg
  have hdec : ∀ s, g s = ∑ k, y k * leftVec r s k + s * ∑ k, y k * rightVec r s k := by
    intro s
    simp only [hg, powVec_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hder : ∀ s, HasDerivAt g ((r + 1) * ∑ k, y k * rightVec r s k) s := by
    intro s
    have h : HasDerivAt g (∑ k : Fin (r + 2), y k * (((r + 1).choose k : ℝ) *
        ((k : ℕ) * s ^ ((k : ℕ) - 1)))) s :=
      HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pow _ s).const_mul _).const_mul _
    convert h using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hr : ((r : ℝ) + 1) ≠ 0 := by positivity
    simp only [rightVec]
    field_simp
  have hquot : ∀ s, 0 < s → HasDerivAt (fun s => g s / s ^ (r + 1))
      (-(((r : ℝ) + 1) * ∑ k, y k * leftVec r s k) / s ^ (r + 2)) s := by
    intro s hs
    have h := (hder s).fun_div (hasDerivAt_pow (r + 1) s) (pow_ne_zero _ hs.ne')
    refine h.congr_deriv ?_
    rw [hdec s]
    push_cast
    field_simp
    ring
  have hanti : AntitoneOn (fun s => g s / s ^ (r + 1)) (Set.Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici a) ?_ ?_ ?_
    · exact fun s hs => (hquot s (ha.trans_le hs)).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact (hquot s (ha.trans hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs' : a < s := hs
      rw [(hquot s (ha.trans hs')).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2
        (mul_nonneg (by positivity) (hu s hs'.le))) (pow_pos (ha.trans hs') _).le
  have hzero : ∀ s, a ≤ s → g s = 0 := by
    intro s hs
    have hs0 : 0 < s := ha.trans_le hs
    refine le_antisymm ?_ ?_
    · have h := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
      have h2 : g s / s ^ (r + 1) ≤ 0 :=
        h.trans (div_nonpos_of_nonpos_of_nonneg hle (pow_pos ha _).le)
      by_contra hc
      exact absurd h2 (not_le.2 (div_pos (not_le.1 hc) (pow_pos hs0 _)))
    · rw [hdec s]
      exact add_nonneg (hu s hs) (mul_nonneg hs0.le (hv s hs))
  have hP : (∑ k : Fin (r + 2),
      Polynomial.monomial (k : ℕ) (y k * ((r + 1).choose k : ℝ))) = 0 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ici_infinite a).mono fun s hs => ?_)
    have := hzero s hs
    simp only [hg, powVec] at this
    simp only [Set.mem_ofPred_eq, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      Polynomial.eval_zero]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine hy (funext fun j => ?_)
  have := congrArg (fun p => Polynomial.coeff p (j : ℕ)) hP
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single j (fun b _ hb => if_neg fun h => hb (Fin.ext h)) (by simp)] at this
  rw [if_pos rfl] at this
  have hc : ((r + 1).choose j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.lt_succ_iff.1 j.2)).ne'
  simpa [hc] using this

theorem continuous_powVec (r : ℕ) : Continuous (powVec r) := by
  unfold powVec
  fun_prop

/-- The multiplier lemma: near `a`, on both sides, the power lies in the cone. -/
theorem eventually_powVec_mem {r : ℕ} {a : ℝ} (ha : 0 < a) (K : ProperCone ℝ (Fin (r + 2) → ℝ))
    (hu : ∀ s, a ≤ s → leftVec r s ∈ K) (hv : ∀ s, a ≤ s → rightVec r s ∈ K) :
    ∀ᶠ s in 𝓝 a, powVec r s ∈ K := by
  let Y : Set (Fin (r + 2) → ℝ) := {y | ‖y‖ = 1 ∧ ∀ x ∈ K, 0 ≤ ∑ k, y k * x k}
  have hYc : IsCompact Y := by
    have : Y = Metric.sphere 0 1 ∩ ⋂ x ∈ K, {y | 0 ≤ ∑ k, y k * x k} := by
      ext y; simp [Y]
    rw [this]
    refine (isCompact_sphere _ _).inter_right (isClosed_biInter fun x _ => ?_)
    exact isClosed_le continuous_const (by fun_prop)
  have hsep : ∀ x, x ∉ K → ∃ y ∈ Y, ∑ k, y k * x k < 0 := by
    intro x hx
    obtain ⟨f, hf, hfx⟩ := K.hyperplane_separation_point hx
    let z : Fin (r + 2) → ℝ := fun k => f (Pi.single k 1)
    have hz : ∀ w, f w = ∑ k, z k * w k := by
      intro w
      have := (f : (Fin (r + 2) → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ w
      rw [ContinuousLinearMap.coe_coe] at this
      rw [this]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul, mul_comm]
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
    have hz0 : z ≠ 0 := by
      intro h
      rw [hz x, h] at hfx
      simp at hfx
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hscale : ∀ w, ∑ k, (‖z‖⁻¹ • z) k * w k = ‖z‖⁻¹ * f w := by
      intro w
      rw [hz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp [mul_assoc]
    refine ⟨‖z‖⁻¹ • z, ⟨?_, fun w hw => ?_⟩, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · rw [hscale]; exact mul_nonneg (inv_nonneg.2 hn.le) (hf w hw)
    · rw [hscale]; exact mul_neg_of_pos_of_neg (inv_pos.2 hn) hfx
  rcases Y.eq_empty_or_nonempty with hY | hY
  · refine Eventually.of_forall fun s => ?_
    by_contra h
    obtain ⟨y, hy, -⟩ := hsep _ h
    rw [hY] at hy
    exact hy
  obtain ⟨y₀, hy₀, hmin⟩ := hYc.exists_isMinOn hY
    (f := fun y => ∑ k, y k * powVec r a k) (by fun_prop)
  have hm : 0 < ∑ k, y₀ k * powVec r a k := by
    refine pos_of_nonneg ha ?_ (fun s hs => hy₀.2 _ (hu s hs)) fun s hs => hy₀.2 _ (hv s hs)
    intro h
    have := hy₀.1
    simp [h] at this
  have hcont : ContinuousAt (fun s => ∑ k, |powVec r s k - powVec r a k|) a := by
    have := continuous_powVec r
    fun_prop
  have hev : ∀ᶠ s in 𝓝 a, ∑ k, |powVec r s k - powVec r a k| < ∑ k, y₀ k * powVec r a k :=
    hcont.eventually_lt continuousAt_const (by simpa using hm)
  filter_upwards [hev] with s hs
  by_contra h
  obtain ⟨y, hy, hneg⟩ := hsep _ h
  have h1 : ∑ k, y₀ k * powVec r a k ≤ ∑ k, y k * powVec r a k := hmin hy
  have h2 : ∑ k, y k * powVec r a k - ∑ k, y k * powVec r s k ≤
      ∑ k, |powVec r s k - powVec r a k| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hyk : |y k| ≤ 1 := by rw [← hy.1]; exact norm_le_pi_norm y k
    calc y k * powVec r a k - y k * powVec r s k = y k * (powVec r a k - powVec r s k) := by ring
      _ ≤ |y k| * |powVec r a k - powVec r s k| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ 1 * |powVec r a k - powVec r s k| :=
        mul_le_mul_of_nonneg_right hyk (abs_nonneg _)
      _ = |powVec r s k - powVec r a k| := by rw [one_mul, abs_sub_comm]
  linarith

end CopositiveHierarchy

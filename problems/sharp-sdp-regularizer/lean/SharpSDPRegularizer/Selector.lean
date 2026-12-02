import SharpSDPRegularizer.Optimization
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The semidefinite regularizer and its local error

The two positive-semidefinite inequalities are stated as nonnegativity of their
quadratic forms. The sign of the auxiliary coordinate in the second form can be
reversed without changing feasibility.
-/

namespace SharpSDPRegularizer

open Set

section

variable {H E F Z : Type*}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The first matrix inequality, together with the signs of the weights. -/
def Dominates (P : H →L[ℝ] E) (L : H →L[ℝ] F) (Q : H →L[ℝ] Z) (c d : ℝ) : Prop :=
  0 ≤ c ∧ 0 ≤ d ∧ ∀ h, ‖Q h‖ ^ 2 ≤ c * ‖P h‖ ^ 2 + d * ‖L h‖ ^ 2

/-- The quadratic form of the second block inequality, on `H × ℝ`. -/
def Block (P : H →L[ℝ] E) (L : H →L[ℝ] F) (y : F) (c d t : ℝ) : Prop :=
  ∀ (h : H) (s : ℝ),
    0 ≤ c * ‖P h‖ ^ 2 + d * ‖L h - s • y‖ ^ 2 + (t - d * ‖y‖ ^ 2) * s ^ 2

/-- The unreduced objective of the SDP, with squared tolerances `R` and `S`. -/
def blockObjective (y : F) (R S c d t : ℝ) : ℝ := c * R + d * S - d * ‖y‖ ^ 2 + t

/-- The smallest feasible scalar is `d ‖y‖²` minus the weighted minimum. -/
theorem block_iff (P : H →L[ℝ] E) (L : H →L[ℝ] F) (y : F) {c d t : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) {x : H}
    (hx : Minimizer (residual P 0) (residual L y) c d x) :
    Block P L y c d t ↔ d * ‖y‖ ^ 2 - minimum (residual P 0) (residual L y) c d ≤ t := by
  rw [minimum_eq_of_minimizer hx]
  constructor
  · intro h
    have h' := h x 1
    simp [weighted, residual] at h' ⊢
    linarith
  · intro h z s
    by_cases hs : s = 0
    · simpa [hs] using add_nonneg (mul_nonneg hc (sq_nonneg ‖P z‖))
        (mul_nonneg hd (sq_nonneg ‖L z‖))
    · let w := s⁻¹ • z
      have hw : s • w = z := by simp [w, smul_smul, hs]
      have he : c * ‖P z‖ ^ 2 + d * ‖L z - s • y‖ ^ 2 =
          s ^ 2 * weighted (residual P 0) (residual L y) c d w := by
        rw [← hw]
        simp only [map_smul]
        rw [← smul_sub]
        simp only [weighted, residual, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [he, mul_comm (t - d * ‖y‖ ^ 2), ← mul_add]
      apply mul_nonneg (sq_nonneg s)
      have hm := hx w
      linarith

/-- Every optimizer of the original two-block SDP minimizes the reduced objective. -/
theorem reduced_optimal [FiniteDimensional ℝ H] (P : H →L[ℝ] E) (L : H →L[ℝ] F)
    (Q : H →L[ℝ] Z) (y : F) {R S c d t : ℝ}
    (hD : Dominates P L Q c d) (hB : Block P L y c d t)
    (hopt : ∀ c' d' t', Dominates P L Q c' d' → Block P L y c' d' t' →
      blockObjective y R S c d t ≤ blockObjective y R S c' d' t') :
    ∀ c' d', Dominates P L Q c' d' →
      objective (residual P 0) (residual L y) R S c d ≤
        objective (residual P 0) (residual L y) R S c' d' := by
  intro c' d' hD'
  obtain ⟨x, hx⟩ := leastSquares_attains P L 0 y hD.1 hD.2.1
  obtain ⟨x', hx'⟩ := leastSquares_attains P L 0 y hD'.1 hD'.2.1
  have hlow := (block_iff P L y hD.1 hD.2.1 hx).mp hB
  let t' := d' * ‖y‖ ^ 2 - minimum (residual P 0) (residual L y) c' d'
  have ht' : Block P L y c' d' t' := (block_iff P L y hD'.1 hD'.2.1 hx').mpr le_rfl
  have ho := hopt c' d' t' hD' ht'
  dsimp [blockObjective, t'] at ho
  unfold objective
  linarith

private theorem midpoint_residual {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (B : H →L[ℝ] G) (p : G) (x z : H) :
    4 * residual B p ((1 / 2 : ℝ) • (x + z)) + ‖B (x - z)‖ ^ 2 =
      2 * (residual B p x + residual B p z) := by
  have h₁ : B ((1 / 2 : ℝ) • (x + z)) - p =
      (1 / 2 : ℝ) • ((B x - p) + (B z - p)) := by
    simp only [map_smul, map_add, smul_add, smul_sub]
    module
  have h₂ : B (x - z) = (B x - p) - (B z - p) := by simp
  unfold residual
  rw [h₁, h₂, norm_smul, Real.norm_eq_abs, mul_pow]
  have hp := parallelogram_law_with_norm ℝ (B x - p) (B z - p)
  norm_num [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  simp only [← h₂, map_sub] at hp
  linarith

/-- The midpoint identity fixes all positively weighted features at every minimizer. -/
theorem minimizers_same_features (P : H →L[ℝ] E) (L : H →L[ℝ] F) (y : F) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) {x z : H}
    (hx : Minimizer (residual P 0) (residual L y) c d x)
    (hz : Minimizer (residual P 0) (residual L y) c d z) :
    c * ‖P (x - z)‖ ^ 2 = 0 ∧ d * ‖L (x - z)‖ ^ 2 = 0 := by
  let m := (1 / 2 : ℝ) • (x + z)
  have hcost : 4 * weighted (residual P 0) (residual L y) c d m +
      (c * ‖P (x - z)‖ ^ 2 + d * ‖L (x - z)‖ ^ 2) =
      2 * (weighted (residual P 0) (residual L y) c d x +
        weighted (residual P 0) (residual L y) c d z) := by
    unfold weighted
    dsimp only [m]
    linear_combination c * midpoint_residual P 0 x z + d * midpoint_residual L y x z
  have hnonP := mul_nonneg hc (sq_nonneg ‖P (x - z)‖)
  have hnonL := mul_nonneg hd (sq_nonneg ‖L (x - z)‖)
  constructor <;> linarith [hx m, hz x]

/-- Domination makes the target independent of the chosen weighted minimizer. -/
theorem minimizers_same_target (P : H →L[ℝ] E) (L : H →L[ℝ] F) (Q : H →L[ℝ] Z)
    (y : F) {c d : ℝ} (hD : Dominates P L Q c d) {x z : H}
    (hx : Minimizer (residual P 0) (residual L y) c d x)
    (hz : Minimizer (residual P 0) (residual L y) c d z) : Q x = Q z := by
  have h := hD.2.2 (x - z)
  rw [(minimizers_same_features P L y hD.1 hD.2.1 hx hz).1,
    (minimizers_same_features P L y hD.1 hD.2.1 hx hz).2, add_zero] at h
  have hzero : ‖Q (x - z)‖ = 0 := by nlinarith [norm_nonneg (Q (x - z))]
  simpa [map_sub, sub_eq_zero] using (norm_eq_zero.mp hzero)

/-- Jointly feasible states at the fixed report. -/
def Fiber (P : H →L[ℝ] E) (L : H →L[ℝ] F) (y : F) (R S : ℝ) : Set H :=
  {x | residual P 0 x ≤ R ∧ residual L y x ≤ S}

/-- Every attained weight optimum has a feasible representative with the same target
as every weighted minimizer. -/
theorem feasible_target [FiniteDimensional ℝ H] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (P : H →L[ℝ] E) (L : H →L[ℝ] F) (Q : H →L[ℝ] Z) (y : F)
    (hinj : Function.Injective (P.prod L)) {R S c d : ℝ}
    (hD : Dominates P L Q c d) (hF : (Fiber P L y R S).Nonempty)
    (hopt : ∀ c' d', Dominates P L Q c' d' →
      objective (residual P 0) (residual L y) R S c d ≤
        objective (residual P 0) (residual L y) R S c' d')
    {x : H} (hx : Minimizer (residual P 0) (residual L y) c d x) :
    ∃ z ∈ Fiber P L y R S, Q z = Q x := by
  let a := residual P 0
  let b := residual L y
  have hc := hD.1
  have hd := hD.2.1
  have hR : 0 ≤ R := hF.elim fun z hz => (residual_nonneg P 0 z).trans hz.1
  have hS : 0 ≤ S := hF.elim fun z hz => (residual_nonneg L y z).trans hz.2
  have increase₁ (s : ℝ) (hs : 0 < s) : Dominates P L Q (c + s) d := by
    refine ⟨add_nonneg hc hs.le, hd, fun h => ?_⟩
    nlinarith [hD.2.2 h, mul_nonneg hs.le (sq_nonneg ‖P h‖)]
  have increase₂ (s : ℝ) (hs : 0 < s) : Dominates P L Q c (d + s) := by
    refine ⟨hc, add_nonneg hd hs.le, fun h => ?_⟩
    nlinarith [hD.2.2 h, mul_nonneg hs.le (sq_nonneg ‖L h‖)]
  have first (hd' : 0 < d) : ∃ z, Minimizer a b c d z ∧ a z ≤ R :=
    residual_at_optimum (continuous_residual P 0) (continuous_residual L y)
      (residual_nonneg P 0) (residual_nonneg L y) (compact_residual_pair P L 0 y hinj)
      hc hd' hR (fun s hs => leastSquares_attains P L 0 y (increase₁ s hs).1 hd)
      (fun s hs => hopt (c + s) d (increase₁ s hs))
  have second (hc' : 0 < c) : ∃ z, Minimizer a b c d z ∧ b z ≤ S := by
    have hcompact (u v : ℝ) : IsCompact {z : H | b z ≤ u ∧ a z ≤ v} := by
      simpa only [and_comm] using compact_residual_pair P L 0 y hinj v u
    obtain ⟨z, hz, hzS⟩ := residual_at_optimum (continuous_residual L y) (continuous_residual P 0)
      (residual_nonneg L y) (residual_nonneg P 0) hcompact hd hc' hS
      (fun s hs => by
        obtain ⟨w, hw⟩ := leastSquares_attains P L 0 y hc (increase₂ s hs).2.1
        exact ⟨w, fun v => by simpa only [weighted, add_comm] using hw v⟩)
      (fun s hs => by
        rw [← swap_objective a b R S c d, ← swap_objective a b R S c (d + s)]
        exact hopt c (d + s) (increase₂ s hs))
    exact ⟨z, fun v => by simpa only [weighted, add_comm] using hz v, hzS⟩
  have first_invariant (hc' : 0 < c) {z w : H}
      (hz : Minimizer a b c d z) (hw : Minimizer a b c d w) : a z = a w := by
    have he := (minimizers_same_features P L y hc hd hz hw).1
    have hz' : P z = P w := by
      have hsq : ‖P (z - w)‖ ^ 2 = 0 := (mul_eq_zero.mp he).resolve_left hc'.ne'
      have hn : ‖P (z - w)‖ = 0 := by nlinarith
      simpa [map_sub, sub_eq_zero] using norm_eq_zero.mp hn
    simp [a, residual, hz']
  have second_invariant (hd' : 0 < d) {z w : H}
      (hz : Minimizer a b c d z) (hw : Minimizer a b c d w) : b z = b w := by
    have he := (minimizers_same_features P L y hc hd hz hw).2
    have hz' : L z = L w := by
      have hsq : ‖L (z - w)‖ ^ 2 = 0 := (mul_eq_zero.mp he).resolve_left hd'.ne'
      have hn : ‖L (z - w)‖ = 0 := by nlinarith
      simpa [map_sub, sub_eq_zero] using norm_eq_zero.mp hn
    simp [b, residual, hz']
  rcases hc.eq_or_lt with hc₀ | hcPos <;> rcases hd.eq_or_lt with hd₀ | hdPos
  · obtain ⟨z, hz⟩ := hF
    have hzmin : Minimizer a b c d z := by
      intro w
      simp [weighted, ← hc₀, ← hd₀]
    exact ⟨z, hz, minimizers_same_target P L Q y hD hzmin hx⟩
  · obtain ⟨z, hz, hzR⟩ := first hdPos
    have hz' : Minimizer a b c (d + 1) z := by
      intro w
      have hw := hz w
      simp only [weighted, ← hc₀, zero_mul, zero_add] at hw ⊢
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ hdPos).mp hw) (by positivity)
    have h := hopt c (d + 1) (increase₂ 1 zero_lt_one)
    rw [objective, objective, minimum_eq_of_minimizer hz, minimum_eq_of_minimizer hz'] at h
    have hzS : b z ≤ S := by unfold weighted at h; nlinarith
    exact ⟨z, ⟨hzR, hzS⟩, minimizers_same_target P L Q y hD hz hx⟩
  · obtain ⟨z, hz, hzS⟩ := second hcPos
    have hz' : Minimizer a b (c + 1) d z := by
      intro w
      have hw := hz w
      simp only [weighted, ← hd₀, zero_mul, add_zero] at hw ⊢
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ hcPos).mp hw) (by positivity)
    have h := hopt (c + 1) d (increase₁ 1 zero_lt_one)
    rw [objective, objective, minimum_eq_of_minimizer hz, minimum_eq_of_minimizer hz'] at h
    have hzR : a z ≤ R := by unfold weighted at h; nlinarith
    exact ⟨z, ⟨hzR, hzS⟩, minimizers_same_target P L Q y hD hz hx⟩
  · obtain ⟨z, hz, hzR⟩ := first hdPos
    obtain ⟨w, hw, hwS⟩ := second hcPos
    exact ⟨x, ⟨(first_invariant hcPos hx hz).trans_le hzR,
      (second_invariant hdPos hx hw).trans_le hwS⟩, rfl⟩

end

end SharpSDPRegularizer

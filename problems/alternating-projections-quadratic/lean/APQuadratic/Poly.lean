import Mathlib

/-!
# Convex functions that are polynomials on lines

`IsCP d f`: the function `f` on a finite-dimensional inner product space is convex, continuously
differentiable and a polynomial of degree at most `d` on every line. The main fact is
`exists_zero_subspace`: the zeros of a nonnegative function of this kind with a zero `s` form a
translate of a subspace, and on bounded sets the distance to it is at most `C F ^ (1 / d)`.
-/

set_option autoImplicit false

namespace APQuadratic

open Finset Filter
open scoped InnerProductSpace Topology Polynomial

/-- A convex function that is a polynomial of degree at most `d` on every line. -/
def IsCP {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (d : ℕ) (f : U → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ ContDiff ℝ 1 f ∧
    ∀ u v : U, ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t : ℝ, f (u + t • v) = p.eval t

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {d : ℕ}

theorem IsCP.le_combo {f : U → ℝ} (hf : IsCP d f) (x y : U) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : f (a • x + b • y) ≤ a * f x + b * f y :=
  hf.1.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

theorem IsCP.hasFDerivAt {f : U → ℝ} (hf : IsCP d f) (s : U) :
    HasFDerivAt f (fderiv ℝ f s) s :=
  ((hf.2.1.differentiable one_ne_zero) s).hasFDerivAt

/-- The gradient inequality. -/
theorem IsCP.add_le {f : U → ℝ} (hf : IsCP d f) (s h : U) :
    f s + fderiv ℝ f s h ≤ f (s + h) := by
  set g : ℝ → ℝ := fun t => f (s + t • h) with hg
  have hconv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h1 := hf.le_combo (s + x • h) (s + y • h) ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    have e : a • (s + x • h) + (1 - a) • (s + y • h) = s + (a • x + (1 - a) • y) • h := by
      simp only [smul_eq_mul]
      module
    rw [e] at h1
    exact h1
  have hder : HasDerivAt g (fderiv ℝ f s h) 0 := (hf.hasFDerivAt s).hasLineDerivAt h
  have h1 := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) one_pos hder
  rw [slope_def_field, sub_zero, div_one] at h1
  have e0 : g 0 = f s := by rw [hg]; simp
  have e1 : g 1 = f (s + h) := by rw [hg]; simp
  rw [e0, e1] at h1
  linarith

/-- Restriction to a translate of a subspace. -/
theorem IsCP.restrict {f : U → ℝ} (hf : IsCP d f) (s : U) (K : Submodule ℝ U) :
    IsCP d fun k : K => f (s + k) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, ?_, fun u v => ?_⟩
  · have h := hf.le_combo (s + (x : U)) (s + (y : U)) ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    have e : a • (s + (x : U)) + (1 - a) • (s + (y : U)) =
        s + ((a • x + (1 - a) • y : K) : U) := by
      push_cast
      module
    rw [e] at h
    exact h
  · exact hf.2.1.comp (contDiff_const.add K.subtypeL.contDiff)
  · obtain ⟨p, hp, h⟩ := hf.2.2 (s + (u : U)) (v : U)
    refine ⟨p, hp, fun t => ?_⟩
    have e : s + ((u + t • v : K) : U) = s + (u : U) + t • (v : U) := by
      push_cast
      rw [add_assoc]
    rw [← h, ← e]

/-- Nonnegative combinations. -/
theorem IsCP.sum {ι : Type*} (J : Finset ι) (f : ι → U → ℝ) (c : ι → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hf : ∀ j ∈ J, IsCP d (f j)) : IsCP d fun u => ∑ j ∈ J, c j * f j u := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, ?_, fun u v => ?_⟩
  · simp only [smul_eq_mul, mul_sum]
    rw [← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have h := mul_le_mul_of_nonneg_left ((hf j hj).le_combo x y ha hb hab) (hc j)
    linarith
  · exact ContDiff.sum fun j hj => contDiff_const.mul (hf j hj).2.1
  · choose! p hp h using fun j (hj : j ∈ J) => (hf j hj).2.2 u v
    refine ⟨∑ j ∈ J, Polynomial.C (c j) * p j, ?_, fun t => ?_⟩
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
        (Polynomial.natDegree_C_mul_le _ _).trans (hp j hj)
    · rw [Polynomial.eval_finsetSum]
      refine sum_congr rfl fun j hj => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, h j hj]

/-- Lipschitz bound on balls. -/
theorem IsCP.lipschitz [FiniteDimensional ℝ U] {f : U → ℝ} (hf : IsCP d f) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v, ‖u‖ ≤ R → ‖v‖ ≤ R → f u ≤ f v + L * ‖u - v‖ := by
  have hcont : Continuous (fderiv ℝ f) := hf.2.1.continuous_fderiv one_ne_zero
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : U) R).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max L 0, le_max_right _ _, fun u v hu hv => ?_⟩
  have h := (convex_closedBall (0 : U) R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (fun x _ => (hf.2.1.differentiable one_ne_zero) x) hL (mem_closedBall_zero_iff.2 hv)
    (mem_closedBall_zero_iff.2 hu)
  have h1 : f u - f v ≤ L * ‖u - v‖ := (le_abs_self _).trans h
  have h2 : L * ‖u - v‖ ≤ max L 0 * ‖u - v‖ := by
    gcongr
    exact le_max_left _ _
  linarith

/-- A common Lipschitz constant for finitely many functions. -/
theorem exists_lipschitz [FiniteDimensional ℝ U] {ι : Type*} (J : Finset ι) (f : ι → U → ℝ)
    (hf : ∀ j ∈ J, IsCP d (f j)) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j ∈ J, ∀ u v, ‖u‖ ≤ R → ‖v‖ ≤ R → f j u ≤ f j v + L * ‖u - v‖ := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun j hj => absurd hj (notMem_empty j)⟩
  | insert j J hj ih =>
    obtain ⟨L, hL, h⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    obtain ⟨L', hL', h'⟩ := (hf j (mem_insert_self j J)).lipschitz R
    refine ⟨L + L', by positivity, fun i hi u v hu hv => ?_⟩
    have hn := norm_nonneg (u - v)
    rcases mem_insert.1 hi with rfl | hi
    · have := h' u v hu hv
      nlinarith
    · have := h i hi u v hu hv
      nlinarith

/-- A convex polynomial on lines has even degree on lines, or degree one. -/
theorem IsCP.even (hd : 2 ≤ d) {f : U → ℝ} (hf : IsCP d f) : IsCP (2 * (d / 2)) f := by
  refine ⟨hf.1, hf.2.1, fun u v => ?_⟩
  obtain ⟨p, hp, h⟩ := hf.2.2 u v
  refine ⟨p, ?_, h⟩
  by_contra hcon
  push Not at hcon
  have hodd : p.natDegree = 2 * (d / 2) + 1 := by omega
  have h3 : 3 ≤ p.natDegree := by omega
  set l := fderiv ℝ f u v with hl
  set w : ℝ[X] := Polynomial.C l * Polynomial.X + Polynomial.C (f u) with hw
  have hwd : w.natDegree ≤ 1 := Polynomial.natDegree_linear_le
  set q := p - w with hq
  have hqd : q.natDegree = p.natDegree := by
    rw [hq]
    exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)
  have hqpos : ∀ t, 0 ≤ q.eval t := by
    intro t
    have h1 := hf.add_le u (t • v)
    rw [map_smul, smul_eq_mul, h, ← hl] at h1
    simp only [hq, hw, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    linarith
  have hno : ∀ r : ℝ[X], 0 < r.natDegree → r.leadingCoeff ≤ 0 → ∃ t, r.eval t < 0 := by
    intro r hr hlead
    have h1 := r.tendsto_atBot_of_leadingCoeff_nonpos (Polynomial.natDegree_pos_iff_degree_pos.1 hr)
      hlead
    exact (h1.eventually (eventually_lt_atBot 0)).exists
  rcases le_total q.leadingCoeff 0 with hle | hle
  · obtain ⟨t, ht⟩ := hno q (by omega) hle
    exact absurd (hqpos t) (not_le.2 ht)
  · have hX : (-Polynomial.X : ℝ[X]).natDegree = 1 := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
    have hrd : (q.comp (-Polynomial.X)).natDegree = q.natDegree := by
      rw [Polynomial.natDegree_comp, hX, mul_one]
    have hrl : (q.comp (-Polynomial.X)).leadingCoeff ≤ 0 := by
      rw [Polynomial.leadingCoeff_comp (by rw [hX]; exact one_ne_zero), Polynomial.leadingCoeff_neg,
        Polynomial.leadingCoeff_X, Odd.neg_one_pow ⟨d / 2, by omega⟩]
      linarith
    obtain ⟨t, ht⟩ := hno _ (by omega) hrl
    rw [Polynomial.eval_comp] at ht
    exact absurd (hqpos _) (not_le.2 ht)

/-- A polynomial of degree at most `d` that is bounded by `M` on `[0, t]`, `t ≤ 1`, is at most
`(d + 1) d ^ d M t ^ (-d)` at `1`. -/
theorem poly_growth (hd : 1 ≤ d) {p : ℝ[X]} (hp : p.natDegree ≤ d) {t M : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (hM : ∀ x, 0 ≤ x → x ≤ t → |p.eval x| ≤ M) :
    |p.eval 1| * t ^ d ≤ (d + 1) * d ^ d * M := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set v : ℕ → ℝ := fun i => t * i / d with hv
  have hdiff : ∀ i j : ℕ, v i - v j = t / d * ((i : ℝ) - j) := fun i j => by
    simp only [hv]; ring
  have hinj : Set.InjOn v (range (d + 1) : Finset ℕ) := by
    intro i _ j _ h
    have h1 := hdiff i j
    rw [h, sub_self] at h1
    have h2 : t / d ≠ 0 := by positivity
    have h3 : (i : ℝ) - j = 0 := (mul_eq_zero.1 h1.symm).resolve_left h2
    exact_mod_cast sub_eq_zero.1 h3
  have hdeg : p.degree < #(range (d + 1)) := by
    rw [card_range]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  have hvmem : ∀ i ∈ range (d + 1), 0 ≤ v i ∧ v i ≤ t := by
    intro i hi
    have hi' : (i : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi)
    refine ⟨by simp only [hv]; positivity, ?_⟩
    simp only [hv]
    rw [div_le_iff₀ hd0]
    gcongr
  have heval : p.eval 1 = ∑ i ∈ range (d + 1), p.eval (v i) *
      ∏ j ∈ (range (d + 1)).erase i, ((v i - v j)⁻¹ * (1 - v j)) := by
    conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg, Lagrange.interpolate_apply]
    rw [Polynomial.eval_finsetSum]
    refine sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    simp [Lagrange.basisDivisor]
  have hprod : ∀ i ∈ range (d + 1),
      |∏ j ∈ (range (d + 1)).erase i, ((v i - v j)⁻¹ * (1 - v j))| ≤ (d / t) ^ d := by
    intro i hi
    rw [abs_prod]
    have h1 : ∀ j ∈ (range (d + 1)).erase i, |(v i - v j)⁻¹ * (1 - v j)| ≤ d / t := by
      intro j hj
      obtain ⟨hne, hj'⟩ := mem_erase.1 hj
      obtain ⟨h2, h3⟩ := hvmem j hj'
      have h4 : |1 - v j| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h5 : 1 ≤ |(i : ℝ) - j| := by
        have h6 : (i : ℤ) - j ≠ 0 := by omega
        have h7 := Int.one_le_abs h6
        exact_mod_cast h7
      have h6 : |v i - v j| = t / d * |(i : ℝ) - j| := by
        rw [hdiff, abs_mul, abs_of_pos (by positivity)]
      rw [abs_mul, abs_inv, h6]
      have h7 : t / d ≤ t / d * |(i : ℝ) - j| := le_mul_of_one_le_right (by positivity) h5
      have h8 : (t / d * |(i : ℝ) - j|)⁻¹ ≤ (t / d)⁻¹ := by gcongr
      calc (t / d * |(i : ℝ) - j|)⁻¹ * |1 - v j| ≤ (t / d)⁻¹ * 1 := by gcongr
        _ = d / t := by rw [mul_one, inv_div]
    have h2 := prod_le_prod (fun j _ => abs_nonneg ((v i - v j)⁻¹ * (1 - v j))) h1
    rw [prod_const, card_erase_of_mem hi, card_range, Nat.add_sub_cancel] at h2
    exact h2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl ht.le)
  have hsum : |p.eval 1| ≤ (d + 1) * (M * (d / t) ^ d) := by
    rw [heval]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i ∈ range (d + 1), |p.eval (v i) *
        ∏ j ∈ (range (d + 1)).erase i, ((v i - v j)⁻¹ * (1 - v j))| ≤ M * (d / t) ^ d := by
      intro i hi
      rw [abs_mul]
      have h2 := hM _ (hvmem i hi).1 (hvmem i hi).2
      have h3 := hprod i hi
      gcongr
    have h2 := sum_le_sum h1
    rw [sum_const, card_range, nsmul_eq_mul] at h2
    push_cast at h2
    exact h2
  calc |p.eval 1| * t ^ d ≤ (d + 1) * (M * (d / t) ^ d) * t ^ d := by gcongr
    _ = (d + 1) * d ^ d * M := by
      rw [div_pow]
      field_simp

/-- **The zeros of a nonnegative function.** -/
theorem exists_zero_subspace [FiniteDimensional ℝ U] (hd : 1 ≤ d) {F : U → ℝ} (hF : IsCP d F)
    (h0 : ∀ u, 0 ≤ F u) {s : U} (hs : F s = 0) (hne : ∃ u, F u ≠ 0) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : Submodule ℝ U, K ≠ ⊤ ∧ (∀ h, F (s + h) = 0 → h ∈ K) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h, ‖h‖ ≤ R → ∃ k ∈ K, ‖h - k‖ ≤ C * F (s + h) ^ ((1 : ℝ) / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  -- zeros on a line
  have hline : ∀ h, F (s + h) = 0 → ∀ t : ℝ, F (s + t • h) = 0 := by
    intro h hh t
    obtain ⟨p, -, hp⟩ := hF.2.2 s h
    have hz : p = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot p
        ((Set.Icc_infinite (zero_lt_one' ℝ)).mono fun x hx => ?_)
      change p.eval x = 0
      rw [← hp]
      refine le_antisymm ?_ (h0 _)
      have h1 := hF.le_combo s (s + h) (a := 1 - x) (b := x) (by linarith [hx.2]) hx.1 (by ring)
      have e : (1 - x) • s + x • (s + h) = s + x • h := by module
      rw [e, hs, hh, mul_zero, mul_zero, add_zero] at h1
      exact h1
    rw [hp, hz, Polynomial.eval_zero]
  have hadd : ∀ h k, F (s + h) = 0 → F (s + k) = 0 → F (s + (h + k)) = 0 := by
    intro h k hh hk
    refine le_antisymm ?_ (h0 _)
    have h1 := hF.le_combo (s + (2 : ℝ) • h) (s + (2 : ℝ) • k) (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have e : (1 / 2 : ℝ) • (s + (2 : ℝ) • h) + (1 / 2 : ℝ) • (s + (2 : ℝ) • k) = s + (h + k) := by
      module
    rw [e, hline h hh, hline k hk, mul_zero, add_zero] at h1
    exact h1
  set K : Submodule ℝ U :=
    { carrier := {h | F (s + h) = 0}
      add_mem' := fun {h k} hh hk => hadd h k hh hk
      zero_mem' := by
        change F (s + 0) = 0
        rw [add_zero, hs]
      smul_mem' := fun t h hh => hline h hh t } with hK
  have hmem : ∀ h, h ∈ K ↔ F (s + h) = 0 := fun h => Iff.rfl
  have htop : K ≠ ⊤ := by
    intro h
    obtain ⟨u, hu⟩ := hne
    have h1 : u - s ∈ K := by rw [h]; exact Submodule.mem_top
    rw [hmem, add_sub_cancel] at h1
    exact hu h1
  -- constancy along the subspace
  have htrans : ∀ k ∈ K, ∀ w, F (s + w) ≤ F (s + (k + w)) := by
    intro k hk w
    set B := 1 / 2 * F (s + (2 : ℝ) • w) with hB
    have hB0 : 0 ≤ B := by have := h0 (s + (2 : ℝ) • w); positivity
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set t := B / ε + 1 with ht
    have ht1 : 1 ≤ t := by
      have : 0 ≤ B / ε := by positivity
      linarith
    have ht0 : 0 < t := by linarith
    have h1 : F (s + (w + (1 - t) • k)) ≤ B := by
      have h2 := hF.le_combo (s + (2 : ℝ) • w) (s + (2 * (1 - t)) • k) (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
      have e : (1 / 2 : ℝ) • (s + (2 : ℝ) • w) + (1 / 2 : ℝ) • (s + (2 * (1 - t)) • k) =
          s + (w + (1 - t) • k) := by module
      rw [e, hline k ((hmem k).1 hk), mul_zero, add_zero] at h2
      exact h2
    have h2 := hF.le_combo (s + (k + w)) (s + (w + (1 - t) • k)) (a := 1 - 1 / t) (b := 1 / t)
      (by rw [sub_nonneg, div_le_one ht0]; exact ht1) (by positivity) (by ring)
    have e : (1 - 1 / t) • (s + (k + w)) + (1 / t) • (s + (w + (1 - t) • k)) = s + w := by
      match_scalars <;> field_simp <;> ring
    rw [e] at h2
    have h3 : 1 / t * F (s + (w + (1 - t) • k)) ≤ ε := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ ht0]
      have h4 : ε * t = B + ε := by rw [ht]; field_simp
      linarith
    have h4 : (1 - 1 / t) * F (s + (k + w)) ≤ F (s + (k + w)) := by
      have h5 : 0 ≤ 1 / t * F (s + (k + w)) := mul_nonneg (by positivity) (h0 _)
      linarith
    linarith
  refine ⟨K, htop, fun h hh => (hmem h).2 hh, ?_⟩
  -- the minimum on a sphere
  set R₁ := R + 1 with hR₁
  have hR₁0 : 0 < R₁ := by linarith
  set S : Set U := Metric.sphere 0 R₁ ∩ (Kᗮ : Set U) with hS
  have hcomp : IsCompact S := (isCompact_sphere 0 R₁).inter_right K.isClosed_orthogonal
  have hcont : Continuous fun x : U => F (s + x) :=
    hF.2.1.continuous.comp (continuous_const.add continuous_id)
  obtain ⟨μ, hμ, hmin⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ S, μ ≤ F (s + x) := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact absurd hx (Set.notMem_empty x)⟩
    · obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
      refine ⟨F (s + x), ?_, fun y hy => hmin hy⟩
      rcases (h0 (s + x)).lt_or_eq with h | h
      · exact h
      · exfalso
        have h1 : x ∈ K := (hmem x).2 h.symm
        have h2 : ⟪x, x⟫_ℝ = 0 := hx.2 x h1
        have h3 : ‖x‖ = R₁ := mem_sphere_zero_iff_norm.1 hx.1
        rw [real_inner_self_eq_norm_sq, h3] at h2
        have : 0 < R₁ ^ 2 := by positivity
        linarith
  set c : ℝ := (d + 1) * d ^ d with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨R₁ * (c / μ) ^ ((1 : ℝ) / d), by positivity, fun h hh => ?_⟩
  set k := K.starProjection h with hk
  have hkK : k ∈ K := K.starProjection_apply_mem h
  set w := h - k with hw
  have hwK : w ∈ Kᗮ := by
    rw [hw, hk]
    exact K.sub_starProjection_mem_orthogonal h
  refine ⟨k, hkK, ?_⟩
  change ‖w‖ ≤ _
  have hFw : F (s + w) ≤ F (s + h) := by
    have h1 := htrans k hkK w
    have e : k + w = h := by rw [hw]; abel
    rwa [e] at h1
  rcases eq_or_ne w 0 with hw0 | hw0
  · rw [hw0, norm_zero]
    have := Real.rpow_nonneg (h0 (s + h)) ((1 : ℝ) / d)
    positivity
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hwh : ‖w‖ ≤ R₁ := by
    have h1 : ‖h‖ ^ 2 = ‖k‖ ^ 2 + ‖w‖ ^ 2 := by
      have e : h = k + w := by rw [hw]; abel
      have h2 : ⟪k, w⟫_ℝ = 0 := hwK k hkK
      conv_lhs => rw [e, norm_add_sq_real, h2]
      ring
    have h2 : ‖w‖ ≤ ‖h‖ := by
      refine (pow_le_pow_iff_left₀ hn.le (norm_nonneg h) two_ne_zero).1 ?_
      nlinarith [sq_nonneg ‖k‖]
    linarith
  set t := ‖w‖ / R₁ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hR₁0]; exact hwh
  set w₀ := (R₁ / ‖w‖) • w with hw₀
  have hw₀S : w₀ ∈ S := by
    refine ⟨?_, Kᗮ.smul_mem _ hwK⟩
    rw [mem_sphere_zero_iff_norm, hw₀, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have htw : t • w₀ = w := by
    rw [hw₀, smul_smul, ht]
    have : ‖w‖ / R₁ * (R₁ / ‖w‖) = 1 := by field_simp
    rw [this, one_smul]
  obtain ⟨p, hp, hpe⟩ := hF.2.2 s w₀
  have hM : ∀ x, 0 ≤ x → x ≤ t → |p.eval x| ≤ F (s + w) := by
    intro x hx hxt
    rw [← hpe, abs_of_nonneg (h0 _)]
    have h1 := hF.le_combo s (s + w) (a := 1 - x / t) (b := x / t)
      (by rw [sub_nonneg, div_le_one ht0]; exact hxt) (by positivity) (by ring)
    have e : (1 - x / t) • s + (x / t) • (s + w) = s + x • w₀ := by
      rw [← htw, smul_add, smul_smul, div_mul_cancel₀ _ ht0.ne']
      module
    rw [e, hs, mul_zero, zero_add] at h1
    refine h1.trans ?_
    exact mul_le_of_le_one_left (h0 _) (by rw [div_le_one ht0]; exact hxt)
  have hgrow := poly_growth hd hp ht0 ht1 hM
  have h1 : p.eval 1 = F (s + w₀) := by
    have := hpe 1
    rw [one_smul] at this
    exact this.symm
  rw [h1, abs_of_nonneg (h0 _), ← hc] at hgrow
  have h2 : t ^ d ≤ c / μ * F (s + h) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    calc t ^ d * μ ≤ t ^ d * F (s + w₀) := by gcongr; exact hmin _ hw₀S
      _ = F (s + w₀) * t ^ d := mul_comm _ _
      _ ≤ c * F (s + w) := hgrow
      _ ≤ c * F (s + h) := by gcongr
  have h3 : t ≤ (c / μ * F (s + h)) ^ ((1 : ℝ) / d) := by
    have e : t = (t ^ d) ^ ((1 : ℝ) / d) := by
      rw [one_div, Real.pow_rpow_inv_natCast ht0.le (by omega)]
    rw [e]
    exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have h4 : ‖w‖ = R₁ * t := by rw [ht]; field_simp
  rw [h4, mul_assoc, ← Real.mul_rpow (by positivity) (h0 _)]
  gcongr

end APQuadratic

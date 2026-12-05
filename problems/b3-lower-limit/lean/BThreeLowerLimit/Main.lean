import BThreeLowerLimit.Profile
import BThreeLowerLimit.Far

set_option autoImplicit false

namespace BThreeLowerLimit

open Filter Topology

/-- The left side of the inequality, for `m` near blocks, far blocks up to `K` and the error `s`. -/
noncomputable def leftSide (m K : ℕ) (l u s : ℝ) : ℝ :=
  l ^ 4 * profileSum m ^ 2 / ((m : ℝ) ^ 3 + 1) +
    2 * ((l * m * max (l * ((m : ℝ) ^ 2 * (1 / (m + 1) - 1 / (K + 2))) -
      (u * m * (1 + s) - l * m)) 0) ^ 2 / (((m : ℝ) + 1) ^ 3 + 1 + 3 * (m : ℝ) ^ 3))

/-- The right side of the inequality. -/
noncomputable def rightSide (m K : ℕ) (u s : ℝ) : ℝ :=
  2 * u * m * (1 + s) + 50 * u * m * ((K : ℝ) + 1) ^ 2 * s * (1 + s)

/-- The inequality between the counts, for one scale `q`. -/
theorem one_scale {A : Set ℕ} (hA : IsBThree A) {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u)
    {m K x₀ N : ℕ} (hm : 0 < m) (hmK : m ≤ K)
    (h1 : ∀ k : ℕ, x₀ ≤ k → l * (k : ℝ) ^ (1 / 3 : ℝ) ≤ (sec A k).card)
    (hq : x₀ ≤ N / m ^ 3) (hq1 : 1 ≤ N / m ^ 3)
    (h2 : ((sec A N).card : ℝ) ≤ u * (N : ℝ) ^ (1 / 3 : ℝ)) :
    leftSide m K l u (((N / m ^ 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤
      rightSide m K u (((N / m ^ 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
  set q : ℕ := N / m ^ 3 with hqdef
  set r : ℝ := (q : ℝ) ^ (1 / 3 : ℝ) with hr
  set n : ℕ := (sec A (m ^ 3 * q)).card with hn
  set n' : ℕ := (sec A ((K + 1) ^ 3 * q)).card with hn'
  have hm3 : 0 < m ^ 3 := pow_pos hm 3
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr3 : r ^ 3 = q := cbrt_pow hq0.le
  have hP := profileSum_nonneg m
  have hcast : (n : ℝ) ≤ u * m * (r + 1) := by
    have e1 : (n : ℝ) ≤ (sec A N).card := by
      exact_mod_cast Finset.card_le_card (sec_mono A (Nat.mul_div_le N (m ^ 3)))
    have e2 : (N : ℝ) ≤ (m : ℝ) ^ 3 * (q + 1) := by
      exact_mod_cast (Nat.lt_mul_div_succ N hm3).le
    have e3 : (q : ℝ) + 1 ≤ (r + 1) ^ 3 * 1 := by nlinarith [sq_nonneg r]
    have e4 : ((q : ℝ) + 1) ^ (1 / 3 : ℝ) ≤ r + 1 := by
      refine (Real.rpow_le_rpow (by positivity) e3 (by norm_num)).trans (le_of_eq ?_)
      rw [cbrt_mul (by positivity) zero_le_one, Real.one_rpow, mul_one]
    have e5 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ m * (r + 1) := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg N) e2 (by norm_num)).trans ?_
      rw [cbrt_mul (Nat.cast_nonneg m) (by positivity)]
      exact mul_le_mul_of_nonneg_left e4 (Nat.cast_nonneg m)
    calc (n : ℝ) ≤ u * (N : ℝ) ^ (1 / 3 : ℝ) := e1.trans h2
      _ ≤ u * (m * (r + 1)) := mul_le_mul_of_nonneg_left e5 hu
      _ = u * m * (r + 1) := by ring
  have hcast' : (n' : ℝ) ≤ 5 * (K + 1) * r := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
    have e1 : (n' : ℝ) ^ 3 ≤ 27 * (3 * (((K : ℝ) + 1) ^ 3 * q) + 1) := by
      exact_mod_cast card_pow_le hA ((K + 1) ^ 3 * q)
    have e2 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [K.cast_nonneg (α := ℝ)])
    have e3 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 3 * q := one_le_mul_of_one_le_of_one_le e2 hq1'
    rw [mul_pow, mul_pow, hr3]
    linarith
  set B : ℝ := max (l * ((m : ℝ) ^ 2 * (1 / (m + 1) - 1 / (K + 2))) -
      (u * m * (1 + r⁻¹) - l * m)) 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  set D : ℝ := ((m : ℝ) + 1) ^ 3 + 1 + 3 * (m : ℝ) ^ 3 with hD
  have hD0 : 0 < D := by positivity
  have hrr : r * (1 + r⁻¹) = r + 1 := by field_simp
  have hbup : r * B ≤ max (l * r * ((m : ℝ) ^ 2 * (1 / (m + 1) - 1 / (K + 2))) -
      (n - l * r * m)) 0 := by
    rw [hB, mul_max_of_nonneg _ _ hr0.le, mul_zero]
    refine max_le_max ?_ le_rfl
    have e : r * (l * ((m : ℝ) ^ 2 * (1 / (m + 1) - 1 / (K + 2))) -
        (u * m * (1 + r⁻¹) - l * m)) = l * r * ((m : ℝ) ^ 2 * (1 / (m + 1) - 1 / (K + 2))) -
        (u * m * (r * (1 + r⁻¹)) - l * r * m) := by ring
    rw [e, hrr]
    linarith
  set a : ℝ := ∑ x ∈ Finset.range (m ^ 3 * q + q),
    ((win (pairs A (m ^ 3 * q)) q x).card : ℝ) ^ 2 with ha
  set v : ℝ := ∑ x ∈ Finset.Ico (m ^ 3 * q) (((K + 1) ^ 3 + m ^ 3 + 1) * q),
    ((win (sec A (m ^ 3 * q) ×ˢ (sec A ((K + 1) ^ 3 * q) \ sec A (m ^ 3 * q))) q x).card : ℝ) ^ 2
    with hv
  have hfar := far_lower hl (mul_nonneg hr0.le hB0) hmK hq h1 hbup
  have hnear := near_lower A (m ^ 3 * q) q
  rw [← hr, ← hv, ← hD] at hfar
  rw [← ha] at hnear
  have hav : a + 2 * v ≤ 2 * (n * (q * q)) + 2 * ((n' : ℝ) ^ 2 * n * q) := by
    have hMN : m ^ 3 * q ≤ (K + 1) ^ 3 * q :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 3)
    set X := Finset.range (((K + 1) ^ 3 + m ^ 3 + 1) * q) with hX
    have e : (((K + 1) ^ 3 + m ^ 3 + 1) * q) = (K + 1) ^ 3 * q + m ^ 3 * q + q := by ring
    have e1 := moments_upper hA hMN q X
    have e2 : ∑ x ∈ X, (((win (pairs A (m ^ 3 * q)) q x).card : ℝ) ^ 2 + 2 *
        ((win (sec A (m ^ 3 * q) ×ˢ (sec A ((K + 1) ^ 3 * q) \ sec A (m ^ 3 * q))) q x).card : ℝ)
          ^ 2) ≤ 2 * (n * (q * q)) + 2 * ((n' : ℝ) ^ 2 * n * q) := by exact_mod_cast e1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at e2
    have s1 : a ≤ ∑ x ∈ X, ((win (pairs A (m ^ 3 * q)) q x).card : ℝ) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
      rw [hX, e]
      exact Finset.range_subset_range.2 (by omega)
    have s2 : v ≤ ∑ x ∈ X, ((win (sec A (m ^ 3 * q) ×ˢ
        (sec A ((K + 1) ^ 3 * q) \ sec A (m ^ 3 * q))) q x).card : ℝ) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
      intro x hx
      exact Finset.mem_range.2 (Finset.mem_Ico.1 hx).2
    linarith
  have hlow := pairs_lower hl hq h1 m
  have hsq : (l ^ 2 * r ^ 2 * profileSum m) ^ 2 ≤ ((pairs A (m ^ 3 * q)).card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlow 2
  have hm1 : (0 : ℝ) < (m : ℝ) ^ 3 + 1 := by positivity
  have hAa : l ^ 4 * profileSum m ^ 2 / ((m : ℝ) ^ 3 + 1) * (q * r ^ 4) ≤ a := by
    have e1 : (l ^ 2 * r ^ 2 * profileSum m) ^ 2 * (q : ℝ) ^ 2 ≤
        ((m : ℝ) ^ 3 + 1) * q * a := by
      refine (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans (hnear.trans (le_of_eq ?_))
      push_cast
      ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hm1]
    refine le_of_mul_le_mul_right ?_ hq0
    calc _ = (l ^ 2 * r ^ 2 * profileSum m) ^ 2 * (q : ℝ) ^ 2 := by ring
      _ ≤ _ := e1
      _ = _ := by ring
  have hVv : (l * m * B) ^ 2 / D * (q * r ^ 4) ≤ v := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD0]
    refine le_of_mul_le_mul_right ?_ hq0
    calc _ = (l * r * m * q * (r * B)) ^ 2 := by ring
      _ ≤ _ := hfar
      _ = _ := by ring
  have hbig : 2 * (n * ((q : ℝ) * q)) + 2 * ((n' : ℝ) ^ 2 * n * q) ≤
      2 * (u * m * (r + 1) * (q * q)) +
        2 * ((5 * (K + 1) * r) ^ 2 * (u * m * (r + 1)) * q) := by
    gcongr
  refine le_of_mul_le_mul_right ?_ (mul_pos hq0 (pow_pos hr0 4))
  calc leftSide m K l u r⁻¹ * (q * r ^ 4)
      = l ^ 4 * profileSum m ^ 2 / ((m : ℝ) ^ 3 + 1) * (q * r ^ 4) +
        2 * ((l * m * B) ^ 2 / D * (q * r ^ 4)) := by
        rw [leftSide, ← hB, ← hD]
        ring
    _ ≤ a + 2 * v := by linarith
    _ ≤ _ := hav.trans hbig
    _ = rightSide m K u r⁻¹ * (q * r ^ 4) := by
        rw [rightSide, ← hr3]
        field_simp
        ring

/-- The inequality in the limit of large scales, for a fixed number of blocks. -/
theorem fixed_blocks {A : Set ℕ} (hA : IsBThree A) {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) {m K : ℕ}
    (hm : 0 < m) (hmK : m ≤ K)
    (h1 : ∀ᶠ N : ℕ in atTop, l * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (sec A N).card)
    (h2 : ∃ᶠ N : ℕ in atTop, ((sec A N).card : ℝ) ≤ u * (N : ℝ) ^ (1 / 3 : ℝ)) :
    leftSide m K l u 0 ≤ rightSide m K u 0 := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 h1
  have hdiv : Tendsto (fun N : ℕ => N / m ^ 3) atTop atTop :=
    Nat.tendsto_div_const_atTop (pow_pos hm 3).ne'
  have hs : Tendsto (fun N : ℕ => (((N / m ^ 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ))⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop.comp hdiv)).inv_tendsto_atTop
  have hF : Continuous fun s : ℝ => rightSide m K u s - leftSide m K l u s := by
    unfold rightSide leftSide
    fun_prop
  refine sub_nonneg.1 (ge_of_tendsto_of_frequently ((hF.tendsto 0).comp hs) ?_)
  refine (h2.and_eventually (hdiv.eventually_ge_atTop (max x₀ 1))).mono fun N hN => ?_
  exact sub_nonneg.2 (one_scale hA hl hu hm hmK hx₀ ((le_max_left _ _).trans hN.2)
    ((le_max_right _ _).trans hN.2) hN.1)

/-- The inequality at the lower limit itself, for a fixed number of blocks. -/
theorem at_limit {A : Set ℕ} (hA : IsBThree A) {l : ℝ} (hl : 0 < l)
    (h1 : ∀ c < l, ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (sec A N).card)
    (h2 : ∀ u > l, ∃ᶠ N : ℕ in atTop, ((sec A N).card : ℝ) ≤ u * (N : ℝ) ^ (1 / 3 : ℝ))
    {m K : ℕ} (hm : 0 < m) (hmK : m ≤ K) : leftSide m K l l 0 ≤ rightSide m K l 0 := by
  have hF : Continuous fun ε : ℝ => rightSide m K (l + ε) 0 - leftSide m K (l - ε) (l + ε) 0 := by
    unfold rightSide leftSide
    fun_prop
  have hlim := (hF.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [add_zero, sub_zero] at hlim
  refine sub_nonneg.1 (ge_of_tendsto hlim ?_)
  filter_upwards [Ioo_mem_nhdsGT hl] with ε hε
  exact sub_nonneg.2 (fixed_blocks hA (by linarith [hε.2]) (by linarith [hε.1]) hm hmK
    (h1 _ (by linarith [hε.1])) (h2 _ (by linarith [hε.1])))

/-- The inequality with `m` near blocks and far blocks up to `m ^ 2`, divided by the main term. -/
theorem in_blocks {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 2 ≤ m)
    (h : leftSide m (m ^ 2) l l 0 ≤ rightSide m (m ^ 2) l 0) :
    l ^ 3 * ((area - 1 / m) ^ 2 / (1 + (1 / (m : ℝ)) ^ 3) +
      2 * ((1 / (1 + 1 / (m : ℝ)) - 1 / (m : ℝ) / (1 + 2 * (1 / (m : ℝ)) ^ 2)) ^ 2 /
        ((1 + 1 / (m : ℝ)) ^ 3 + (1 / (m : ℝ)) ^ 3 + 3))) ≤ 2 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hP := area_le m
  have har := area_lower
  have hnn : 0 ≤ (m : ℝ) ^ 2 * area - m := by
    have : (m : ℝ) ^ 2 * (107 / 125) ≤ (m : ℝ) ^ 2 * area := by gcongr
    nlinarith
  have hPP : ((m : ℝ) ^ 2 * area - m) ^ 2 ≤ profileSum m ^ 2 :=
    pow_le_pow_left₀ hnn (by linarith) 2
  have hδ : 0 ≤ (1 : ℝ) / (m + 1) - 1 / ((m ^ 2 : ℕ) + 2) := by
    rw [sub_nonneg]
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hmax : max (l * ((m : ℝ) ^ 2 * (1 / (m + 1) - 1 / ((m ^ 2 : ℕ) + 2))) -
      (l * m * (1 + 0) - l * m)) 0 = l * ((m : ℝ) ^ 2 * (1 / (m + 1) - 1 / ((m ^ 2 : ℕ) + 2))) := by
    have e : l * m * (1 + 0) - l * m = 0 := by ring
    rw [e, sub_zero]
    exact max_eq_left (by positivity)
  rw [leftSide, rightSide, hmax] at h
  have hnear : l ^ 4 * ((m : ℝ) ^ 2 * area - m) ^ 2 / ((m : ℝ) ^ 3 + 1) ≤
      l ^ 4 * profileSum m ^ 2 / ((m : ℝ) ^ 3 + 1) := by gcongr
  have e1 : l * m * (l ^ 3 * ((area - 1 / m) ^ 2 / (1 + (1 / (m : ℝ)) ^ 3))) =
      l ^ 4 * ((m : ℝ) ^ 2 * area - m) ^ 2 / ((m : ℝ) ^ 3 + 1) := by
    field_simp
  have e2 : l * m * (l ^ 3 * (2 * ((1 / (1 + 1 / (m : ℝ)) -
      1 / (m : ℝ) / (1 + 2 * (1 / (m : ℝ)) ^ 2)) ^ 2 /
        ((1 + 1 / (m : ℝ)) ^ 3 + (1 / (m : ℝ)) ^ 3 + 3)))) =
      2 * ((l * m * (l * ((m : ℝ) ^ 2 * (1 / (m + 1) - 1 / ((m ^ 2 : ℕ) + 2))))) ^ 2 /
        (((m : ℝ) + 1) ^ 3 + 1 + 3 * (m : ℝ) ^ 3)) := by
    have f1 : 1 / (1 + 1 / (m : ℝ)) - 1 / (m : ℝ) / (1 + 2 * (1 / (m : ℝ)) ^ 2) =
        m * (1 / (m + 1) - 1 / ((m ^ 2 : ℕ) + 2)) := by
      push_cast
      field_simp
    have f2 : (1 + 1 / (m : ℝ)) ^ 3 + (1 / (m : ℝ)) ^ 3 + 3 =
        (((m : ℝ) + 1) ^ 3 + 1 + 3 * (m : ℝ) ^ 3) / (m : ℝ) ^ 3 := by
      field_simp
    rw [f1, f2]
    generalize (1 : ℝ) / (m + 1) - 1 / ((m ^ 2 : ℕ) + 2) = δ
    field_simp
  refine le_of_mul_le_mul_left ?_ (mul_pos hl hm0)
  rw [mul_add (l ^ 3), mul_add (l * m), e1, e2]
  linarith

/-- The main inequality without the lower limit operator. -/
theorem core {A : Set ℕ} (hA : IsBThree A) {l : ℝ} (hl : 0 < l)
    (h1 : ∀ c < l, ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (sec A N).card)
    (h2 : ∀ u > l, ∃ᶠ N : ℕ in atTop, ((sec A N).card : ℝ) ≤ u * (N : ℝ) ^ (1 / 3 : ℝ)) :
    l ^ 3 * (area ^ 2 + 1 / 2) ≤ 2 := by
  have hz : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hL : ContinuousAt (fun s : ℝ => l ^ 3 * ((area - s) ^ 2 / (1 + s ^ 3) +
      2 * ((1 / (1 + s) - s / (1 + 2 * s ^ 2)) ^ 2 / ((1 + s) ^ 3 + s ^ 3 + 3)))) 0 := by
    fun_prop (disch := norm_num)
  have h := le_of_tendsto (hL.tendsto.comp hz) (b := 2) (eventually_atTop.2 ⟨2, fun m hm =>
    in_blocks hl hm (at_limit hA hl h1 h2 (by omega) (by nlinarith))⟩)
  norm_num at h
  norm_num
  exact h

/-- The counting function of the statement. -/
theorem ncard_eq (A : Set ℕ) (N : ℕ) : (A ∩ Set.Icc 1 N).ncard = (sec A N).card := by
  have e : A ∩ Set.Icc 1 N = (sec A N : Set ℕ) := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, mem_sec]
    tauto
  rw [e, Set.ncard_coe_finset]

/-- The main inequality. -/
theorem main : Statement := by
  intro A hA
  change lowerLimit A ^ 3 * (area ^ 2 + 1 / 2) ≤ 2
  rcases le_or_gt (lowerLimit A) 0 with h | hl
  · have h3 : lowerLimit A ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) h
    nlinarith [sq_nonneg area]
  have hpos : ∀ N : ℕ, 1 ≤ N → (0 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := fun N hN =>
    Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hdef : lowerLimit A = sSup {a : ℝ | ∀ᶠ N : ℕ in atTop,
      a ≤ ((sec A N).card : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)} := by
    simp only [lowerLimit, ncard_eq]
    exact liminf_eq
  set S : Set ℝ := {a : ℝ | ∀ᶠ N : ℕ in atTop,
    a ≤ ((sec A N).card : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)} with hS
  have hne : S.Nonempty := ⟨0, Eventually.of_forall fun N => by positivity⟩
  have hbdd : BddAbove S := by
    by_contra hb
    rw [hdef, Real.sSup_of_not_bddAbove hb] at hl
    exact lt_irrefl _ hl
  refine core hA hl ?_ ?_
  · intro c hc
    rw [hdef] at hc
    obtain ⟨a, ha, hca⟩ := exists_lt_of_lt_csSup hne hc
    filter_upwards [ha, eventually_ge_atTop 1] with N hN hN1
    exact (le_div_iff₀ (hpos N hN1)).1 (hca.le.trans hN)
  · intro u hu
    by_contra hf
    rw [not_frequently] at hf
    have hmem : u ∈ S := by
      filter_upwards [hf, eventually_ge_atTop 1] with N hN hN1
      exact (le_div_iff₀ (hpos N hN1)).2 (not_le.1 hN).le
    have := le_csSup hbdd hmem
    rw [← hdef] at this
    exact absurd hu (not_lt.2 this)

/-- The numerical consequence. -/
theorem main_numeric : StatementNumeric := by
  intro A hA
  have h : lowerLimit A ^ 3 * (area ^ 2 + 1 / 2) ≤ 2 := main A hA
  by_contra hc
  rw [not_le] at hc
  have h1 : (59 / 50 : ℝ) ^ 3 ≤ lowerLimit A ^ 3 := pow_le_pow_left₀ (by norm_num) hc.le 3
  have h2 : (107 / 125 : ℝ) ^ 2 + 1 / 2 ≤ area ^ 2 + 1 / 2 := by
    have := pow_le_pow_left₀ (by norm_num) area_lower 2
    linarith
  have h3 := mul_le_mul h1 h2 (by norm_num) (le_trans (by norm_num) h1)
  norm_num at h3
  linarith

end BThreeLowerLimit

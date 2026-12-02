import PositiveRealizationOrder.Families

/-! # Hankel factorizations and support obstructions -/

open Matrix
open scoped BigOperators

namespace PositiveRealizationOrder

private theorem phase_bounds {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (j : ℕ) :
    |(phase r j).re| ≤ 1 ∧ |(phase r j).im| ≤ 1 := by
  have h : ‖phase r j‖ ≤ 1 := by
    simpa [phase, norm_pow, norm_mul, Real.norm_eq_abs, abs_of_nonneg hr] using
      pow_le_one₀ hr hr₁ (n := j)
  exact ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩

private noncomputable def triangleLeft (x y : ℝ) : Fin 3 → ℝ :=
  ![1 + (x + y) / 2, 1 + (-3 * x + y) / 4, 1 + (x - 3 * y) / 4]

private noncomputable def triangleRight (x y : ℝ) : Fin 3 → ℝ :=
  ![(2 + x + y) / 6, (8 - 5 * x + y) / 24, (8 + x - 5 * y) / 24]

private theorem triangle_factor (x y s t : ℝ) :
    triangleLeft x y ⬝ᵥ triangleRight s t = 1 + (x * s + y * t) / 4 := by
  simp [triangleLeft, triangleRight, dotProduct, Fin.sum_univ_three, cons_val_two]
  ring

theorem cosine_hankel_width_three {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (m n : ℕ) :
    HasNonnegFactor (hankel (cosine r) m n) 3 := by
  refine ⟨fun i k => triangleLeft (phase r i.val).re (phase r i.val).im k,
    fun k j => triangleRight (phase r j.val).re (-(phase r j.val).im) k, ?_, ?_, ?_⟩
  · intro i k
    obtain ⟨hi,hj⟩ := phase_bounds hr hr₁ i.val
    rw [abs_le] at hi hj
    fin_cases k <;> simp [triangleLeft, cons_val_two] <;> linarith
  · intro k j
    obtain ⟨hi,hj⟩ := phase_bounds hr hr₁ j.val
    rw [abs_le] at hi hj
    fin_cases k <;> simp [triangleRight, cons_val_two] <;> linarith
  · ext i j
    change triangleLeft (phase r i.val).re (phase r i.val).im ⬝ᵥ
      triangleRight (phase r j.val).re (-(phase r j.val).im) =
      cosine r (i.val + j.val)
    rw [triangle_factor]
    unfold cosine signal
    have hp : phase r (i.val + j.val) = phase r i.val * phase r j.val := by
      simp [phase, pow_add]
    rw [hp, Complex.mul_re]
    ring

theorem cosine_leading_hankel_width_lower {r : ℝ} (hr : 0 < r) {k : ℕ}
    (hf : HasNonnegFactor (hankel (cosine r) 3 3) k) : 3 ≤ k := by
  obtain ⟨L, R, _, _, hLR⟩ := hf
  have h := Matrix.rank_of_det_ne_zero (cosine_hankel_nonsingular hr)
  rw [← hLR] at h
  simpa [h] using (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

private theorem scale_nonneg_factor {M : ℝ} {H : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, H i j ≤ M) (hf : HasNonnegFactor H 3) :
    ∃ (L : Matrix (Fin 4) (Fin 3) ℝ) (R : Matrix (Fin 3) (Fin 4) ℝ),
      EntryNonneg L ∧ EntryNonneg R ∧ (∀ i k, L i k ≤ 1) ∧
      (∀ k j, R k j ≤ M) ∧ L * R = H := by
  obtain ⟨L,R,hL,hR,hLR⟩ := hf
  have max_col (k : Fin 3) : ∃ i, ∀ j, L j k ≤ L i k := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => L i k)
      Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩
  choose iMax hiMax using max_col
  let d (k : Fin 3) := L (iMax k) k
  let L' : Matrix (Fin 4) (Fin 3) ℝ := fun i k => L i k / d k
  let R' : Matrix (Fin 3) (Fin 4) ℝ := fun k j => d k * R k j
  have hd (k : Fin 3) : 0 ≤ d k := hL (iMax k) k
  refine ⟨L',R', fun i k => div_nonneg (hL i k) (hd k),
    fun k j => mul_nonneg (hd k) (hR k j), ?_, ?_, ?_⟩
  · intro i k
    change L i k / d k ≤ 1
    by_cases h : d k = 0
    · simp [h]
    · exact (div_le_one₀ (lt_of_le_of_ne (hd k) (Ne.symm h))).mpr (hiMax k i)
  · intro k j
    change L (iMax k) k * R k j ≤ M
    have hterm : L (iMax k) k * R k j ≤ (L * R) (iMax k) j := by
      rw [Matrix.mul_apply]
      exact Finset.single_le_sum (fun p _ => mul_nonneg (hL (iMax k) p) (hR p j))
        (Finset.mem_univ k)
    exact hterm.trans (hLR ▸ hM (iMax k) j)
  · ext i j
    rw [← hLR, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    change L i k / d k * (d k * R k j) = L i k * R k j
    by_cases h : d k = 0
    · have hi : L i k = 0 := le_antisymm (h ▸ hiMax k i) (hL i k)
      simp [h,hi]
    · field_simp

/-- A quantitative version of the zero-diagonal support-antichain obstruction. -/
theorem width_three_obstruction {H : Matrix (Fin 4) (Fin 4) ℝ} {M d : ℝ}
    (hM₀ : 0 < M) (hM : ∀ i j, H i j ≤ M) (hdiag : ∀ i, H i i ≤ d)
    (hoff : ∀ i j, i ≠ j → 1 ≤ H i j) (hd : d * M < 1 / 9) :
    ¬ HasNonnegFactor H 3 := by
  intro hf
  obtain ⟨L,R,hL,hR,hL₁,hR₁,hLR⟩ := scale_nonneg_factor hM hf
  let S (i : Fin 4) : Finset (Fin 3) := Finset.univ.filter fun k => 1 / (3 * M) ≤ L i k
  have diff (i j : Fin 4) (hij : i ≠ j) : ¬ S i ⊆ S j := by
    have hlarge : ∃ k, 1 / 3 ≤ L i k * R k j := by
      by_contra! h
      have hsum : (L * R) i j < 1 := by
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        linarith [h 0, h 1, h 2]
      rw [hLR] at hsum
      exact (not_lt_of_ge (hoff i j hij)) hsum
    obtain ⟨k,hk⟩ := hlarge
    have hkL : 1 / (3 * M) ≤ L i k := by
      apply (div_le_iff₀ (by positivity : 0 < 3 * M)).mpr
      have hmul := mul_le_mul_of_nonneg_left (hR₁ k j) (hL i k)
      linarith
    have hkR : 1 / 3 ≤ R k j := by
      have hmul := mul_le_mul_of_nonneg_right (hL₁ i k) (hR k j)
      linarith
    intro hsub
    have hkj : 1 / (3 * M) ≤ L j k := by
      have hkS : k ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkL⟩
      exact (Finset.mem_filter.mp (hsub hkS)).2
    have hterm : L j k * R k j ≤ H j j := by
      rw [← hLR, Matrix.mul_apply]
      exact Finset.single_le_sum (fun p _ => mul_nonneg (hL _ p) (hR p _)) (Finset.mem_univ k)
    have hlow : 1 / (3 * M) * (1 / 3) ≤ L j k * R k j :=
      mul_le_mul hkj hkR (by norm_num) (hL j k)
    have hbound : 1 / (3 * M) * (1 / 3) ≤ d := hlow.trans (hterm.trans (hdiag j))
    have hcancel : 1 / (3 * M) * (1 / 3) * M = 1 / 9 := by
      field_simp [hM₀.ne']
      ring
    have hbad := mul_le_mul_of_nonneg_right hbound hM₀.le
    rw [hcancel] at hbad
    exact (not_le_of_gt hd) hbad
  have hSinj : Function.Injective S := by
    intro i j h
    by_contra hij
    exact diff i j hij (h ▸ Finset.Subset.rfl)
  let sets := Finset.univ.image S
  have hcard : sets.card = 4 := by
    simp [sets, Finset.card_image_of_injective _ hSinj]
  have hsets : IsAntichain (· ⊆ ·) (↑sets : Set (Finset (Fin 3))) := by
    intro U hU V hV hUV hsub
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show U ∈ sets from hU)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (show V ∈ sets from hV)
    exact diff i j (fun e => hUV (congrArg S e)) hsub
  have h := hsets.sperner
  rw [hcard] at h
  norm_num [Nat.choose] at h

private theorem factor_pad_to_three {k : ℕ} (hk : k ≤ 3)
    {H : Matrix (Fin 4) (Fin 4) ℝ} (hf : HasNonnegFactor H k) :
    HasNonnegFactor H 3 := by
  obtain ⟨L, R, hL, hR, hLR⟩ := hf
  let L' : Matrix (Fin 4) (Fin 3) ℝ :=
    fun i j => if hj : j.val < k then L i ⟨j.val, hj⟩ else 0
  let R' : Matrix (Fin 3) (Fin 4) ℝ :=
    fun i j => if hi : i.val < k then R ⟨i.val, hi⟩ j else 0
  refine ⟨L', R', ?_, ?_, ?_⟩
  · intro i j
    by_cases hj : j.val < k
    · simpa [L', hj] using hL i ⟨j.val, hj⟩
    · simp [L', hj]
  · intro i j
    by_cases hi : i.val < k
    · simpa [R', hi] using hR ⟨i.val, hi⟩ j
    · simp [R', hi]
  · ext i j
    rw [← hLR, Matrix.mul_apply, Matrix.mul_apply]
    have hs : ∑ p ∈ Finset.univ.map (Fin.castLEEmb hk), L' i p * R' p j =
        ∑ p, L' i p * R' p j := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      have hnot : ¬p.val < k := by
        intro hp'
        apply hp
        exact Finset.mem_map.mpr ⟨⟨p.val, hp'⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [L', hnot]
    rw [← hs, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro p _
    simp [L', R']

private theorem sine_at_five {r a : ℝ} (hr : r ≠ 0) :
    sine r a 5 = 1 + a * r ^ 2 := by
  have h := signal_rec3 r 1 0 (a / r ^ 3) 2
  change sine r a 5 = sine r a 4 - r ^ 2 * sine r a 3 + r ^ 2 * sine r a 2 at h
  obtain ⟨_, _, h2, h3, h4⟩ := sine_initial (a := a) hr
  rw [h, h2, h3, h4]
  ring

private theorem sine_at_six {r a : ℝ} (hr : r ≠ 0) : sine r a 6 = 1 := by
  have h := signal_rec3 r 1 0 (a / r ^ 3) 3
  change sine r a 6 = sine r a 5 - r ^ 2 * sine r a 4 + r ^ 2 * sine r a 3 at h
  obtain ⟨_, _, _, h3, h4⟩ := sine_initial (a := a) hr
  rw [h, sine_at_five hr, h3, h4]
  ring

private theorem sine_hankel_reversed {r a : ℝ} (hr : r ≠ 0) :
    (fun (i j : Fin 4) => hankel (sine r a) 4 4 i j.rev) =
      !![1 - a, 1, 1 + a / r ^ 2, 1;
         1, 1 - a, 1, 1 + a / r ^ 2;
         1 + a * r ^ 2, 1, 1 - a, 1;
         1, 1 + a * r ^ 2, 1, 1 - a] := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := sine_initial (a := a) hr
  have h5 := sine_at_five (a := a) hr
  have h6 := sine_at_six (a := a) hr
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hankel, Fin.rev, cons_val_two, cons_val_three, h0, h1, h2, h3, h4, h5, h6]

theorem sine_robust_hankel_obstruction {r a : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (ha : 0 < a) (hgap : (1 - a) * (1 + a / r ^ 2) < 1 / 9) :
    ¬ HasNonnegFactor (hankel (sine r a) 4 4) 3 := by
  intro hf
  let H : Matrix (Fin 4) (Fin 4) ℝ := fun i j => hankel (sine r a) 4 4 i j.rev
  have hH : H =
      !![1 - a, 1, 1 + a / r ^ 2, 1;
         1, 1 - a, 1, 1 + a / r ^ 2;
         1 + a * r ^ 2, 1, 1 - a, 1;
         1, 1 + a * r ^ 2, 1, 1 - a] := sine_hankel_reversed hr.ne'
  have hbound : r ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]
  have hrel : a * r ^ 2 ≤ a / r ^ 2 := by
    rw [le_div_iff₀ (by positivity : 0 < r ^ 2)]
    calc
      a * r ^ 2 * r ^ 2 ≤ a * r ^ 2 := by
        exact mul_le_of_le_one_right (by positivity) hbound
      _ ≤ a := mul_le_of_le_one_right ha.le hbound
  have hnonneg : 0 ≤ a / r ^ 2 := by positivity
  have hno : ¬ HasNonnegFactor H 3 := by
    apply width_three_obstruction (M := 1 + a / r ^ 2) (d := 1 - a) (by positivity)
      ?_ ?_ ?_ hgap
    · intro i j
      rw [hH]
      fin_cases i <;> fin_cases j <;> simp [cons_val_two, cons_val_three] <;> linarith
    · intro i
      rw [hH]
      fin_cases i <;> simp [cons_val_two, cons_val_three]
    · intro i j hij
      rw [hH]
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals norm_num [cons_val_two, cons_val_three]
      all_goals positivity
  apply hno
  obtain ⟨L,R,hL,hR,hLR⟩ := hf
  let R' : Matrix (Fin 3) (Fin 4) ℝ := fun k j => R k j.rev
  refine ⟨L,R',hL,fun k j => hR k j.rev,?_⟩
  ext i j
  have hp := congrArg (fun (P : Matrix (Fin 4) (Fin 4) ℝ) => P i j.rev) hLR
  rw [Matrix.mul_apply]
  exact hp

theorem sine_robust_hankel_exact_four {r a : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hgap : (1 - a) * (1 + a / r ^ 2) < 1 / 9) :
    HasNonnegFactor (hankel (sine r a) 4 4) 4 ∧
      ∀ k < 4, ¬ HasNonnegFactor (hankel (sine r a) 4 4) k := by
  refine ⟨hankel_nonneg_factor (sine_positive_order_four hr hr₁ ha.le ha₁), ?_⟩
  intro k hk hf
  exact sine_robust_hankel_obstruction hr hr₁ ha hgap (factor_pad_to_three (by omega) hf)


theorem sine_robust_minimal_order_four {r a : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hgap : (1 - a) * (1 + a / r ^ 2) < 1 / 9) :
    MinimalPositiveOrder (sine r a) 4 := by
  refine ⟨sine_positive_order_four hr hr₁ ha.le ha₁, fun n hn hp => ?_⟩
  have hd := sine_hankel_nonsingular hr ha
  have h3 : 3 ≤ n := by
    obtain ⟨A,b,c,_,_,_,hm⟩ := hp
    exact order_at_least_three hm hd
  have heq : n = 3 := by omega
  subst n
  exact sine_robust_hankel_obstruction hr hr₁ ha hgap (hankel_nonneg_factor hp)

/-- The displayed amplitude satisfies the sharp test and has positive realization order four. -/
theorem sine_exact_gap_amplitude {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    let a := 1 - 1 / (18 * (1 + 1 / r ^ 2))
    0 < a ∧ a < 1 ∧ (1 - a) * (1 + a / r ^ 2) < 1 / 9 ∧
      MinimalPositiveOrder (sine r a) 4 := by
  let b := 1 + 1 / r ^ 2
  have hb : 1 < b := by
    dsimp [b]
    linarith [show 0 < 1 / r ^ 2 by positivity]
  let a := 1 - 1 / (18 * b)
  change 0 < a ∧ a < 1 ∧ (1 - a) * (1 + a / r ^ 2) < 1 / 9 ∧
    MinimalPositiveOrder (sine r a) 4
  have ha₁ : a < 1 := by
    dsimp [a]
    linarith [show 0 < 1 / (18 * b) by positivity]
  have ha : 0 < a := by
    dsimp [a]
    have h : 1 / (18 * b) < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    linarith
  have hM : 1 + a / r ^ 2 ≤ b := by
    dsimp [b]
    gcongr
  have hp : (1 - a) * b = 1 / 18 := by
    dsimp [a]
    field_simp
    ring
  have hgap : (1 - a) * (1 + a / r ^ 2) < 1 / 9 := by
    have h := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ 1 - a)
    linarith
  exact ⟨ha,ha₁,hgap,sine_robust_minimal_order_four hr hr₁ ha ha₁.le hgap⟩

theorem sine_strict_gap_amplitude {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ a, 0 < a ∧ a < 1 ∧ (1 - a) * (1 + a / r ^ 2) < 1 / 9 ∧
      MinimalPositiveOrder (sine r a) 4 := by
  exact ⟨_, sine_exact_gap_amplitude hr hr₁⟩

end PositiveRealizationOrder

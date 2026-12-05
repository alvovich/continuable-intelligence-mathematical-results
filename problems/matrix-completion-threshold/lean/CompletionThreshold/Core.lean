import CompletionThreshold.Statement

set_option autoImplicit false

/-!
# Second-order critical points for complete weights
-/

namespace CompletionThreshold

/-- The determinant of the second derivative on vectors with two values. -/
theorem det_identity {z θ h d : ℝ} (h1 : (z + 1 + h ^ 2) * (d ^ 2 - h ^ 2) = 4 * (1 - h ^ 2))
    (h2 : 2 * z * (h + θ * d) = h * (d ^ 2 - h ^ 2)) :
    (z + 1 + h ^ 2) ^ 2 * (d * (d + 3 * h) / 2 * (d * (d - 3 * h) / 2) +
      z * ((1 - θ) / 2 * (d * (d + 3 * h) / 2) * (2 * ((h - d) / 2) ^ 2 - 1) +
        (1 + θ) / 2 * (d * (d - 3 * h) / 2) * (2 * ((h + d) / 2) ^ 2 - 1)) -
      z ^ 2 / 2 * (1 - θ ^ 2) * d ^ 2) = 2 * (z + 1) * (z + 2) * (1 - z - 3 * h ^ 2) := by
  linear_combination ((z + 1 + h ^ 2) ^ 2 * (h * (d ^ 2 - 3 * ((h ^ 2 + d ^ 2) / 2 - 1)) / 4 +
    (2 * z * θ * d + h * (d ^ 2 - h ^ 2 - 2 * z)) / 8)) * h2 -
    ((2 * (h ^ 2) ^ 3 + 7 * (h ^ 2) ^ 2 * z + 7 * (h ^ 2) ^ 2 - h ^ 2 * d ^ 2 * z - h ^ 2 * d ^ 2 +
      7 * h ^ 2 * z ^ 2 + 16 * h ^ 2 * z + 9 * h ^ 2 - d ^ 2 * z ^ 2 - 2 * d ^ 2 * z - d ^ 2 +
      2 * z ^ 3 + 4 * z ^ 2 - 2 * z - 4) / 4) * h1

/-- The square of the difference of the weights. -/
theorem theta_identity {z θ h d : ℝ} (h1 : (z + 1 + h ^ 2) * (d ^ 2 - h ^ 2) = 4 * (1 - h ^ 2))
    (h2 : 2 * z * (h + θ * d) = h * (d ^ 2 - h ^ 2)) :
    z * θ * d * (z + 1 + h ^ 2) = h * (2 + z) * (1 - z - h ^ 2) := by
  linear_combination (z + 1 + h ^ 2) / 2 * h2 + h / 2 * h1

/-- The inequality for a point with two values. -/
theorem fold_bound {z θ h d m ε : ℝ} (hE1 : (z + 1 + h ^ 2) * (d ^ 2 - h ^ 2) = 4 * (1 - h ^ 2))
    (hE2 : 2 * z * (h + θ * d) = h * (d ^ 2 - h ^ 2)) (hfold : 3 * h ^ 2 ≤ 1 - z) (hz0 : 0 < z)
    (hd0 : d ≠ 0) (hm0 : 0 < m) (hθm : 1 ≤ (m * θ) ^ 2) (hq : 0 < 1 - ε)
    (hεm : ε * m = (1 - ε) * z) :
    ε ^ 2 * (7 - (m + 7) * ε) ≤ (1 - (m + 1) * ε) ^ 3 := by
  have hz1 : z ≤ 1 := by
    have := sq_nonneg h
    linarith
  have hw : 0 < z + 1 + h ^ 2 := by positivity
  have hroot := theta_identity hE1 hE2
  have hB : (z + 1 + h ^ 2) * d ^ 2 = 4 + (z - 3) * h ^ 2 + (h ^ 2) ^ 2 := by
    linear_combination hE1
  have hsq : θ ^ 2 * z ^ 2 * ((z + 1 + h ^ 2) ^ 2 * d ^ 2) =
      h ^ 2 * (2 + z) ^ 2 * (1 - z - h ^ 2) ^ 2 := by
    have h2 : θ ^ 2 * z ^ 2 * ((z + 1 + h ^ 2) ^ 2 * d ^ 2) =
        (z * θ * d * (z + 1 + h ^ 2)) ^ 2 := by ring
    rw [h2, hroot]
    ring
  have hgam : h ^ 2 * (2 + z) ^ 2 * (1 - z - h ^ 2) ^ 2 * (7 - z) ≤
      (1 - z) ^ 3 * ((z + 1 + h ^ 2) ^ 2 * d ^ 2) := by
    have h2 : (z + 1 + h ^ 2) ^ 2 * d ^ 2 =
        (z + 1 + h ^ 2) * (4 + (z - 3) * h ^ 2 + (h ^ 2) ^ 2) := by
      rw [← hB]
      ring
    have h3 : (1 - z) ^ 3 * ((z + 1 + h ^ 2) * (4 + (z - 3) * h ^ 2 + (h ^ 2) ^ 2)) -
        h ^ 2 * (2 + z) ^ 2 * (1 - z - h ^ 2) ^ 2 * (7 - z) =
        (z + 1) * (1 - z - 3 * h ^ 2) ^ 2 * (4 * (1 - z) - 3 * h ^ 2) := by ring
    have h4 : 0 ≤ (z + 1) * (1 - z - 3 * h ^ 2) ^ 2 * (4 * (1 - z) - 3 * h ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    rw [h2]
    linarith
  have hθz : θ ^ 2 * z ^ 2 * (7 - z) ≤ (1 - z) ^ 3 := by
    have h2 : 0 < (z + 1 + h ^ 2) ^ 2 * d ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h2
    calc θ ^ 2 * z ^ 2 * (7 - z) * ((z + 1 + h ^ 2) ^ 2 * d ^ 2)
        = θ ^ 2 * z ^ 2 * ((z + 1 + h ^ 2) ^ 2 * d ^ 2) * (7 - z) := by ring
      _ = h ^ 2 * (2 + z) ^ 2 * (1 - z - h ^ 2) ^ 2 * (7 - z) := by rw [hsq]
      _ ≤ _ := hgam
  have hfin : z ^ 2 * (7 - z) ≤ m ^ 2 * (1 - z) ^ 3 := by
    have h2 : 0 ≤ z ^ 2 * (7 - z) := mul_nonneg (by positivity) (by linarith)
    calc z ^ 2 * (7 - z) ≤ (m * θ) ^ 2 * (z ^ 2 * (7 - z)) := le_mul_of_one_le_left h2 hθm
      _ = m ^ 2 * (θ ^ 2 * z ^ 2 * (7 - z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hθz (by positivity)
  -- in terms of `ε`
  have h2 : (1 - ε) ^ 3 * (z ^ 2 * (7 - z)) = m ^ 2 * (ε ^ 2 * (7 - (m + 7) * ε)) := by
    have h3 : (1 - ε) ^ 3 * (z ^ 2 * (7 - z)) =
        ((1 - ε) * z) ^ 2 * (7 * (1 - ε) - (1 - ε) * z) := by ring
    rw [h3, ← hεm]
    ring
  have h3 : (1 - ε) ^ 3 * (m ^ 2 * (1 - z) ^ 3) = m ^ 2 * (1 - (m + 1) * ε) ^ 3 := by
    have h4 : (1 - ε) ^ 3 * (m ^ 2 * (1 - z) ^ 3) = m ^ 2 * ((1 - ε) - (1 - ε) * z) ^ 3 := by
      ring
    rw [h4, ← hεm]
    ring
  have h4 := mul_le_mul_of_nonneg_left hfin (pow_nonneg hq.le 3)
  rw [h2, h3] at h4
  exact le_of_mul_le_mul_left h4 (by positivity)

variable {ι : Type*} {S : Finset ι} {ε P s : ℝ} {x : ι → ℝ}

/-- The middle value of three different coordinates. -/
theorem no_middle (h0 : 0 < ε) (hq : 0 < 1 - ε) (hP : 0 ≤ P)
    (hQ : ∀ v : ι → ℝ, 0 ≤ ∑ i ∈ S, (3 * (1 - ε) * x i ^ 2 + (ε * P - (1 - ε))) * v i ^ 2 +
      2 * ε * (∑ i ∈ S, x i * v i) ^ 2 - ε * (∑ i ∈ S, v i) ^ 2)
    {l : ι} (hl : l ∈ S) {α : ℝ}
    (hR : (1 - ε) * (α ^ 2 + α * x l + x l ^ 2) + ε * P - (1 - ε) = 0)
    (hlt : (x l - α) * (2 * x l + α) < 0) : False := by
  classical
  have h1 := hQ (Pi.single l 1)
  have e1 : ∑ i ∈ S, (3 * (1 - ε) * x i ^ 2 + (ε * P - (1 - ε))) *
      (Pi.single l (1 : ℝ) : ι → ℝ) i ^ 2 = 3 * (1 - ε) * x l ^ 2 + (ε * P - (1 - ε)) := by
    rw [Finset.sum_eq_single_of_mem l hl]
    · simp
    · intro i _ hi
      simp [hi]
  have e2 : ∑ i ∈ S, x i * (Pi.single l (1 : ℝ) : ι → ℝ) i = x l := by
    rw [Finset.sum_eq_single_of_mem l hl]
    · simp
    · intro i _ hi
      simp [hi]
  have e3 : ∑ i ∈ S, (Pi.single l (1 : ℝ) : ι → ℝ) i = 1 := by
    rw [Finset.sum_eq_single_of_mem l hl]
    · simp
    · intro i _ hi
      simp [hi]
  rw [e1, e2, e3] at h1
  -- the value of the derivative
  have h2 : 3 * (1 - ε) * x l ^ 2 + (ε * P - (1 - ε)) =
      (1 - ε) * ((x l - α) * (2 * x l + α)) := by linear_combination hR
  have h3 : (1 - ε) * ((x l - α) * (2 * x l + α)) < 0 := mul_neg_of_pos_of_neg hq hlt
  have h4 : 1 < 2 * x l ^ 2 := by
    by_contra hcon
    have : ε * (2 * x l ^ 2 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith)
    rw [h2] at h1
    linarith
  have h5 : α ^ 2 + α * x l + x l ^ 2 ≤ 1 := by
    have h6 : 0 ≤ ε * P := mul_nonneg h0.le hP
    by_contra hcon
    have : (1 - ε) * 1 < (1 - ε) * (α ^ 2 + α * x l + x l ^ 2) :=
      mul_lt_mul_of_pos_left (not_le.1 hcon) hq
    linarith
  nlinarith

/-- Sums of a function of two values. -/
theorem sum_two {T : Finset ι} (hT : T ⊆ S) {a c : ℝ} (hxa : ∀ i ∈ T, x i = a)
    (hxc : ∀ i ∈ S, i ∉ T → x i = c) (F : ℝ → ℝ) :
    ∑ i ∈ S, F (x i) = T.card * F a + ((S.card : ℝ) - T.card) * F c := by
  classical
  rw [← Finset.sum_sdiff hT, Finset.sum_congr rfl fun i hi => by
      rw [hxc i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2],
    Finset.sum_const, Finset.sum_congr rfl fun i hi => by rw [hxa i hi], Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, Finset.card_sdiff_of_subset hT,
    Nat.cast_sub (Finset.card_le_card hT)]
  ring

/-- Second-order critical points with different coordinates have two values. -/
theorem two_values (h0 : 0 < ε) (h1 : ε ≤ 1) (hP : P = ∑ i ∈ S, x i ^ 2)
    (hφ : ∀ k ∈ S, (1 - ε) * x k ^ 3 + (ε * P - (1 - ε)) * x k - ε * s = 0)
    (hQ : ∀ v : ι → ℝ, 0 ≤ ∑ i ∈ S, (3 * (1 - ε) * x i ^ 2 + (ε * P - (1 - ε))) * v i ^ 2 +
      2 * ε * (∑ i ∈ S, x i * v i) ^ 2 - ε * (∑ i ∈ S, v i) ^ 2)
    {i₀ j₀ : ι} (hi₀ : i₀ ∈ S) (hj₀ : j₀ ∈ S) (hne : x j₀ ≠ x i₀) :
    0 < 1 - ε ∧ ε * P = (1 - ε) * (1 - (x i₀ ^ 2 + x i₀ * x j₀ + x j₀ ^ 2)) ∧
      ε * s = -((1 - ε) * (x i₀ * x j₀ * (x i₀ + x j₀))) ∧
      ∀ k ∈ S, x k = x i₀ ∨ x k = x j₀ := by
  have hP0 : 0 ≤ P := by rw [hP]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨a, ha⟩ : ∃ a, a = x i₀ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = x j₀ := ⟨_, rfl⟩
  have hac : c ≠ a := by rw [ha, hc]; exact hne
  -- the relation for two values
  have hrel : ∀ k ∈ S, ∀ l ∈ S, x k ≠ x l →
      (1 - ε) * (x k ^ 2 + x k * x l + x l ^ 2) + ε * P - (1 - ε) = 0 := by
    intro k hk l hl hkl
    have h2 : (x k - x l) * ((1 - ε) * (x k ^ 2 + x k * x l + x l ^ 2) + ε * P - (1 - ε)) =
        0 := by linear_combination hφ k hk - hφ l hl
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hkl)
  have hR := hrel i₀ hi₀ j₀ hj₀ (Ne.symm hne)
  rw [← ha, ← hc] at hR
  have hPpos : 0 < P := by
    rcases hP0.eq_or_lt with h | h
    · exfalso
      have h2 : ∀ i ∈ S, x i = 0 := by
        have h3 : ∑ i ∈ S, x i ^ 2 = 0 := by rw [← hP, ← h]
        intro i hi
        have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).1 h3 i hi
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      exact hne (by rw [h2 i₀ hi₀, h2 j₀ hj₀])
    · exact h
  have hq : 0 < 1 - ε := by
    rcases (sub_nonneg.2 h1).eq_or_lt with h | h
    · exfalso
      rw [← h] at hR
      have : 0 < ε * P := mul_pos h0 hPpos
      linarith
    · exact h
  refine ⟨hq, ?_, ?_, fun k hk => ?_⟩
  · rw [← ha, ← hc]
    linear_combination hR
  · have h2 := hφ i₀ hi₀
    rw [← ha, ← hc]
    rw [← ha] at h2
    linear_combination a * hR - h2
  · by_contra hcon
    push Not at hcon
    obtain ⟨b, hb⟩ : ∃ b, b = x k := ⟨_, rfl⟩
    have hba : b ≠ a := by rw [hb, ha]; exact hcon.1
    have hbc : b ≠ c := by rw [hb, hc]; exact hcon.2
    have hR1 := hrel k hk i₀ hi₀ hcon.1
    have hR2 := hrel k hk j₀ hj₀ hcon.2
    rw [← hb, ← ha] at hR1
    rw [← hb, ← hc] at hR2
    have hsum : a + b + c = 0 := by
      have h2 : (1 - ε) * ((b - c) * (a + b + c)) = 0 := by linear_combination hR1 - hR
      have h3 := (mul_eq_zero.1 h2).resolve_left hq.ne'
      exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hbc)
    have mid_a : (a - b) * (a - c) < 0 → False := fun h => by
      refine no_middle h0 hq hP0 hQ hi₀ (α := b) ?_ ?_
      · rw [← ha]; linear_combination hR1
      · rw [← ha]
        have : 2 * a + b = a - c := by linarith
        rwa [this]
    have mid_b : (b - a) * (b - c) < 0 → False := fun h => by
      refine no_middle h0 hq hP0 hQ hk (α := a) ?_ ?_
      · rw [← hb]; linear_combination hR1
      · rw [← hb]
        have : 2 * b + a = b - c := by linarith
        rwa [this]
    have mid_c : (c - a) * (c - b) < 0 → False := fun h => by
      refine no_middle h0 hq hP0 hQ hj₀ (α := a) ?_ ?_
      · rw [← hc]; linear_combination hR
      · rw [← hc]
        have : 2 * c + a = c - b := by linarith
        rwa [this]
    rcases lt_or_gt_of_ne hba with h | h <;> rcases lt_or_gt_of_ne hbc with h' | h' <;>
      rcases lt_or_gt_of_ne hac with h'' | h''
    · exact mid_c (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    · exact mid_a (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    · exact mid_b (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    · linarith
    · linarith
    · exact mid_b (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    · exact mid_a (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    · exact mid_c (mul_neg_of_pos_of_neg (by linarith) (by linarith))

/-- The condition on `ε` for spurious second-order critical points. -/
def Below (m : ℕ) (ε : ℝ) : Prop :=
  2 ≤ m ∧ ε * ((m : ℝ) + 1) ≤ 1 ∧
    (Odd m → ε ^ 2 * (7 - ((m : ℝ) + 7) * ε) ≤ (1 - ((m : ℝ) + 1) * ε) ^ 3)

/-- The necessary condition for complete weights on the set `S`. -/
theorem below_of_critical (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hP : P = ∑ i ∈ S, x i ^ 2)
    (hs : s = ∑ i ∈ S, x i)
    (hφ : ∀ k ∈ S, (1 - ε) * x k ^ 3 + (ε * P - (1 - ε)) * x k - ε * s = 0)
    (hQ : ∀ v : ι → ℝ, 0 ≤ ∑ i ∈ S, (3 * (1 - ε) * x i ^ 2 + (ε * P - (1 - ε))) * v i ^ 2 +
      2 * ε * (∑ i ∈ S, x i * v i) ^ 2 - ε * (∑ i ∈ S, v i) ^ 2)
    (hx : ∃ i ∈ S, ∃ j ∈ S, x i * x j ≠ 1) : Below S.card ε := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := id hx
  have hm1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.2 ⟨i₀, hi₀⟩
  -- the coordinates are not all equal
  have hne : ∃ j ∈ S, x j ≠ x i₀ := by
    by_contra hall
    push Not at hall
    obtain ⟨a, ha⟩ : ∃ a, a = x i₀ := ⟨_, rfl⟩
    rw [← ha] at hall
    have eP : P = S.card * a ^ 2 := by
      rw [hP, Finset.sum_congr rfl fun i hi => by rw [hall i hi], Finset.sum_const, nsmul_eq_mul]
    have es : s = S.card * a := by
      rw [hs, Finset.sum_congr rfl fun i hi => by rw [hall i hi], Finset.sum_const, nsmul_eq_mul]
    have hpos : 0 < 1 - ε + ε * S.card := by nlinarith
    have h2 := hφ i₀ hi₀
    rw [← ha, eP, es] at h2
    have h3 : a * (a ^ 2 - 1) = 0 := by
      have h4 : (1 - ε + ε * S.card) * (a * (a ^ 2 - 1)) = 0 := by linear_combination h2
      exact (mul_eq_zero.1 h4).resolve_left hpos.ne'
    have h6 : a ≠ 0 := by
      intro h
      have h7 := hQ 1
      have h8 : ∀ i ∈ S, (3 * (1 - ε) * x i ^ 2 + (ε * P - (1 - ε))) * (1 : ι → ℝ) i ^ 2 =
          -(1 - ε) := fun i hi => by
        rw [hall i hi, eP, h, Pi.one_apply]
        ring
      have h9 : ∀ i ∈ S, x i * (1 : ι → ℝ) i = 0 := fun i hi => by
        rw [hall i hi, h, zero_mul]
      rw [Finset.sum_congr rfl h8, Finset.sum_eq_zero h9] at h7
      simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at h7
      nlinarith
    obtain ⟨i, hi, j, hj, hij⟩ := hx
    refine hij ?_
    rw [hall i hi, hall j hj]
    have := (mul_eq_zero.1 h3).resolve_left h6
    linarith
  obtain ⟨j₀, hj₀, hne⟩ := hne
  have hm2 : 2 ≤ S.card := by
    by_contra hcon
    have h2 : S.card ≤ 1 := by omega
    exact hne (by rw [Finset.card_le_one.1 h2 j₀ hj₀ i₀ hi₀])
  rcases h0.eq_or_lt with hε | hε
  · subst hε
    refine ⟨hm2, by simp, fun _ => by simp⟩
  obtain ⟨hq, eP, es, htwo⟩ := two_values hε h1 hP hφ hQ hi₀ hj₀ hne
  obtain ⟨a, ha⟩ : ∃ a, a = x i₀ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = x j₀ := ⟨_, rfl⟩
  rw [← ha, ← hc] at eP es
  have hac : c ≠ a := by rw [ha, hc]; exact hne
  -- the two groups
  obtain ⟨T, hT⟩ : ∃ T, T = S.filter fun i => x i = a := ⟨_, rfl⟩
  have hTS : T ⊆ S := by rw [hT]; exact Finset.filter_subset _ _
  have hxa : ∀ i ∈ T, x i = a := fun i hi => by
    rw [hT] at hi
    exact (Finset.mem_filter.1 hi).2
  have hxc : ∀ i ∈ S, i ∉ T → x i = c := fun i hi hi' => by
    rcases htwo i hi with h | h
    · exact absurd (by rw [hT]; exact Finset.mem_filter.2 ⟨hi, h.trans ha.symm⟩) hi'
    · exact h.trans hc.symm
  have hK : (0 : ℝ) < T.card := by
    have : i₀ ∈ T := by rw [hT]; exact Finset.mem_filter.2 ⟨hi₀, ha.symm⟩
    exact_mod_cast Finset.card_pos.2 ⟨i₀, this⟩
  have hLc : T.card < S.card := by
    refine Finset.card_lt_card ⟨hTS, fun hss => ?_⟩
    have := hxa j₀ (hss hj₀)
    exact hac (by rw [← this, hc])
  have hL : (0 : ℝ) < (S.card : ℝ) - T.card := by
    have : (T.card : ℝ) < S.card := by exact_mod_cast hLc
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = S.card := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = T.card := ⟨_, rfl⟩
  have e1 : P = K * a ^ 2 + (m - K) * c ^ 2 := by
    rw [hP, hm, hKd]
    exact sum_two hTS hxa hxc fun t => t ^ 2
  have e2 : s = K * a + (m - K) * c := by
    rw [hs, hm, hKd]
    exact sum_two hTS hxa hxc fun t => t
  rw [← hm] at hm1
  rw [← hm, ← hKd] at hL
  rw [← hKd] at hK
  have hm0 : 0 < m := by linarith
  -- normalization
  obtain ⟨z, hz⟩ : ∃ z, z = ε * m / (1 - ε) := ⟨_, rfl⟩
  have hεm : ε * m = (1 - ε) * z := by
    rw [hz]
    field_simp
  have hz0 : 0 < z := by rw [hz]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (2 * K - m) / m := ⟨_, rfl⟩
  have hKθ : K = (1 + θ) / 2 * m := by
    rw [hθ]
    field_simp
    ring
  obtain ⟨h, hh⟩ : ∃ h, h = a + c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = a - c := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hd]; exact sub_ne_zero.2 hac.symm
  have ea : a = (h + d) / 2 := by rw [hh, hd]; ring
  have ec : c = (h - d) / 2 := by rw [hh, hd]; ring
  have hE2 : 2 * z * (h + θ * d) = h * (d ^ 2 - h ^ 2) := by
    have h2 : (1 - ε) * (2 * z * (h + θ * d) - h * (d ^ 2 - h ^ 2)) = 0 := by
      rw [e2, hKθ, ea, ec] at es
      linear_combination 4 * es - 2 * (h + θ * d) * hεm
    have := (mul_eq_zero.1 h2).resolve_left hq.ne'
    linarith
  have hE1 : (z + 1 + h ^ 2) * (d ^ 2 - h ^ 2) = 4 * (1 - h ^ 2) := by
    have h2 : (1 - ε) * (z * (h ^ 2 + d ^ 2) + 2 * z * θ * h * d - 4 + 3 * h ^ 2 + d ^ 2) = 0 := by
      rw [e1, hKθ, ea, ec] at eP
      linear_combination 4 * eP - (h ^ 2 + d ^ 2 + 2 * θ * h * d) * hεm
    have h3 := (mul_eq_zero.1 h2).resolve_left hq.ne'
    linear_combination h3 - h * hE2
  -- the determinant
  obtain ⟨Da, hDa⟩ : ∃ Da, Da = d * (d + 3 * h) / 2 := ⟨_, rfl⟩
  obtain ⟨Dc, hDc⟩ : ∃ Dc, Dc = d * (d - 3 * h) / 2 := ⟨_, rfl⟩
  have hquad : ∀ t : ℝ, 0 ≤ (K * ((1 - ε) * Da) + 2 * ε * K ^ 2 * a ^ 2 - ε * K ^ 2) * (t * t) +
      (2 * (ε * K * (m - K) * (2 * a * c - 1))) * t +
        ((m - K) * ((1 - ε) * Dc) + 2 * ε * (m - K) ^ 2 * c ^ 2 - ε * (m - K) ^ 2) := by
    intro t
    have h2 := hQ fun i => if i ∈ T then t else 1
    have h3 : ∀ F : ℝ → ℝ → ℝ, ∑ i ∈ S, F (x i) (if i ∈ T then t else 1) =
        K * F a t + (m - K) * F c 1 := by
      intro F
      rw [← Finset.sum_sdiff hTS, Finset.sum_congr rfl fun i hi => by
          rw [hxc i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2,
            if_neg (Finset.mem_sdiff.1 hi).2],
        Finset.sum_const, Finset.sum_congr rfl fun i hi => by rw [hxa i hi, if_pos hi],
        Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_sdiff_of_subset hTS,
        Nat.cast_sub (Finset.card_le_card hTS), ← hm, ← hKd]
      ring
    rw [h3 fun y t => (3 * (1 - ε) * y ^ 2 + (ε * P - (1 - ε))) * t ^ 2, h3 fun y t => y * t,
      h3 fun _ t => t] at h2
    have e3 : 3 * (1 - ε) * a ^ 2 + (ε * P - (1 - ε)) = (1 - ε) * Da := by
      rw [eP, hDa, ea, ec]
      ring
    have e4 : 3 * (1 - ε) * c ^ 2 + (ε * P - (1 - ε)) = (1 - ε) * Dc := by
      rw [eP, hDc, ea, ec]
      ring
    rw [e3, e4] at h2
    linarith
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  have hX : 0 ≤ Da * Dc + z * ((1 - θ) / 2 * Da * (2 * ((h - d) / 2) ^ 2 - 1) +
      (1 + θ) / 2 * Dc * (2 * ((h + d) / 2) ^ 2 - 1)) - z ^ 2 / 2 * (1 - θ ^ 2) * d ^ 2 := by
    have h2 : 0 < K * (m - K) * (1 - ε) ^ 2 := by positivity
    refine nonneg_of_mul_nonneg_right (a := K * (m - K) * (1 - ε) ^ 2) ?_ h2
    have eK : ε * K = (1 - ε) * z * ((1 + θ) / 2) := by
      rw [hKθ]
      linear_combination (1 + θ) / 2 * hεm
    have eL : ε * (m - K) = (1 - ε) * z * ((1 - θ) / 2) := by
      rw [hKθ]
      linear_combination (1 - θ) / 2 * hεm
    have h3 : K * (m - K) * (1 - ε) ^ 2 * (Da * Dc +
        z * ((1 - θ) / 2 * Da * (2 * ((h - d) / 2) ^ 2 - 1) +
          (1 + θ) / 2 * Dc * (2 * ((h + d) / 2) ^ 2 - 1)) - z ^ 2 / 2 * (1 - θ ^ 2) * d ^ 2) =
        (K * ((1 - ε) * Da) + 2 * ε * K ^ 2 * a ^ 2 - ε * K ^ 2) *
          ((m - K) * ((1 - ε) * Dc) + 2 * ε * (m - K) ^ 2 * c ^ 2 - ε * (m - K) ^ 2) -
        (ε * K * (m - K) * (2 * a * c - 1)) ^ 2 := by
      have h4 : (K * ((1 - ε) * Da) + 2 * ε * K ^ 2 * a ^ 2 - ε * K ^ 2) *
          ((m - K) * ((1 - ε) * Dc) + 2 * ε * (m - K) ^ 2 * c ^ 2 - ε * (m - K) ^ 2) -
          (ε * K * (m - K) * (2 * a * c - 1)) ^ 2 =
          K * (m - K) * (((1 - ε) * Da + ε * K * (2 * a ^ 2 - 1)) *
            ((1 - ε) * Dc + ε * (m - K) * (2 * c ^ 2 - 1)) -
              ε * K * (ε * (m - K)) * (2 * a * c - 1) ^ 2) := by ring
      rw [h4, eK, eL, ea, ec]
      ring
    rw [h3]
    linarith
  rw [hDa, hDc] at hX
  have hdet := det_identity hE1 hE2
  have hfold : 3 * h ^ 2 ≤ 1 - z := by
    have h2 : 0 ≤ 2 * (z + 1) * (z + 2) * (1 - z - 3 * h ^ 2) := by
      rw [← hdet]
      exact mul_nonneg (by positivity) hX
    have h3 := nonneg_of_mul_nonneg_right h2 (by positivity)
    linarith
  have hz1 : z ≤ 1 := by
    have := sq_nonneg h
    linarith
  refine ⟨hm2, ?_, fun hodd => ?_⟩
  · rw [← hm]
    have := mul_le_mul_of_nonneg_left hz1 hq.le
    linarith
  · have hθm : 1 ≤ (m * θ) ^ 2 := by
      have h2 : m * θ = ((2 * (T.card : ℤ) - S.card : ℤ) : ℝ) := by
        rw [hθ]
        push_cast
        rw [← hm, ← hKd]
        field_simp
      rw [h2]
      have h3 : (2 * (T.card : ℤ) - S.card : ℤ) ≠ 0 := by
        obtain ⟨k, hk⟩ := hodd
        omega
      have h4 : 1 ≤ (2 * (T.card : ℤ) - S.card : ℤ) ^ 2 := by
        have := sq_pos_of_ne_zero h3
        omega
      exact_mod_cast h4
    rw [← hm]
    exact fold_bound hE1 hE2 hfold hz0 hd0 hm0 hθm hq hεm

end CompletionThreshold

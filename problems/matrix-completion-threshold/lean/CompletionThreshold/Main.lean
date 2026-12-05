import CompletionThreshold.Exist

set_option autoImplicit false

/-!
# The threshold
-/

namespace CompletionThreshold

open Filter Topology

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {ε : ℝ}

/-- Spurious second-order critical points below the threshold, and spurious local minima strictly
below it. -/
theorem exists_spurious (hn : 0 < n) (hS : G.IsMaximumIndepSet S) (h0 : 0 ≤ ε)
    (hb : Below S.card ε) : ∃ u, SecondOrderCritical (objective G S ε) u ∧ Spurious S u ∧
      (ε * ((S.card : ℝ) + 1) < 1 → (Odd S.card →
        ε ^ 2 * (7 - ((S.card : ℝ) + 7) * ε) < (1 - ((S.card : ℝ) + 1) * ε) ^ 3) →
          IsLocalMin (objective G S ε) u) := by
  obtain ⟨hm2, hε, hodd⟩ := hb
  have hm : (2 : ℝ) ≤ S.card := by exact_mod_cast hm2
  have hε1 : ε < 1 := by nlinarith
  have hq : 0 < 1 - ε := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = ε * S.card / (1 - ε) := ⟨_, rfl⟩
  have hz' : ε * S.card = (1 - ε) * z := by
    rw [hz]
    field_simp
  have hz1 : z ≤ 1 := by
    rw [hz, div_le_one hq]
    linarith
  have hz1' : ε * ((S.card : ℝ) + 1) < 1 → z < 1 := fun h => by
    rw [hz, div_lt_one hq]
    linarith
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := (S.card + 1) / 2) (by omega)
  have hT0 : T.Nonempty := Finset.card_pos.1 (by omega)
  have hT1 : T.card < S.card := by omega
  rcases Nat.even_or_odd S.card with he | ho
  · obtain ⟨k, hk⟩ := he
    have h1 : (T.card : ℝ) = (1 + 0) / 2 * S.card := by
      have h2 : T.card = k := by omega
      rw [h2, hk]
      push_cast
      ring
    obtain ⟨u, hu1, hu2, hu3⟩ := exists_point hn hS h0 hε1 hT hT0 hT1 hz' h1 le_rfl (by norm_num)
      hz1 (by
        have : 0 ≤ (1 - z) ^ 3 := pow_nonneg (by linarith) 3
        simpa using this)
    refine ⟨u, hu1, hu2, fun h3 _ => hu3 ?_⟩
    have h4 := hz1' h3
    have : 0 < (1 - z) ^ 3 := pow_pos (by linarith) 3
    simpa using this
  · have hm3 : (3 : ℝ) ≤ S.card := by
      have : 3 ≤ S.card := by
        obtain ⟨k, hk⟩ := ho
        omega
      exact_mod_cast this
    have hne : (S.card : ℝ) ≠ 0 := by linarith
    have h1 : (T.card : ℝ) = (1 + 1 / (S.card : ℝ)) / 2 * S.card := by
      have h2 : (T.card : ℝ) = ((S.card : ℝ) + 1) / 2 := by
        obtain ⟨k, hk⟩ := ho
        have h3 : T.card = k + 1 := by omega
        rw [h3, hk]
        push_cast
        ring
      have key : ∀ c : ℝ, c ≠ 0 → (c + 1) / 2 = (1 + 1 / c) / 2 * c := fun c hc => by
        field_simp
      rw [h2]
      exact key _ hne
    -- the condition in terms of `z`
    have e1 : (1 - ε) ^ 3 * (S.card : ℝ) ^ 2 * ((1 / (S.card : ℝ)) ^ 2 * z ^ 2 * (7 - z)) =
        (S.card : ℝ) ^ 2 * (ε ^ 2 * (7 - ((S.card : ℝ) + 7) * ε)) := by
      have key : ∀ c : ℝ, c ≠ 0 → (1 - ε) ^ 3 * c ^ 2 * ((1 / c) ^ 2 * z ^ 2 * (7 - z)) =
          ((1 - ε) * z) ^ 2 * (7 * (1 - ε) - (1 - ε) * z) := fun c hc => by
        field_simp
      have h3 := key _ hne
      rw [h3, ← hz']
      ring
    have e2 : (1 - ε) ^ 3 * (S.card : ℝ) ^ 2 * (1 - z) ^ 3 =
        (S.card : ℝ) ^ 2 * (1 - ((S.card : ℝ) + 1) * ε) ^ 3 := by
      have h3 : (1 - ε) ^ 3 * (S.card : ℝ) ^ 2 * (1 - z) ^ 3 =
          (S.card : ℝ) ^ 2 * ((1 - ε) - (1 - ε) * z) ^ 3 := by ring
      rw [h3, ← hz']
      ring
    have hc0 : (0 : ℝ) < S.card := by linarith
    have hpos2 : 0 < (S.card : ℝ) ^ 2 := pow_pos hc0 2
    have hpos : 0 < (1 - ε) ^ 3 * (S.card : ℝ) ^ 2 := mul_pos (pow_pos hq 3) hpos2
    obtain ⟨u, hu1, hu2, hu3⟩ := exists_point hn hS h0 hε1 hT hT0 hT1 hz' h1
      (div_nonneg zero_le_one hc0.le) (one_div_le_one_div_of_le (by norm_num) hm3) hz1 (by
        refine le_of_mul_le_mul_left ?_ hpos
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left (hodd ho) hpos2.le)
    refine ⟨u, hu1, hu2, fun _ h4 => hu3 ?_⟩
    refine lt_of_mul_lt_mul_left ?_ hpos.le
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left (h4 ho) hpos2

/-- The function in the threshold for odd `m` is decreasing. -/
theorem cubic_lt {m : ℕ} (hm : 3 ≤ m) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : y * ((m : ℝ) + 1) ≤ 1) :
    (1 - ((m : ℝ) + 1) * y) ^ 3 - y ^ 2 * (7 - ((m : ℝ) + 7) * y) <
      (1 - ((m : ℝ) + 1) * x) ^ 3 - x ^ 2 * (7 - ((m : ℝ) + 7) * x) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1 - ((m : ℝ) + 1) * y) ^ 3 ≤ (1 - ((m : ℝ) + 1) * x) ^ 3 := by
    refine pow_le_pow_left₀ (by linarith) ?_ 3
    nlinarith
  have hy0 : 0 < y := lt_of_le_of_lt hx hxy
  have h2 : ((m : ℝ) + 7) * (x ^ 2 + x * y + y ^ 2) < 7 * (x + y) := by
    have h3 : ((m : ℝ) + 7) ≤ 5 / 2 * ((m : ℝ) + 1) := by linarith
    have h4 : 0 ≤ x ^ 2 + x * y + y ^ 2 := by positivity
    have h5 : x ^ 2 + x * y + y ^ 2 ≤ (x + y) * (2 * y) := by nlinarith
    have h6 : ((m : ℝ) + 7) * (x ^ 2 + x * y + y ^ 2) ≤
        5 / 2 * ((m : ℝ) + 1) * ((x + y) * (2 * y)) := mul_le_mul h3 h5 h4 (by positivity)
    have h7 : 5 / 2 * ((m : ℝ) + 1) * ((x + y) * (2 * y)) =
        5 * (x + y) * (y * ((m : ℝ) + 1)) := by ring
    have h8 : 5 * (x + y) * (y * ((m : ℝ) + 1)) ≤ 5 * (x + y) * 1 :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    linarith
  have h3 : x ^ 2 * (7 - ((m : ℝ) + 7) * x) < y ^ 2 * (7 - ((m : ℝ) + 7) * y) := by
    have h4 : y ^ 2 * (7 - ((m : ℝ) + 7) * y) - x ^ 2 * (7 - ((m : ℝ) + 7) * x) =
        (y - x) * (7 * (x + y) - ((m : ℝ) + 7) * (x ^ 2 + x * y + y ^ 2)) := by ring
    have h5 : 0 < (y - x) * (7 * (x + y) - ((m : ℝ) + 7) * (x ^ 2 + x * y + y ^ 2)) :=
      mul_pos (by linarith) (by linarith)
    linarith
  linarith

/-- The threshold for odd `m`. -/
theorem exists_threshold {m : ℕ} (hm : 3 ≤ m) : ∃ τ : ℝ, 0 < τ ∧ τ < 1 / ((m : ℝ) + 1) ∧
    (1 - ((m : ℝ) + 1) * τ) ^ 3 = τ ^ 2 * (7 - ((m : ℝ) + 7) * τ) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < (m : ℝ) + 1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ => (1 - ((m : ℝ) + 1) * t) ^ 3 -
      t ^ 2 * (7 - ((m : ℝ) + 7) * t)) (Set.Icc 0 (1 / ((m : ℝ) + 1))) := by fun_prop
  have h0 : (0 : ℝ) < (1 - ((m : ℝ) + 1) * 0) ^ 3 - 0 ^ 2 * (7 - ((m : ℝ) + 7) * 0) := by norm_num
  have h1 : (1 - ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1))) ^ 3 -
      (1 / ((m : ℝ) + 1)) ^ 2 * (7 - ((m : ℝ) + 7) * (1 / ((m : ℝ) + 1))) < 0 := by
    have e1 : (1 - ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1))) ^ 3 -
        (1 / ((m : ℝ) + 1)) ^ 2 * (7 - ((m : ℝ) + 7) * (1 / ((m : ℝ) + 1))) =
        -(6 * m / ((m : ℝ) + 1) ^ 3) := by
      field_simp
      ring
    rw [e1, neg_lt_zero]
    positivity
  obtain ⟨τ, ⟨hτ0, hτ1⟩, h⟩ := intermediate_value_Icc' (by positivity) hcont
    (Set.mem_Icc.2 ⟨h1.le, h0.le⟩)
  simp only at h
  refine ⟨τ, lt_of_le_of_ne hτ0 fun h' => ?_, lt_of_le_of_ne hτ1 fun h' => ?_, sub_eq_zero.1 h⟩
  · rw [← h'] at h
    linarith
  · rw [h'] at h
    linarith

/-- The exact threshold for spurious solutions. -/
theorem main : Statement := by
  classical
  -- the threshold
  choose! τ₀ hτ₀ using fun (m : ℕ) (hm : 3 ≤ m) => exists_threshold hm
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, τ = fun m : ℕ =>
      if Even m then 1 / ((m : ℝ) + 1) else if 3 ≤ m then τ₀ m else -1 := ⟨_, rfl⟩
  have heven : ∀ m : ℕ, Even m → τ m = 1 / ((m : ℝ) + 1) := fun m h => by
    rw [hτ]
    exact if_pos h
  have hodd : ∀ m : ℕ, Odd m → 3 ≤ m → τ m = τ₀ m := fun m h h3 => by
    rw [hτ]
    simp only [if_neg (Nat.not_even_iff_odd.2 h), if_pos h3]
  have hone : τ 1 = -1 := by
    rw [hτ]
    simp
  have hbelow : ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 ≤ ε → (Below m ε ↔ ε ≤ τ m) := by
    intro m hm ε h0
    have hmp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rcases Nat.even_or_odd m with he | ho
    · rw [heven m he, le_div_iff₀ hmp]
      refine ⟨fun h => h.2.1, fun h => ⟨?_, h, fun h' => ?_⟩⟩
      · obtain ⟨k, hk⟩ := he
        omega
      · exact absurd he (Nat.not_even_iff_odd.2 h')
    · by_cases hm3 : 3 ≤ m
      · obtain ⟨t0, t1, t2⟩ := hτ₀ m hm3
        rw [hodd m ho hm3]
        rw [lt_div_iff₀ hmp] at t1
        refine ⟨fun h => ?_, fun h => ⟨by omega, ?_, fun _ => ?_⟩⟩
        · by_contra hcon
          have h1 := cubic_lt hm3 t0.le (not_le.1 hcon) h.2.1
          have h2 := h.2.2 ho
          linarith
        · nlinarith
        · rcases h.eq_or_lt with h' | h'
          · rw [h', t2]
          · have := cubic_lt hm3 h0 h' t1.le
            linarith
      · have h1 : m = 1 := by
          obtain ⟨k, hk⟩ := ho
          omega
        rw [h1, hone]
        refine ⟨fun h => ?_, fun h => by linarith⟩
        have := h.1
        omega
  have hstrict : ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 ≤ ε → ε < τ m → ε * ((m : ℝ) + 1) < 1 ∧
      (Odd m → ε ^ 2 * (7 - ((m : ℝ) + 7) * ε) < (1 - ((m : ℝ) + 1) * ε) ^ 3) := by
    intro m hm ε h0 hlt
    have hmp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rcases Nat.even_or_odd m with he | ho
    · rw [heven m he, lt_div_iff₀ hmp] at hlt
      exact ⟨hlt, fun h' => absurd he (Nat.not_even_iff_odd.2 h')⟩
    · by_cases hm3 : 3 ≤ m
      · obtain ⟨t0, t1, t2⟩ := hτ₀ m hm3
        rw [hodd m ho hm3] at hlt
        rw [lt_div_iff₀ hmp] at t1
        have := cubic_lt hm3 h0 hlt t1.le
        exact ⟨by nlinarith, fun _ => by linarith⟩
      · have h1 : m = 1 := by
          obtain ⟨k, hk⟩ := ho
          omega
        rw [h1, hone] at hlt
        linarith
  refine ⟨τ, ?_, heven, fun m ho hm3 => ?_, fun n G S hn hS ε h0 h1 => ⟨⟨?_, fun h => ?_⟩, ?_⟩⟩
  · -- the asymptotics
    have hlim : Tendsto (fun m : ℕ => 2 * ((m : ℝ) + 1) ^ (-(2 / 3) : ℝ)) atTop (𝓝 (2 * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul 2
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 2] with m hm2
    have hmp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rcases Nat.even_or_odd m with he | ho
    · rw [heven m he, sub_self, mul_zero, norm_zero]
      positivity
    · have hm3 : 3 ≤ m := by
        obtain ⟨k, hk⟩ := ho
        omega
      obtain ⟨t0, t1, t2⟩ := hτ₀ m hm3
      rw [hodd m ho hm3]
      rw [lt_div_iff₀ hmp] at t1
      obtain ⟨y, hy⟩ : ∃ y, y = 1 - ((m : ℝ) + 1) * τ₀ m := ⟨_, rfl⟩
      have hy0 : 0 < y := by rw [hy]; linarith
      have hb0 : (0 : ℝ) < 2 * ((m : ℝ) + 1) ^ (-(2 / 3) : ℝ) := by positivity
      have hb3 : (2 * ((m : ℝ) + 1) ^ (-(2 / 3) : ℝ)) ^ 3 = 8 / ((m : ℝ) + 1) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (((m : ℝ) + 1) ^ (-(2 / 3) : ℝ)) 3,
          ← Real.rpow_mul hmp.le]
        have e1 : (-(2 / 3) : ℝ) * ((3 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
        rw [e1, Real.rpow_neg hmp.le, Real.rpow_natCast, ← div_eq_mul_inv]
        norm_num
      have hy3 : y ^ 3 ≤ 8 / ((m : ℝ) + 1) ^ 2 := by
        rw [hy, t2, le_div_iff₀ (by positivity)]
        have e1 : τ₀ m ^ 2 * (7 - ((m : ℝ) + 7) * τ₀ m) * ((m : ℝ) + 1) ^ 2 =
            (τ₀ m * ((m : ℝ) + 1)) ^ 2 * (7 - ((m : ℝ) + 7) * τ₀ m) := by ring
        have e2 : (τ₀ m * ((m : ℝ) + 1)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) t1.le
        have e3 : 7 - ((m : ℝ) + 7) * τ₀ m ≤ 7 := by
          have : 0 ≤ ((m : ℝ) + 7) * τ₀ m := by positivity
          linarith
        rw [e1]
        nlinarith [sq_nonneg (τ₀ m * ((m : ℝ) + 1))]
      have hyb : y ≤ 2 * ((m : ℝ) + 1) ^ (-(2 / 3) : ℝ) := by
        refine le_of_pow_le_pow_left₀ three_ne_zero hb0.le ?_
        rw [hb3]
        exact hy3
      have e3 : (m : ℝ) * (τ₀ m - 1 / ((m : ℝ) + 1)) = -((m : ℝ) / ((m : ℝ) + 1) * y) := by
        rw [hy]
        field_simp
        ring
      have e4 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hmp]
        linarith
      rw [e3, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left hy0.le e4).trans hyb
  · rw [hodd m ho hm3]
    exact hτ₀ m hm3
  · rintro ⟨u, hu, hsp⟩
    exact (hbelow _ (card_pos hn hS) ε h0).1 (below_of_spurious hn hS h0 h1 hu hsp)
  · obtain ⟨u, hu1, hu2, -⟩ := exists_spurious hn hS h0 ((hbelow _ (card_pos hn hS) ε h0).2 h)
    exact ⟨u, hu1, hu2⟩
  · intro hlt
    obtain ⟨u, hu1, hu2, hu3⟩ :=
      exists_spurious hn hS h0 ((hbelow _ (card_pos hn hS) ε h0).2 hlt.le)
    obtain ⟨h2, h3⟩ := hstrict _ (card_pos hn hS) ε h0 hlt
    exact ⟨u, hu3 h2 h3, hu1, hu2⟩

end CompletionThreshold

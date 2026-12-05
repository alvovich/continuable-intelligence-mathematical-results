import GaussianLine.Moments

/-!
# The distribution of degrees on one side
-/

set_option autoImplicit false

namespace GaussianLine

open Finset

/-- The sum of the reciprocals of the large marked primes. -/
noncomputable def recip (z L : ℕ) (R : ℕ → Finset ℤ) (x : ℤ) : ℝ := by
  classical exact ∑ p ∈ bigPrimes z L, if Marked R p x then 1 / (p : ℝ) else 0

/-- The number of the large marked primes. -/
noncomputable def omega (z L : ℕ) (R : ℕ → Finset ℤ) (x : ℤ) : ℕ := by
  classical exact #{p ∈ bigPrimes z L | Marked R p x}

/-- The reciprocal square of the sifted density. -/
noncomputable def weight (z : ℕ) (R : ℕ → Finset ℤ) (x : ℤ) : ℝ := by
  classical exact ∏ p ∈ oddPrimes z, (if Marked R p x then 1 + gain p else 1)

theorem recip_nonneg (z L : ℕ) (R : ℕ → Finset ℤ) (x : ℤ) : 0 ≤ recip z L R x :=
  sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem one_le_weight (z : ℕ) (R : ℕ → Finset ℤ) (x : ℤ) : 1 ≤ weight z R x := by
  classical
  unfold weight
  have : ∏ _p ∈ oddPrimes z, (1 : ℝ) ≤
      ∏ p ∈ oddPrimes z, (if Marked R p x then 1 + gain p else 1) := by
    refine prod_le_prod (fun _ _ => zero_le_one) fun p hp => ?_
    split_ifs
    · linarith [gain_nonneg (three_le (mem_oddPrimes.1 hp).2.1 (mem_oddPrimes.1 hp).2.2)]
    · exact le_rfl
  simpa using this

theorem dvd_iff_class {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (e y : ℤ) :
    (p : ℤ) ∣ e + 2 * y ↔ y ≡ e * (p / 2 : ℕ) [ZMOD p] := by
  have hodd : p = 2 * (p / 2) + 1 := by
    rcases hp.eq_two_or_odd with h4 | h4
    · exact absurd h4 h2
    · omega
  have hz : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hodd
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨((p / 2 : ℕ) : ℤ) * w - y, by linear_combination ((p / 2 : ℕ) : ℤ) * hw + y * hz⟩
  · rintro ⟨w, hw⟩
    exact ⟨e - 2 * w, by linear_combination -2 * hw - e * hz⟩

open Classical in
/-- Lower bound for the degree of one vertex. -/
theorem degree_bound (N z L : ℕ) (R : ℕ → Finset ℤ) (x e : ℤ) :
    ∃ ρ : ℝ, 0 < ρ ∧ weight z R x * ρ ^ 2 = 1 ∧
      N * ρ * (1 - recip z L R x) - 2 ^ z * (1 + omega z L R x)
        ≤ #{y ∈ Ico (0 : ℤ) N | ∀ p ∈ oddPrimes L, Marked R p x → ¬ (p : ℤ) ∣ e + 2 * y} := by
  set T : Finset ℕ := {p ∈ oddPrimes z | Marked R p x} with hT
  set U : Finset ℕ := {p ∈ bigPrimes z L | Marked R p x} with hU
  set ρ : ℝ := ∏ p ∈ T, (1 - 1 / (p : ℝ)) with hρ
  set s : ℕ → ℤ := fun p => e * (p / 2 : ℕ) with hs
  have hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 := fun p hp => (mem_oddPrimes.1 (mem_filter.1 hp).1).2
  have hUp : ∀ p ∈ U, p.Prime ∧ p ≠ 2 := fun p hp => (mem_bigPrimes.1 (mem_filter.1 hp).1).1.2
  have hρ0 : 0 < ρ := by
    refine prod_pos fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast three_le (hTp p hp).1 (hTp p hp).2
    have : 1 / (p : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hTz : #T ≤ z := by
    calc #T ≤ #(range z) := card_le_card ((filter_subset _ _).trans (filter_subset _ _))
      _ = z := card_range z
  have hpow : (2 : ℝ) ^ #T ≤ 2 ^ z := pow_le_pow_right₀ (by norm_num) hTz
  refine ⟨ρ, hρ0, ?_, ?_⟩
  · have e1 : weight z R x = ∏ p ∈ T, (1 + gain p) := by
      rw [hT, prod_filter]
      rfl
    rw [e1, hρ, ← prod_pow, ← prod_mul_distrib]
    refine prod_eq_one fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast three_le (hTp p hp).1 (hTp p hp).2
    have h4 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h5 : (p : ℝ) ≠ 0 := by linarith
    unfold gain
    field_simp
    ring
  set F : Finset ℤ := {y ∈ Ico (0 : ℤ) N | ∀ p ∈ T, ¬ y ≡ s p [ZMOD p]} with hF
  have hFlow : (N : ℝ) * ρ - 2 ^ z ≤ #F := by
    have h := sieve N s T (fun p hp => (hTp p hp).1) 1 0 one_pos
      (fun p _ => Nat.coprime_one_right p)
    have h' : |(#F : ℝ) - N * ρ| ≤ 2 ^ #T := by
      simpa [Int.modEq_one, hF, hρ] using h
    linarith [(abs_le.1 h').1]
  have hFp : ∀ p ∈ U, (#{y ∈ F | y ≡ s p [ZMOD p]} : ℝ) ≤ N * ρ * (1 / (p : ℝ)) + 2 ^ z := by
    intro p hp
    have h := sieve N s T (fun p hp => (hTp p hp).1) p (s p) (hUp p hp).1.pos (fun q hq => by
      refine (Nat.coprime_primes (hTp q hq).1 (hUp p hp).1).2 ?_
      have h1 := (mem_oddPrimes.1 (mem_filter.1 hq).1).1
      have h2 := (mem_bigPrimes.1 (mem_filter.1 hp).1).2
      omega)
    have e1 : ({y ∈ Ico (0 : ℤ) N | y ≡ s p [ZMOD p] ∧ ∀ q ∈ T, ¬ y ≡ s q [ZMOD q]} :
        Finset ℤ) = {y ∈ F | y ≡ s p [ZMOD p]} := by
      ext y
      simp only [hF, mem_filter]
      tauto
    rw [e1] at h
    have h2 := (abs_le.1 h).2
    have e2 : (N : ℝ) / p * ρ = N * ρ * (1 / (p : ℝ)) := by ring
    linarith
  set D : Finset ℤ :=
    {y ∈ Ico (0 : ℤ) N | ∀ p ∈ oddPrimes L, Marked R p x → ¬ (p : ℤ) ∣ e + 2 * y} with hD
  have hsub : F ⊆ D ∪ U.biUnion fun p => {y ∈ F | y ≡ s p [ZMOD p]} := by
    intro y hy
    by_cases hyU : ∃ p ∈ U, y ≡ s p [ZMOD p]
    · obtain ⟨p, hp, hyp⟩ := hyU
      exact mem_union_right _ (mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨hy, hyp⟩⟩)
    · push Not at hyU
      refine mem_union_left _ (mem_filter.2 ⟨(mem_filter.1 hy).1, fun p hp hm hdvd => ?_⟩)
      have hp' := mem_oddPrimes.1 hp
      rw [dvd_iff_class hp'.2.1 hp'.2.2] at hdvd
      by_cases hpz : p < z
      · exact (mem_filter.1 hy).2 p
          (mem_filter.2 ⟨mem_oddPrimes.2 ⟨hpz, hp'.2⟩, hm⟩) hdvd
      · exact hyU p (mem_filter.2 ⟨mem_bigPrimes.2 ⟨hp', not_lt.1 hpz⟩, hm⟩) hdvd
  have hcard : (#F : ℝ) ≤ #D + ∑ p ∈ U, (#{y ∈ F | y ≡ s p [ZMOD p]} : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hsum : ∑ p ∈ U, (#{y ∈ F | y ≡ s p [ZMOD p]} : ℝ)
      ≤ N * ρ * recip z L R x + 2 ^ z * omega z L R x := by
    refine (sum_le_sum hFp).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hU, sum_filter,
      mul_comm (#_ : ℝ)]
    rfl
  nlinarith

open Classical in
/-- Few vertices have a small degree. -/
theorem few_small_degrees {N z L : ℕ} (hz : 2 ≤ z) (R : ℕ → Finset ℤ)
    (hR : ∀ p, #(R p) ≤ numClass p) (f : ℤ → ℕ) (e : ℤ → ℤ) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (h1 : ∀ x ∈ Ico (0 : ℤ) N, m₀ ≤ f x)
    (h2 : ∀ x ∈ Ico (0 : ℤ) N, #{y ∈ Ico (0 : ℤ) N |
      ∀ p ∈ oddPrimes L, Marked R p x → ¬ (p : ℤ) ∣ e x + 2 * y} ≤ f x)
    (C1 : 10000 * (20 * N / (z : ℝ) ^ 2 + 4 * harm L ^ 2 + 2) ≤ m₀ / 100)
    (C2 : 10000 * (2 ^ z * (N + 2 * N * harm L + 2 * L)) ≤ m₀ ^ 2)
    (C3 : (4 : ℝ) ^ z ≤ N / 10) (t : ℕ) (ht : 2 * t < N) :
    #{x ∈ Ico (0 : ℤ) N | f x ≤ t} ≤ t := by
  rcases lt_or_ge (t : ℝ) m₀ with htm | htm
  · have : ({x ∈ Ico (0 : ℤ) N | f x ≤ t} : Finset ℤ) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x hx hle
      have hle' : (f x : ℝ) ≤ t := by exact_mod_cast hle
      linarith [h1 x hx]
    simp [this]
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hm₀ htm
  have htN : 2 * (t : ℝ) < N := by exact_mod_cast ht
  have hN0 : (0 : ℝ) < N := by linarith
  set I := Ico (0 : ℤ) N with hI
  have hIcard : (#I : ℝ) = N := by simp [hI]
  set v : ℝ := 103 / 100 * (t / N) with hv
  have hu : (t : ℝ) / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hN0]
    linarith
  have hu0 : 0 < (t : ℝ) / N := by positivity
  have htu : (t : ℝ) = t / N * N := by field_simp
  set S1 : Finset ℤ := {x ∈ I | 1 / 100 ≤ recip z L R x} with hS1
  set S2 : Finset ℤ := {x ∈ I | (t : ℝ) / 100 ≤ 2 ^ z * (1 + omega z L R x)} with hS2
  set S3 : Finset ℤ := {x ∈ I | 1 ≤ weight z R x * v ^ 2} with hS3
  have hsub : ({x ∈ I | f x ≤ t} : Finset ℤ) ⊆ S1 ∪ S2 ∪ S3 := by
    intro x hx
    obtain ⟨hxI, hxt⟩ := mem_filter.1 hx
    by_cases hx1 : 1 / 100 ≤ recip z L R x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hxI, hx1⟩))
    by_cases hx2 : (t : ℝ) / 100 ≤ 2 ^ z * (1 + omega z L R x)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hxI, hx2⟩))
    refine mem_union_right _ (mem_filter.2 ⟨hxI, ?_⟩)
    push Not at hx1 hx2
    obtain ⟨ρ, hρ0, hρw, hρd⟩ := degree_bound N z L R x (e x)
    have hd : (#{y ∈ Ico (0 : ℤ) N |
      ∀ p ∈ oddPrimes L, Marked R p x → ¬ (p : ℤ) ∣ e x + 2 * y} : ℝ) ≤ t := by
      exact_mod_cast (h2 x hxI).trans hxt
    have hNρ : (N : ℝ) * ρ * (99 / 100) ≤ 101 / 100 * t := by
      have : 0 < (N : ℝ) * ρ := by positivity
      nlinarith
    have hρv : ρ ≤ v := by
      rw [hv]
      have : N * ρ ≤ N * (103 / 100 * (t / N)) := by
        have e1 : (N : ℝ) * (103 / 100 * (t / N)) = 103 / 100 * t := by field_simp
        rw [e1]
        linarith
      exact le_of_mul_le_mul_left this hN0
    rw [← hρw]
    have := one_le_weight z R x
    gcongr
  have hS1c : (#S1 : ℝ) ≤ t / 100 := by
    have h := moment_recip N hz L R hR
    have hle : (#S1 : ℝ) * (1 / 10000) ≤ ∑ x ∈ I, recip z L R x ^ 2 := by
      calc (#S1 : ℝ) * (1 / 10000) = ∑ _x ∈ S1, (1 / 10000 : ℝ) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S1, recip z L R x ^ 2 := by
            refine sum_le_sum fun x hx => ?_
            have := (mem_filter.1 hx).2
            nlinarith
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have h' : ∑ x ∈ I, recip z L R x ^ 2 ≤ 20 * N / (z : ℝ) ^ 2 + 4 * harm L ^ 2 + 2 := h
    linarith
  have hS2c : (#S2 : ℝ) ≤ t / 100 := by
    have h := moment_omega N z L R hR
    have h' : ∑ x ∈ I, (omega z L R x : ℝ) ≤ 2 * N * harm L + 2 * L := h
    have hle : (#S2 : ℝ) * (t / 100) ≤ 2 ^ z * (N + 2 * N * harm L + 2 * L) := by
      calc (#S2 : ℝ) * (t / 100) = ∑ _x ∈ S2, (t / 100 : ℝ) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S2, 2 ^ z * (1 + (omega z L R x : ℝ)) :=
            sum_le_sum fun x hx => (mem_filter.1 hx).2
        _ ≤ ∑ x ∈ I, 2 ^ z * (1 + (omega z L R x : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = 2 ^ z * (N + ∑ x ∈ I, (omega z L R x : ℝ)) := by
            rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hIcard]
        _ ≤ _ := by
            rw [add_assoc]
            gcongr
    have hm2 : m₀ ^ 2 ≤ (t : ℝ) ^ 2 := by gcongr
    have : (#S2 : ℝ) * (t / 100) ≤ t / 100 * (t / 100) := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hS3c : (#S3 : ℝ) ≤ 97 / 100 * t := by
    have h := moment_gain N z R hR
    have h' : ∑ x ∈ I, weight z R x ≤ 219 / 100 * N + 4 ^ z := h
    have hle : (#S3 : ℝ) * (1 - v ^ 2) ≤ v ^ 2 * (129 / 100 * N) := by
      calc (#S3 : ℝ) * (1 - v ^ 2) = ∑ _x ∈ S3, (1 - v ^ 2) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S3, v ^ 2 * (weight z R x - 1) := by
            refine sum_le_sum fun x hx => ?_
            have := (mem_filter.1 hx).2
            linarith
        _ ≤ ∑ x ∈ I, v ^ 2 * (weight z R x - 1) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
              mul_nonneg (sq_nonneg _) (by linarith [one_le_weight z R x])
        _ = v ^ 2 * (∑ x ∈ I, weight z R x - N) := by
            rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hIcard]
        _ ≤ _ := by
            gcongr
            linarith
    have hv1 : v ^ 2 ≤ 10609 / 10000 * (1 / 2 * (t / N)) := by
      rw [hv]
      nlinarith
    have hv2 : v ^ 2 * N ≤ 10609 / 20000 * t := by
      calc v ^ 2 * N ≤ 10609 / 10000 * (1 / 2 * (t / N)) * N := by gcongr
        _ = 10609 / 20000 * (t / N * N) := by ring
        _ = _ := by rw [← htu]
    have hv3 : v ^ 2 ≤ 10609 / 40000 := by linarith
    have hc0 : (0 : ℝ) ≤ #S3 := Nat.cast_nonneg _
    nlinarith
  have htot : (#{x ∈ I | f x ≤ t} : ℝ) ≤ #S1 + #S2 + #S3 := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have : (#{x ∈ I | f x ≤ t} : ℝ) ≤ t := by linarith
  exact_mod_cast this

end GaussianLine

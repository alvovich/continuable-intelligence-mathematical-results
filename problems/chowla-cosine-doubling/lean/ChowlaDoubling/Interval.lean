import ChowlaDoubling.Statement
import ChowlaDoubling.Kernel

/-!
# Sets in an interval
-/

set_option autoImplicit false

open Finset

namespace ChowlaDoubling

/-- The frequencies as integers. -/
def freq (A : Finset ℕ) : Finset ℤ := A.map Nat.castEmbedding

theorem mem_freq {A : Finset ℕ} {a : ℤ} : a ∈ freq A ↔ ∃ n ∈ A, (n : ℤ) = a := by
  simp [freq]

theorem card_freq (A : Finset ℕ) : #(freq A) = #A := card_map _

theorem freq_pos {A : Finset ℕ} (h0 : 0 ∉ A) : ∀ a ∈ freq A, 0 < a := by
  intro a ha
  obtain ⟨n, hn, rfl⟩ := mem_freq.1 ha
  have : n ≠ 0 := fun h => h0 (h ▸ hn)
  omega

/-- The cosine sum is half of the sum of the characters. -/
theorem ev_freq (A : Finset ℕ) (x : ℝ) : ev (freq A) 1 x = 2 * cosSum A x := by
  unfold ev freq cosSum cs
  rw [sum_map, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp

/-- If the cosine sum has no small value, the sum of the characters has a floor. -/
theorem floor_of_not {A : Finset ℕ} {M : ℝ} (h : ¬ ∃ x : ℝ, cosSum A x ≤ -M) (x : ℝ) :
    -(2 * M) ≤ ev (freq A) 1 x := by
  push Not at h
  rw [ev_freq]
  linarith [h x]

/-- The cube of a cube root. -/
theorem cbrt_pow {t : ℝ} (ht : 0 ≤ t) : (t ^ (1 / 3 : ℝ)) ^ 3 = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

/-- The smoothing weights of an interval. -/
theorem phi_interval {L a : ℕ} (hL : 0 < L) (ha : a ≤ L) :
    phi (Ico (0 : ℤ) L) a = 1 - a / L := by
  have h0 : (0 : ℝ) < L := by exact_mod_cast hL
  unfold phi
  have e : ({t ∈ Ico (0 : ℤ) L | t + a ∈ Ico (0 : ℤ) L} : Finset ℤ) = Ico (0 : ℤ) (L - a) := by
    ext t
    simp only [mem_filter, mem_Ico]
    omega
  rw [e, Int.card_Ico, Int.card_Ico]
  have e1 : ((L : ℤ) - a - 0).toNat = L - a := by omega
  have e2 : ((L : ℤ) - 0).toNat = L := by omega
  rw [e1, e2, Nat.cast_sub ha]
  field_simp

/-- The main theorem for sets in an interval. -/
theorem main_interval : StatementInterval := by
  intro N A hA hAN
  by_contra hcon
  have hn : 0 < #A := hA.card_pos
  have hn1 : (1 : ℝ) ≤ #A := by exact_mod_cast hn
  have hN : 0 < N := by
    obtain ⟨a, ha⟩ := hA
    have := mem_Icc.1 (hAN ha)
    omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : 0 ∉ A := fun h => by
    have := mem_Icc.1 (hAN h)
    omega
  have hpos := freq_pos h0
  set n : ℝ := (#A : ℝ) with hndef
  have hnN : n ≤ N := by
    have h := card_le_card hAN
    rw [Nat.card_Icc] at h
    rw [hndef]
    exact_mod_cast (by omega : #A ≤ N)
  set t : ℝ := (n ^ 2 / N) ^ (1 / 3 : ℝ) with ht
  have ht3 : t ^ 3 = n ^ 2 / N := cbrt_pow (by positivity)
  have ht0 : 0 ≤ t := by positivity
  have hfloor := floor_of_not hcon
  set L : ℕ := 1152 * N with hL
  have hL0 : 0 < L := by positivity
  set X : Finset ℤ := Ico (0 : ℤ) L with hX
  have hXne : X.Nonempty := by
    refine ⟨0, ?_⟩
    rw [hX, mem_Ico]
    omega
  have hcardX : (#X : ℝ) = 1152 * N := by
    rw [hX, Int.card_Ico]
    have : ((L : ℤ) - 0).toNat = L := by omega
    rw [this, hL]
    push_cast
    ring
  have hphi : ∀ a ∈ freq A, 1 - 1 / 1152 ≤ phi X a := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_freq.1 ha
    have hkN := (mem_Icc.1 (hAN hk)).2
    have hkL : k ≤ L := by omega
    rw [hX, phi_interval hL0 hkL]
    have hL' : (L : ℝ) = 1152 * N := by
      rw [hL]
      push_cast
      ring
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast hkN
    have : (k : ℝ) / L ≤ 1 / 1152 := by
      rw [hL', div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hD : ev (freq A) (phi X) 0 = ∑ a ∈ freq A, 2 * phi X a := ev_zero _ _
  have hDlow : 2 * n * (1 - 1 / 1152) ≤ ev (freq A) (phi X) 0 := by
    rw [hD]
    have h := sum_le_sum (s := freq A) (f := fun _ => 2 * (1 - 1 / 1152 : ℝ))
      (g := fun a => 2 * phi X a) fun a ha => by linarith [hphi a ha]
    rw [sum_const, card_freq, nsmul_eq_mul] at h
    linarith
  have hV : ∑ a ∈ freq A, 2 * phi X a * (1 - phi X a) ≤ 1 / 1152 * ev (freq A) (phi X) 0 := by
    rw [hD, mul_sum]
    refine sum_le_sum fun a ha => ?_
    have h1 := hphi a ha
    have h2 := phi_nonneg X a
    nlinarith
  have hcore := (smoothing_ker (freq A) hXne).core hpos (fun a _ => phi_nonneg X a)
    (fun a _ => phi_le_one X a) hfloor (η := 1 / 1152) (by norm_num) hV
  have hs : Real.sqrt (2 * (1 / 1152)) = 1 / 24 := by
    rw [show (2 * (1 / 1152) : ℝ) = (1 / 24) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hroot : Real.sqrt (#X * (2 * (t / 180)) ^ 3) ≤ 1 / 25 * n := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e : (#X : ℝ) * (2 * (t / 180)) ^ 3 = 1152 * N * (t ^ 3 / 729000) := by
      rw [hcardX]
      ring
    rw [e, ht3]
    have e2 : 1152 * (N : ℝ) * (n ^ 2 / N / 729000) = 1152 / 729000 * n ^ 2 := by
      field_simp
    rw [e2]
    nlinarith [sq_nonneg n]
  have ht2 : t ^ 2 ≤ n := by
    have h1 : t ^ 3 ≤ n := by
      rw [ht3, div_le_iff₀ hN0]
      nlinarith
    have h2 : (t ^ 2) ^ 3 ≤ n ^ 3 := by
      calc (t ^ 2) ^ 3 = (t ^ 3) ^ 2 := by ring
        _ ≤ n ^ 2 := by gcongr
        _ ≤ n ^ 3 := pow_le_pow_right₀ hn1 (by norm_num)
    exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith) h2
  rw [hs] at hcore
  nlinarith

end ChowlaDoubling

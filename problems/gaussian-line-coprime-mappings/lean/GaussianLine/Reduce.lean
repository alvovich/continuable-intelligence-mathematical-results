import GaussianLine.Statement
import GaussianLine.Sieve
import GaussianLine.Product

/-!
# Reduction to divisibility in the integers
-/

set_option autoImplicit false

namespace GaussianLine

open Finset

/-- The norm of `α_k`. -/
def Q (α₀ δ : GaussianInt) (k : ℤ) : ℤ := (pt α₀ δ k).norm

theorem pt_re (α₀ δ : GaussianInt) (k : ℤ) : (pt α₀ δ k).re = α₀.re + δ.re * k := by
  simp [pt]

theorem pt_im (α₀ δ : GaussianInt) (k : ℤ) : (pt α₀ δ k).im = α₀.im + δ.im * k := by
  simp [pt]

theorem Q_eq (α₀ δ : GaussianInt) (k : ℤ) :
    Q α₀ δ k = (α₀.re + δ.re * k) ^ 2 + (α₀.im + δ.im * k) ^ 2 := by
  rw [Q, Zsqrtd.norm_def, pt_re, pt_im]
  ring

/-- A difference of indices coprime to the norm gives coprime Gaussian integers. -/
theorem coprime_of_diff {α₀ δ : GaussianInt} (h : IsCoprime α₀ δ) {i j : ℤ}
    (hij : IsCoprime (j - i) (Q α₀ δ i)) : IsCoprime (pt α₀ δ i) (pt α₀ δ j) := by
  obtain ⟨u, v, huv⟩ := hij
  have h1 : IsCoprime (pt α₀ δ i) δ := by
    unfold pt
    exact IsCoprime.add_mul_left_left h _
  have h2 : IsCoprime (pt α₀ δ i) ((j - i : ℤ) : GaussianInt) := by
    refine ⟨(v : GaussianInt) * star (pt α₀ δ i), (u : GaussianInt), ?_⟩
    have hn : ((Q α₀ δ i : ℤ) : GaussianInt) = pt α₀ δ i * star (pt α₀ δ i) :=
      Zsqrtd.norm_eq_mul_conj _
    have huv' : (u : GaussianInt) * ((j - i : ℤ) : GaussianInt)
        + (v : GaussianInt) * ((Q α₀ δ i : ℤ) : GaussianInt) = 1 := by
      exact_mod_cast huv
    rw [hn] at huv'
    linear_combination huv'
  have h3 : pt α₀ δ j = δ * ((j - i : ℤ) : GaussianInt) + pt α₀ δ i * 1 := by
    unfold pt
    push_cast
    ring
  rw [h3]
  exact IsCoprime.add_mul_left_right (h1.mul_right h2) _

theorem dvd_of_dvd_direction {δ : GaussianInt} (hδ : IsCoprime δ.re δ.im) {p m : ℤ}
    (h1 : p ∣ δ.re * m) (h2 : p ∣ δ.im * m) : p ∣ m := by
  obtain ⟨u, v, huv⟩ := hδ
  have : m = u * (δ.re * m) + v * (δ.im * m) := by linear_combination -m * huv
  rw [this]
  exact dvd_add (h1.mul_left _) (h2.mul_left _)

theorem dvd_coords {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) {a b : ℤ}
    (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have hb : (p : ℤ) ∣ b := by
    by_contra hb
    have h0 : ((a : ZMod p)) ^ 2 = -(b : ZMod p) ^ 2 := by
      rw [eq_neg_iff_add_eq_zero]
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) p).2 h
      exact_mod_cast this
    have hb0 : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 h)
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb0 h0 h3
  refine ⟨?_, hb⟩
  have : (p : ℤ) ∣ a ^ 2 := by
    have h1 := dvd_sub h (dvd_pow hb two_ne_zero)
    simpa using h1
  exact (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow this

/-- A prime `3 mod 4` not dividing the determinant divides no norm of the line. -/
theorem not_dvd_Q {α₀ δ : GaussianInt} {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (hΔ : ¬ (p : ℤ) ∣ lineDet α₀ δ) (k : ℤ) : ¬ (p : ℤ) ∣ Q α₀ δ k := by
  intro h
  rw [Q_eq] at h
  obtain ⟨h1, h2⟩ := dvd_coords hp h3 h
  apply hΔ
  have : lineDet α₀ δ = (α₀.re + δ.re * k) * δ.im - (α₀.im + δ.im * k) * δ.re := by
    unfold lineDet
    ring
  rw [this]
  exact dvd_sub (h1.mul_right _) (h2.mul_right _)

theorem not_all_dvd {α₀ δ : GaussianInt} (hδ : IsCoprime δ.re δ.im) (h : IsCoprime α₀ δ)
    {p : ℕ} (hp : p.Prime) (hA : (p : ℤ) ∣ δ.re ^ 2 + δ.im ^ 2)
    (hB : (p : ℤ) ∣ α₀.re * δ.re + α₀.im * δ.im) : False := by
  have hpi := Nat.prime_iff_prime_int.1 hp
  have hΔ : (p : ℤ) ∣ lineDet α₀ δ := by
    have e : lineDet α₀ δ ^ 2 = (δ.re ^ 2 + δ.im ^ 2) * (α₀.re ^ 2 + α₀.im ^ 2)
        - (α₀.re * δ.re + α₀.im * δ.im) * (α₀.re * δ.re + α₀.im * δ.im) := by
      unfold lineDet
      ring
    apply hpi.dvd_of_dvd_pow (n := 2)
    rw [e]
    exact dvd_sub (hA.mul_right _) (hB.mul_right _)
  obtain ⟨u, v, huv⟩ := h
  have h1 : ((p : ℤ) : GaussianInt) ∣ α₀ * star δ := by
    rw [Zsqrtd.intCast_dvd]
    refine ⟨?_, ?_⟩
    · simpa using hB
    · have : (α₀ * star δ).im = -lineDet α₀ δ := by
        simp [lineDet]
        ring
      rw [this]
      exact (dvd_neg).2 hΔ
  have h2 : ((p : ℤ) : GaussianInt) ∣ δ * star δ := by
    rw [← Zsqrtd.norm_eq_mul_conj, Zsqrtd.norm_def]
    have : δ.re * δ.re - -1 * δ.im * δ.im = δ.re ^ 2 + δ.im ^ 2 := by ring
    rw [this]
    exact_mod_cast hA
  have h3 : ((p : ℤ) : GaussianInt) ∣ star δ := by
    have e : star δ = u * (α₀ * star δ) + v * (δ * star δ) := by
      linear_combination -(star δ) * huv
    rw [e]
    exact dvd_add (h1.mul_left _) (h2.mul_left _)
  rw [Zsqrtd.intCast_dvd] at h3
  obtain ⟨a, b⟩ := h3
  have ha : (p : ℤ) ∣ δ.re := by simpa using a
  have hb : (p : ℤ) ∣ δ.im := by simpa using b
  obtain ⟨u', v', h'⟩ := hδ
  have h1p : (p : ℤ) ∣ 1 := by
    rw [← h']
    exact dvd_add (ha.mul_left _) (hb.mul_left _)
  exact hpi.not_dvd_one h1p

/-- The indices `k` with `p ∣ N(α_k)` lie in at most `numClass p` classes modulo `p`. -/
theorem exists_classes {α₀ δ : GaussianInt} (hδ : IsCoprime δ.re δ.im) (h : IsCoprime α₀ δ)
    {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ∃ R : Finset ℤ, #R ≤ numClass p ∧
      ∀ k : ℤ, (p : ℤ) ∣ Q α₀ δ k → ∃ r ∈ R, k ≡ r [ZMOD p] := by
  classical
  have hpi := Nat.prime_iff_prime_int.1 hp
  by_cases hex : ∃ k₁ : ℤ, (p : ℤ) ∣ Q α₀ δ k₁
  swap
  · exact ⟨∅, by simp, fun k hk => absurd ⟨k, hk⟩ hex⟩
  obtain ⟨k₁, hk₁⟩ := hex
  by_cases h3 : p % 4 = 3
  · refine ⟨{k₁}, by simp [numClass, h3], fun k hk => ⟨k₁, mem_singleton_self _, ?_⟩⟩
    rw [Q_eq] at hk hk₁
    obtain ⟨a, b⟩ := dvd_coords hp h3 hk
    obtain ⟨a₁, b₁⟩ := dvd_coords hp h3 hk₁
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    refine dvd_of_dvd_direction hδ ?_ ?_
    · have := dvd_sub a a₁
      rwa [show α₀.re + δ.re * k - (α₀.re + δ.re * k₁) = δ.re * (k - k₁) by ring] at this
    · have := dvd_sub b b₁
      rwa [show α₀.im + δ.im * k - (α₀.im + δ.im * k₁) = δ.im * (k - k₁) by ring] at this
  · have hc : numClass p = 2 := by simp [numClass, h3]
    by_cases hex2 : ∃ k₂ : ℤ, (p : ℤ) ∣ Q α₀ δ k₂ ∧ ¬ k₂ ≡ k₁ [ZMOD p]
    swap
    · push Not at hex2
      exact ⟨{k₁}, by simp [hc], fun k hk => ⟨k₁, mem_singleton_self _, hex2 k hk⟩⟩
    obtain ⟨k₂, hk₂, hne⟩ := hex2
    refine ⟨{k₁, k₂}, by rw [hc]; exact card_le_two, fun k hk => ?_⟩
    by_cases hk1 : k ≡ k₁ [ZMOD p]
    · exact ⟨k₁, by simp, hk1⟩
    refine ⟨k₂, by simp, ?_⟩
    set A := δ.re ^ 2 + δ.im ^ 2 with hA
    set B := α₀.re * δ.re + α₀.im * δ.im with hB
    have hdiff : ∀ l : ℤ, (p : ℤ) ∣ Q α₀ δ l → ¬ l ≡ k₁ [ZMOD p] →
        (p : ℤ) ∣ A * (l + k₁) + 2 * B := by
      intro l hl hlk
      have e : Q α₀ δ l - Q α₀ δ k₁ = (l - k₁) * (A * (l + k₁) + 2 * B) := by
        rw [Q_eq, Q_eq, hA, hB]
        ring
      have hd := dvd_sub hl hk₁
      rw [e] at hd
      rcases hpi.dvd_or_dvd hd with h4 | h4
      · exact absurd ((Int.modEq_iff_dvd.2 h4).symm) hlk
      · exact h4
    have d1 := hdiff k hk hk1
    have d2 := hdiff k₂ hk₂ hne
    have d3 : (p : ℤ) ∣ A * (k - k₂) := by
      have := dvd_sub d1 d2
      rwa [show A * (k + k₁) + 2 * B - (A * (k₂ + k₁) + 2 * B) = A * (k - k₂) by ring] at this
    rcases hpi.dvd_or_dvd d3 with h4 | h4
    · exfalso
      have h5 : (p : ℤ) ∣ 2 * B := by
        have := dvd_sub d1 (h4.mul_right (k + k₁))
        rwa [add_sub_cancel_left] at this
      rcases hpi.dvd_or_dvd h5 with h6 | h6
      · have h7 : p ∣ 2 := by exact_mod_cast h6
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h7)
      · exact not_all_dvd hδ h hp h4 h6
    · exact (Int.modEq_iff_dvd.2 h4).symm

/-- Marked classes for the progression `i₀ + 2 x`. -/
theorem exists_marked {α₀ δ : GaussianInt} (hδ : IsCoprime δ.re δ.im) (h : IsCoprime α₀ δ)
    (i₀ : ℤ) : ∃ R : ℕ → Finset ℤ, (∀ p, #(R p) ≤ numClass p) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ x : ℤ, (p : ℤ) ∣ Q α₀ δ (i₀ + 2 * x) → Marked R p x := by
  classical
  have key : ∀ p : ℕ, ∃ R : Finset ℤ, #R ≤ numClass p ∧ (p.Prime → p ≠ 2 → ∀ x : ℤ,
      (p : ℤ) ∣ Q α₀ δ (i₀ + 2 * x) → ∃ r ∈ R, x ≡ r [ZMOD p]) := by
    intro p
    by_cases hp : p.Prime ∧ p ≠ 2
    swap
    · exact ⟨∅, by simp, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
    obtain ⟨R, hR, hk⟩ := exists_classes hδ h hp.1 hp.2
    refine ⟨R.image fun r => (r - i₀) * ((p / 2 : ℕ) + 1), card_image_le.trans hR,
      fun _ _ x hx => ?_⟩
    obtain ⟨r, hr, hxr⟩ := hk _ hx
    refine ⟨_, mem_image_of_mem _ hr, ?_⟩
    have hodd : p = 2 * (p / 2) + 1 := by
      rcases hp.1.eq_two_or_odd with h4 | h4
      · exact absurd h4 hp.2
      · omega
    obtain ⟨w, hw⟩ := (Int.modEq_iff_dvd.1 hxr)
    rw [Int.modEq_iff_dvd]
    have hz : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hodd
    refine ⟨w * ((p / 2 : ℕ) + 1) + x, ?_⟩
    linear_combination (((p / 2 : ℕ) : ℤ) + 1) * hw - x * hz
  choose R hR using key
  exact ⟨R, fun p => (hR p).1, fun p hp h2 x hx => (hR p).2 hp h2 x hx⟩

/-- Integers all of whose primes are `3 mod 4` and do not divide `D`. -/
def IsInert (D : ℤ) (s : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ s → p % 4 = 3 ∧ ¬ (p : ℤ) ∣ D

theorem IsInert.mul {D : ℤ} {s t : ℕ} (hs : IsInert D s) (ht : IsInert D t) :
    IsInert D (s * t) := fun p hp h => (hp.dvd_mul.1 h).elim (hs p hp) (ht p hp)

theorem IsInert.pow {D : ℤ} {s : ℕ} (hs : IsInert D s) (n : ℕ) : IsInert D (s ^ n) :=
  fun p hp h => hs p hp (hp.dvd_of_dvd_pow h)

theorem isInert_prime {D : ℤ} {q : ℕ} (hq : q.Prime) (h3 : q % 4 = 3) (hD : ¬ (q : ℤ) ∣ D) :
    IsInert D q := fun p hp h => by
  rw [(Nat.prime_dvd_prime_iff_eq hp hq).1 h]
  exact ⟨h3, hD⟩

theorem IsInert.odd {D : ℤ} {s : ℕ} (hs : IsInert D s) : s % 2 = 1 := by
  by_contra h
  have h2 : 2 ∣ s := by omega
  have := (hs 2 Nat.prime_two h2).1
  omega

/-- Shifting an index by an integer of inert primes gives a coprime pair. -/
theorem IsInert.coprime {α₀ δ : GaussianInt} {s : ℕ}
    (hs : IsInert (lineDet α₀ δ) s) (i : ℤ) : IsCoprime (s : ℤ) (Q α₀ δ i) := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  refine Nat.coprime_of_dvd fun p hp hps hpQ => ?_
  obtain ⟨h3, hD⟩ := hs p hp hps
  exact not_dvd_Q hp h3 hD i (Int.natCast_dvd.2 hpQ)

theorem IsInert.shift {α₀ δ : GaussianInt} (h : IsCoprime α₀ δ) {s : ℕ}
    (hs : IsInert (lineDet α₀ δ) s) {i j : ℤ} (hij : j - i = s) :
    IsCoprime (pt α₀ δ i) (pt α₀ δ j) :=
  coprime_of_diff h (hij ▸ hs.coprime i)

end GaussianLine

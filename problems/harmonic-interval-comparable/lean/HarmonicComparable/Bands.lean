import HarmonicComparable.Gap
import HarmonicComparable.Primes
import HarmonicComparable.Asymptotic

set_option autoImplicit false

/-!
# Theorem 11 of the note: the residue conditions of the primes of `(d/2, d]` exclude every `B ≤ d^K`

Suppose `2h ≤ d < B` and `(B + p) mod p^2 ≤ h` for every prime `p` of `(d/2, d]`. With the unit
`s = 6 (K + 1) (log₂ (2 ⌊d/2⌋) + 1)`, the gaps `G_j = s^(ex j)` and the spans `W_j = s G_j`
(`ex 1 = 1`, `ex (j+1) = j (ex j + 1) + 1`), the statement `P(j) : 2 d^(j+1) < B G_j^j` holds for
`j = 1` (`B ≥ p (p - 1)` for a Bertrand prime, `s ≥ 32`) and passes from `j` to `j + 1` for
`j < K`: Lemma 6 supplies `j + 1` primes with gaps `≥ G_j` and spread `≤ W_j`, and Theorem 10
(gap form) then forces `2^(j+2) (2j+3) W_j^(j(j+1)) B > d^(j+2)`, which is `P(j + 1)` since
`G_(j+1)^(j+1) = W_j^(j(j+1)) s^(j+1)` and `s^(j+1) ≥ 2^(j+3) (2j+3)`. `P(K)` contradicts
`B ≤ d^K` once `s^(K ex K) ≤ d`. All conditions "for `d` large" reduce to `C (ℓ + 1)^e ≤ 2^ℓ`
(`poly_le_two_pow`), `ℓ = log₂ (2 ⌊d/2⌋)`.
-/

namespace HarmonicComparable

open Finset Nat

/-- The exponents of the gaps: `ex 1 = 1`, `ex (j + 1) = j (ex j + 1) + 1`. -/
def ex : ℕ → ℕ
  | 0 => 1
  | j + 1 => j * (ex j + 1) + 1

theorem ex_le_succ (j : ℕ) : ex j ≤ ex (j + 1) := by
  cases j with
  | zero => simp [ex]
  | succ j =>
    change ex (j + 1) ≤ (j + 1) * (ex (j + 1) + 1) + 1
    nlinarith

theorem ex_mono : Monotone ex := monotone_nat_of_le_succ ex_le_succ

theorem two_pow_le_thirtytwo_pow (j : ℕ) : 2 ^ (j + 3) * (2 * j + 3) ≤ 32 ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ 32 (j + 1), show j + 1 + 3 = (j + 3) + 1 by ring, pow_succ]
    nlinarith [pow_pos (show (0 : ℕ) < 2 by norm_num) (j + 3)]

/-- **Base of the bands.** -/
theorem band_base (d h B s : ℕ) (hd : 2 ≤ d) (hs : 32 ≤ s) (hh : 2 * h ≤ d)
    (hres : ∀ p, p.Prime → d < 2 * p → p ≤ d → (B + p) % p ^ 2 ≤ h) :
    2 * d ^ (1 + 1) < B * (s ^ ex 1) ^ 1 := by
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (d / 2) (by omega)
  have h2p : d < 2 * p := by omega
  have hpd : p ≤ d := by omega
  have hr := hres p hp h2p hpd
  have hpp : p ^ 2 ≤ B + p := by
    by_contra hlt
    push Not at hlt
    rw [Nat.mod_eq_of_lt hlt] at hr
    omega
  have hex1 : ex 1 = 1 := rfl
  rw [hex1, pow_one, pow_one]
  have e1 : d * d < (2 * p) * (2 * p) := Nat.mul_self_lt_mul_self h2p
  have e2 : 8 * p ^ 2 ≤ 32 * B := by nlinarith [hp.two_le]
  have e3 : 32 * B ≤ B * s := by rw [mul_comm B s]; exact Nat.mul_le_mul_right _ hs
  have e4 : 2 * p * (2 * p) = 4 * p ^ 2 := by ring
  have e5 : d ^ (1 + 1) = d * d := by ring
  rw [e5]
  omega

/-- **The step of the bands.** -/
theorem band_step (d h B s n j : ℕ) (hn : n = d / 2) (hs : 32 ≤ s) (hh : 2 * h ≤ d)
    (hdB : d ≤ B)
    (hres : ∀ p, p.Prime → d < 2 * p → p ≤ d → (B + p) % p ^ 2 ≤ h)
    (hsup : (n / s ^ (ex j + 1) + 1) * (j * s ^ ex j) < (bertrandPrimes n).card)
    (hlow : 2 * d ^ (j + 1) < B * (s ^ ex j) ^ j) :
    2 * d ^ (j + 1 + 1) < B * (s ^ ex (j + 1)) ^ (j + 1) := by
  have hs1 : 1 ≤ s := by omega
  obtain ⟨S, hSc, hSp, hSg, hSw⟩ := exists_spread_primes n (s ^ (ex j + 1)) (s ^ ex j) j
    (Nat.one_le_pow _ _ hs1) (Nat.one_le_pow _ _ hs1) hsup
  by_contra hge
  push Not at hge
  refine dd_gap S j d h B (s ^ ex j) (s ^ (ex j + 1)) hSc
    (fun x hx => by have := hSp x hx; omega) (Nat.one_le_pow _ _ hs1) hSg hSw hh hdB
    (fun x hx => by
      have := hSp x hx
      exact hres x this.1 (by omega) (by omega)) hlow ?_
  have hexp : (s ^ ex (j + 1)) ^ (j + 1)
      = (s ^ (ex j + 1)) ^ (j * (j + 1)) * s ^ (j + 1) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    simp only [ex]
    ring
  rw [hexp] at hge
  have hsj : 2 ^ (j + 3) * (2 * j + 3) ≤ s ^ (j + 1) :=
    (two_pow_le_thirtytwo_pow j).trans (Nat.pow_le_pow_left hs _)
  set Q := 2 ^ (j + 2) * (2 * j + 3) * (s ^ (ex j + 1)) ^ (j * (j + 1)) * B with hQ
  have h1 : Q * s ^ (j + 1) ≤ d ^ (j + 2) * s ^ (j + 1) := by
    calc Q * s ^ (j + 1)
        = 2 ^ (j + 2) * (2 * j + 3) * (B * ((s ^ (ex j + 1)) ^ (j * (j + 1)) * s ^ (j + 1))) := by
          rw [hQ]; ring
      _ ≤ 2 ^ (j + 2) * (2 * j + 3) * (2 * d ^ (j + 1 + 1)) := Nat.mul_le_mul_left _ hge
      _ = d ^ (j + 2) * (2 ^ (j + 3) * (2 * j + 3)) := by ring
      _ ≤ d ^ (j + 2) * s ^ (j + 1) := Nat.mul_le_mul_left _ hsj
  exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))

/-- **Supply condition.** With `s = 6 (K + 1) L`, `2n < 2^L`, `24 L ≤ √(2n)`, `W ≤ n` and `j < K`,
the block condition of Lemma 6 holds. -/
theorem supply_ok (n K L j G : ℕ) (hjK : j < K) (hL1 : 1 ≤ L) (hL : 2 * n < 2 ^ L)
    (hn2 : 2 < n) (hsq : 24 * L ≤ sqrt (2 * n))
    (hW : 6 * (K + 1) * L * G ≤ n) :
    (n / (6 * (K + 1) * L * G) + 1) * (j * G) < (bertrandPrimes n).card := by
  have hden := card_primes_density n L hn2 hL
  set u := sqrt (2 * n) with hu
  set P := (bertrandPrimes n).card with hP
  set s := 6 * (K + 1) * L with hs
  have huu : u * u ≤ 2 * n := Nat.sqrt_le _
  have hu1 : 1 ≤ u := le_trans (by omega) hsq
  -- `6 L (u + 1) ≤ n`
  have h6 : 6 * L * (u + 1) ≤ n := by nlinarith
  -- `6 L P ≥ 3 n`
  have hLP : 3 * n ≤ 6 * (L * P) := by
    have e : L * (u + 1 + P) = L * (u + 1) + L * P := by ring
    have e2 : 6 * L * (u + 1) = 6 * (L * (u + 1)) := by ring
    omega
  -- the block count
  set W := s * G with hWd
  set q := n / W with hq
  have hqW : q * W ≤ n := Nat.div_mul_le_self n W
  have hleft : (q + 1) * (j * G) * s ≤ 2 * K * n := by
    have e : (q + 1) * (j * G) * s = j * (q * W) + j * W := by rw [hWd]; ring
    rw [e]
    have h1 : j * (q * W) ≤ j * n := Nat.mul_le_mul_left _ hqW
    have h2 : j * W ≤ j * n := Nat.mul_le_mul_left _ hW
    have h3 : j * n ≤ K * n := Nat.mul_le_mul_right _ hjK.le
    nlinarith
  have hright : 3 * (K + 1) * n ≤ P * s := by
    have e : P * s = (K + 1) * (6 * (L * P)) := by rw [hs]; ring
    rw [e]
    nlinarith
  have hlt : (q + 1) * (j * G) * s < P * s := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **Theorem 11.** For every `K` there is `D` such that for `d ≥ D`, `2 h ≤ d < B ≤ d^K`, some
prime `p` of `(d/2, d]` has `(B + p) mod p^2 > h`. -/
theorem band_exclusion (K : ℕ) : ∃ D : ℕ, ∀ d h B : ℕ, D ≤ d → 2 * h ≤ d → d < B →
    B ≤ d ^ K → (∀ p, p.Prime → d < 2 * p → p ≤ d → (B + p) % p ^ 2 ≤ h) → False := by
  set M := K * ex K + ex K + 1 with hM
  obtain ⟨L₁, hL₁⟩ := poly_le_two_pow 576 2
  obtain ⟨L₂, hL₂⟩ := poly_le_two_pow (2 * (6 * (K + 1)) ^ M) M
  set L₀ := L₁ + L₂ + 5 with hL₀
  refine ⟨2 ^ L₀ + 8, fun d h B hD hh hdB hBK hres => ?_⟩
  have h32 : 32 ≤ 2 ^ L₀ :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 5 ≤ L₀))
  set n := d / 2 with hn
  set x := 2 * n with hx
  have hx0 : 2 ^ L₀ ≤ x := by omega
  have hxne : x ≠ 0 := by omega
  set ℓ := Nat.log 2 x with hℓ
  have hℓ0 : L₀ ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) hx0
  have hpow : 2 ^ ℓ ≤ x := Nat.pow_log_le_self 2 hxne
  have hlt : x < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  set L := ℓ + 1 with hLd
  set s := 6 * (K + 1) * L with hs
  have hs32 : 32 ≤ s := by
    have : 6 ≤ L := by omega
    nlinarith
  have hsq : 24 * L ≤ sqrt x := by
    rw [Nat.le_sqrt]
    have := hL₁ ℓ (by omega)
    nlinarith
  have hsM : s ^ M ≤ n := by
    have h1 := hL₂ ℓ (by omega)
    have e : s ^ M = (6 * (K + 1)) ^ M * (ℓ + 1) ^ M := by rw [hs, mul_pow]
    nlinarith
  have hn2 : 2 < n := by omega
  rcases Nat.eq_zero_or_pos K with hK0 | hK1
  · rw [hK0, pow_zero] at hBK
    omega
  have hstep : ∀ j, 1 ≤ j → j ≤ K → 2 * d ^ (j + 1) < B * (s ^ ex j) ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact band_base d h B s (by omega) hs32 hh hres
    | succ j hj ih =>
      intro hjK
      refine band_step d h B s n j hn hs32 hh hdB.le hres ?_ (ih (by omega))
      have hexK : ex j ≤ ex K := ex_mono (by omega)
      have hW : s ^ (ex j + 1) ≤ n :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hsM
      have e : s ^ (ex j + 1) = 6 * (K + 1) * L * s ^ ex j := by rw [pow_succ, hs]; ring
      rw [e] at hW ⊢
      exact supply_ok n K L j (s ^ ex j) (by omega) (by omega) hlt hn2 hsq hW
  have hK := hstep K hK1 le_rfl
  have hsK : s ^ (K * ex K) ≤ n :=
    (Nat.pow_le_pow_right (by omega) (by omega : K * ex K ≤ M)).trans hsM
  have hfin : B * (s ^ ex K) ^ K ≤ d ^ K * d := by
    rw [← pow_mul, mul_comm (ex K) K]
    exact Nat.mul_le_mul hBK (hsK.trans (by omega))
  rw [pow_succ] at hK
  omega

end HarmonicComparable

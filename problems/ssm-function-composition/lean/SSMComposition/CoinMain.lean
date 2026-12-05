import SSMComposition.CoinCount
import SSMComposition.CoinTrace
import SSMComposition.Width

set_option autoImplicit false

/-!
# Internal randomness helps
-/

namespace SSMComposition

open Coin

/-- The randomised construction. -/
theorem coin_upper (L N r : ℕ) (hL : 1 ≤ L) (hN : 1 ≤ N) (hr : 3 * N ≤ r * (L * (L + 1))) :
    HasRandomDiagonal L (2 * r + 2) (Nat.log 2 N + 1) (composition N L) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hcard : (natSet (N + 1)).card ≤ 2 ^ (Nat.log 2 N + 1) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_range]
    exact Nat.lt_pow_succ_log_self (by omega) N
  have h0 : (0 : ℝ) ∈ natSet (N + 1) := zero_mem_natSet (by omega)
  have h1 : (1 : ℝ) ∈ natSet (N + 1) := one_mem_natSet (by omega)
  have e : Reg r ≃ Fin (2 * r + 2) :=
    Fintype.equivFinOfCardEq (by simp [add_comm])
  refine Machine.hasRandomDiagonal (Ω := Fin L → Fin N) (fun ω => machine (r := r) ω) L
    (0, 0, 0) e (composition N L) (Nat.log 2 N + 1) (natSet (N + 1)) hcard h0 h1
    (fun ω I ℓ s k ρ ρ' => ?_) (fun ω I ℓ s k ρ => ?_) (fun ω ℓ t w ρ ρ' hρ => ?_)
    (fun w => (w.2.1 : ℕ) - 1) fun I => ?_
  · have hm := lin_mem ω ((composition N L).stream I) ℓ s ρ ρ' k
    rcases hm with hm | hm
    · exact Set.mem_of_eq_of_mem (s := (natSet (N + 1) : Set ℝ)) (by convert hm) h0
    · exact Set.mem_of_eq_of_mem (s := (natSet (N + 1) : Set ℝ)) (by convert hm) h1
  · obtain ⟨n, hn, h⟩ := aff_mem ω ((composition N L).stream I) ℓ s ρ k
    exact Set.mem_of_eq_of_mem (s := (natSet (N + 1) : Set ℝ)) h (natCast_mem_natSet (by omega))
  · simp [machine, erase, hρ.symm]
  · refine le_trans (le_of_eq ?_) ((two_thirds hN hr (compositionPointer I)
      (compositionPointer_lt I)).trans ?_)
    · simp
    · refine Nat.mul_le_mul le_rfl (Finset.card_le_card fun ω hω => ?_)
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hω).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        answer_of_hit ω I hL ⟨i, i.2, (hit_iff ω I i).mpr hi⟩⟩

/-- The deterministic lower bounds at `K = L`. -/
theorem deterministic_lower {L N d m p : ℕ} (S : SSM L d m) (hL : 1 ≤ L)
    (hS : Solves S (composition N L)) (hp : HasPrecision S (composition N L) p) :
    N ≤ 2 * L * (d ^ 2 + d) * p + 1 ∧ (S.IsDiagonal → N ≤ 4 * L * d * p + 1) :=
  ⟨main_depth L L N d m p S hL le_rfl hS hp, fun hd => diagonal_lower S hd hL le_rfl hS hp⟩

/-- Randomised against deterministic diagonal SSMs. -/
theorem diagonal_gap (L N : ℕ) (hL : 1 ≤ L) (hN : 2 ≤ N) (hLN : L ^ 2 ≤ N) : ∃ d p : ℕ,
    HasRandomDiagonal L d p (composition N L) ∧
      ∀ (d' m' p' : ℕ) (S : SSM L d' m'), S.IsDiagonal → Solves S (composition N L) →
        HasPrecision S (composition N L) p' →
          L * (d * p) ≤ 80 * (Nat.log 2 N + 1) * (d' * p') := by
  set q := 3 * N / (L * (L + 1)) with hq
  have hpos : 0 < L * (L + 1) := by positivity
  have h1 : q * (L * (L + 1)) ≤ 3 * N := Nat.div_mul_le_self _ _
  have h2 : 3 * N ≤ (q + 1) * (L * (L + 1)) := by
    rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add hpos).le
  refine ⟨2 * (q + 1) + 2, Nat.log 2 N + 1, coin_upper L N (q + 1) hL (by omega) h2, ?_⟩
  intro d' m' p' S hd hS hp
  have h3 := (deterministic_lower S hL hS hp).2 hd
  have h4 : L * (2 * (q + 1) + 2) ≤ 80 * (d' * p') := by
    have h5 : L * (L * (2 * (q + 1) + 2)) ≤ L * (80 * (d' * p')) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h5 (by omega)
  calc L * ((2 * (q + 1) + 2) * (Nat.log 2 N + 1))
      = (Nat.log 2 N + 1) * (L * (2 * (q + 1) + 2)) := by ring
    _ ≤ (Nat.log 2 N + 1) * (80 * (d' * p')) := Nat.mul_le_mul le_rfl h4
    _ = _ := by ring

/-- Randomised diagonal SSMs of dimension `8` against all deterministic SSMs. -/
theorem unbounded_gap (C : ℕ) : ∃ L N p : ℕ, 1 ≤ L ∧ 1 ≤ N ∧
    HasRandomDiagonal L 8 p (composition N L) ∧
      ∀ (d' m' p' : ℕ) (S : SSM L d' m'), Solves S (composition N L) →
        HasPrecision S (composition N L) p' →
          C * (8 * p) < d' * p' ∧ C * (8 ^ 2 * p) < d' ^ 2 * p' := by
  set a := 256 * C + 1 with ha
  have hk : 8 * (C * (8 * (8 * a + 1))) ^ 2 < 2 ^ (4 * a) ∧
      8 * (C * (64 * (8 * a + 1))) < 2 ^ (4 * a) := by
    have h1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    have h2 : (a + 1) ^ 4 ≤ 2 ^ (4 * a) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left h1 4
    have h3 : 8 * a + 1 ≤ 8 * (a + 1) := by omega
    have h4 : 256 * C ≤ a + 1 := by omega
    constructor
    · have h5 : (C * (8 * (8 * a + 1))) ≤ C * (64 * (a + 1)) := Nat.mul_le_mul le_rfl (by omega)
      have h6 := Nat.pow_le_pow_left h5 2
      have h7 : (256 * C) ^ 2 ≤ (a + 1) ^ 2 := Nat.pow_le_pow_left h4 2
      have h8 := Nat.mul_le_mul h7 (le_refl ((a + 1) ^ 2))
      have h9 : 0 < (a + 1) ^ 4 := by positivity
      nlinarith
    · have h5 : 8 * (C * (64 * (8 * a + 1))) ≤ 16 * ((256 * C) * (a + 1)) := by nlinarith
      have h6 := Nat.mul_le_mul h4 (le_refl (a + 1))
      have h7 : 16 * (a + 1) ^ 2 < (a + 1) ^ 4 ∨ C = 0 := by
        by_cases hC : C = 0
        · exact Or.inr hC
        · left
          have : 258 ≤ a + 1 := by omega
          have h8 := Nat.pow_le_pow_left this 2
          have h9 : 0 < (a + 1) ^ 2 := by positivity
          nlinarith
      rcases h7 with h7 | h7
      · nlinarith
      · rw [h7]
        simp
  set L := 2 ^ (4 * a) with hLdef
  have hL : 1 ≤ L := Nat.one_le_two_pow
  refine ⟨L, L ^ 2, 8 * a + 1, hL, Nat.one_le_pow _ _ hL, ?_, ?_⟩
  · have h := coin_upper L (L ^ 2) 3 hL (Nat.one_le_pow _ _ hL) (by nlinarith)
    have hlog : Nat.log 2 (L ^ 2) = 8 * a := by
      rw [hLdef, ← pow_mul, Nat.log_pow (by omega)]
      ring
    rwa [hlog] at h
  · intro d' m' p' S hS hp
    have h1 := (deterministic_lower S hL hS hp).1
    have h2 : d' ≤ d' ^ 2 := Nat.le_self_pow (by omega) d'
    have h3 : L ≤ 4 * (d' ^ 2 * p') + 1 := by
      have h4 : (d' ^ 2 + d') * p' ≤ 2 * (d' ^ 2 * p') := by nlinarith
      have h5 : L * L ≤ L * (4 * (d' ^ 2 * p') + 1) := by nlinarith
      exact Nat.le_of_mul_le_mul_left h5 (by omega)
    have h16 : 16 ≤ L := by
      have : 2 ^ 4 ≤ 2 ^ (4 * a) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h4 : L ≤ 8 * (d' ^ 2 * p') := by omega
    refine ⟨?_, ?_⟩
    · have h5 : d' ^ 2 * p' ≤ (d' * p') ^ 2 := by
        rw [mul_pow]
        exact Nat.mul_le_mul le_rfl (Nat.le_self_pow (by omega) p')
      have h6 : (C * (8 * (8 * a + 1))) ^ 2 < (d' * p') ^ 2 := by omega
      exact lt_of_pow_lt_pow_left₀ 2 (by omega) h6
    · have := hk.2
      rw [show (8 : ℕ) ^ 2 = 64 by norm_num]
      omega

theorem main_randomness : RandomnessHelpsStatement :=
  ⟨coin_upper, fun _ _ _ _ _ S hL hS hp => deterministic_lower S hL hS hp, diagonal_gap,
    unbounded_gap⟩

end SSMComposition

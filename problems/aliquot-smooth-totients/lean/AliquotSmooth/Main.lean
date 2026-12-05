import AliquotSmooth.Density
import AliquotSmooth.Decomp

/-!
# The main theorem

Choose `J` with `2 ^ (-J) ≤ κ / 12`, `δ = κ / 96` and `η = δ / (8 J)`. Below `N`, the integers
whose sum of proper divisors is an `N ^ (2 η)`-smooth totient lie in six pieces of total size at
most `κ N`.
-/

set_option autoImplicit false

open Finset Filter

namespace AliquotSmooth

/-- A constant is eventually below a positive multiple of `N`. -/
theorem ev_const_le_mul {ε : ℝ} (hε : 0 < ε) (c : ℝ) : ∀ᶠ N : ℕ in atTop, c ≤ ε * N := by
  have h : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (c / ε)] with N hN
  rw [div_le_iff₀ hε] at hN
  linarith

/-- `log₂` through the real logarithm. -/
theorem natLog_le {N : ℕ} (hN : 1 ≤ N) : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
  have h1 := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have h2 : ((2 : ℝ)) ^ Nat.log 2 N ≤ N := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rwa [Real.log_pow] at h3

/-- The length of the exponent range is at most a small power of `N`. -/
theorem length_le {J N : ℕ} {t : ℝ} (ht : 0 < t) (hN : 1 ≤ N) :
    ((J + 2 * Nat.log 2 N + 2 : ℕ) : ℝ) ≤ (J + 2 + 2 / (t * Real.log 2)) * (N : ℝ) ^ t := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hxt : 1 ≤ (N : ℝ) ^ t := Real.one_le_rpow hx1 ht.le
  have h1 := natLog_le hN
  have h2 : Real.log N * t ≤ (N : ℝ) ^ t := by
    have := Real.log_le_rpow_div (Nat.cast_nonneg N) ht
    rwa [le_div_iff₀ ht] at this
  have h3 : (Nat.log 2 N : ℝ) ≤ (N : ℝ) ^ t / (t * Real.log 2) := by
    rw [le_div_iff₀ (mul_pos ht hl2)]
    calc (Nat.log 2 N : ℝ) * (t * Real.log 2) = (Nat.log 2 N : ℝ) * Real.log 2 * t := by ring
      _ ≤ Real.log N * t := mul_le_mul_of_nonneg_right h1 ht.le
      _ ≤ _ := h2
  push_cast
  have e : (J + 2 + 2 / (t * Real.log 2)) * (N : ℝ) ^ t =
      (J + 2) * (N : ℝ) ^ t + 2 * ((N : ℝ) ^ t / (t * Real.log 2)) := by ring
  rw [e]
  have h4 : ((J : ℝ) + 2) ≤ (J + 2) * (N : ℝ) ^ t := le_mul_of_one_le_right (by positivity) hxt
  linarith

/-- The `N ^ δ`-smooth integers below `N`. -/
theorem smooth_le {N K : ℕ} {δ : ℝ} (hK : 1 ≤ K) (hKN : K * K + 2 ≤ N)
    (hy : 1 ≤ ⌊(N : ℝ) ^ δ⌋₊) :
    (#(smoothBelow N ⌊(N : ℝ) ^ δ⌋₊) : ℝ) ≤
      N / K + 1 + 4 * δ * N + 4 * (Real.log 4 * (N / Real.log N)) := by
  have hKN' : K < N := by
    have h1 := Nat.le_mul_self K
    generalize K * K = s at h1 hKN
    omega
  have h := card_smooth_le hy hK hKN'
  have hx2 : (2 : ℝ) ≤ N := by exact_mod_cast (Nat.le_add_left 2 _).trans hKN
  have hx0 : (0 : ℝ) < N := by linarith
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hKK : (K : ℝ) * K ≤ N := by exact_mod_cast (Nat.le_add_right _ 2).trans hKN
  have hlogK : 2 * Real.log K ≤ Real.log N := by
    have := Real.log_le_log (by positivity) hKK
    rw [Real.log_mul hK0.ne' hK0.ne'] at this
    linarith
  have hlogNK : Real.log N / 2 ≤ Real.log ((N : ℝ) / K) := by
    rw [Real.log_div hx0.ne' hK0.ne']
    linarith
  have hy1 : (1 : ℝ) ≤ ⌊(N : ℝ) ^ δ⌋₊ := by exact_mod_cast hy
  have hyl : Real.log (⌊(N : ℝ) ^ δ⌋₊ : ℝ) ≤ δ * Real.log N := by
    have h1 : (⌊(N : ℝ) ^ δ⌋₊ : ℝ) ≤ (N : ℝ) ^ δ := Nat.floor_le (by positivity)
    calc Real.log (⌊(N : ℝ) ^ δ⌋₊ : ℝ) ≤ Real.log ((N : ℝ) ^ δ) :=
          Real.log_le_log (by linarith) h1
      _ = δ * Real.log N := Real.log_rpow hx0 δ
  have hy0 : 0 ≤ Real.log (⌊(N : ℝ) ^ δ⌋₊ : ℝ) := Real.log_nonneg hy1
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h5 : 2 * N * (Real.log (⌊(N : ℝ) ^ δ⌋₊ : ℝ) + Real.log 4) / Real.log ((N : ℝ) / K) ≤
      2 * N * (δ * Real.log N + Real.log 4) / (Real.log N / 2) :=
    div_le_div₀ (mul_nonneg (by positivity) (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity) hlogNK
  have h6 : 2 * N * (δ * Real.log N + Real.log 4) / (Real.log N / 2) =
      4 * δ * N + 4 * (Real.log 4 * (N / Real.log N)) := by
    field_simp
    ring
  linarith

/-- The last piece: at most a constant times `N ^ (1 - δ / 2)`. -/
theorem rest_le {J N : ℕ} {δ η t : ℝ} (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (ht : 0 < t)
    (hsum : 2 * η * J + t * (J + 1) = δ / 2) (hN : 1 ≤ N) :
    (((N / (⌊(N : ℝ) ^ δ⌋₊ + 1) + 1) *
      #(built ⌊((N : ℝ) * N) ^ η⌋₊ (J + 2 * Nat.log 2 N + 2) J) : ℕ) : ℝ) ≤
      4 * 3 ^ J * (J + 2 + 2 / (t * Real.log 2)) ^ (J + 1) * (N : ℝ) ^ (1 - δ / 2) := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < N := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = J + 2 + 2 / (t * Real.log 2) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact add_nonneg (by positivity) (div_nonneg zero_le_two (mul_nonneg ht.le hl2.le))
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = J + 2 * Nat.log 2 N + 2 := ⟨_, rfl⟩
  have hLA : (L : ℝ) ≤ A * (N : ℝ) ^ t := by
    rw [hL, hA]
    exact length_le ht hN
  have hL1 : (1 : ℝ) ≤ L := by
    have : 1 ≤ L := by omega
    exact_mod_cast this
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (N : ℝ) ^ (2 * η) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by
    rw [hP]
    exact Real.one_le_rpow hx1 (by linarith)
  obtain ⟨y2, hy2⟩ : ∃ y2 : ℕ, y2 = ⌊((N : ℝ) * N) ^ η⌋₊ := ⟨_, rfl⟩
  have hy2P : (y2 : ℝ) ≤ P := by
    have h := Nat.floor_le (by positivity : (0 : ℝ) ≤ ((N : ℝ) * N) ^ η)
    have e : ((N : ℝ) * N) ^ η = P := by
      rw [hP, Real.mul_rpow hx0.le hx0.le, ← Real.rpow_add hx0]
      congr 1
      ring
    rw [← hy2, e] at h
    exact h
  obtain ⟨y1, hy1⟩ : ∃ y1 : ℕ, y1 = ⌊(N : ℝ) ^ δ⌋₊ := ⟨_, rfl⟩
  have hi : ((N / (y1 + 1) : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (1 - δ) := by
    have h1 : ((N / (y1 + 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((y1 : ℝ) + 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := N) (n := y1 + 1)
      push_cast at this
      exact this
    have h2 : (N : ℝ) ^ δ < (y1 : ℝ) + 1 := by
      rw [hy1]
      exact Nat.lt_floor_add_one _
    have h3 : (N : ℝ) / ((y1 : ℝ) + 1) ≤ (N : ℝ) ^ (1 - δ) := by
      rw [Real.rpow_sub hx0, Real.rpow_one]
      exact div_le_div_of_nonneg_left hx0.le (Real.rpow_pos_of_pos hx0 δ) h2.le
    have h4 : 1 ≤ (N : ℝ) ^ (1 - δ) := Real.one_le_rpow hx1 (by linarith)
    linarith
  have hB : (#(built y2 L J) : ℝ) ≤ 2 * 3 ^ J * P ^ J * (A * (N : ℝ) ^ t) ^ (J + 1) := by
    have h3 : 1 + ((y2 : ℝ) + 1) * L ≤ 3 * P * L := by nlinarith
    calc (#(built y2 L J) : ℝ) ≤ ((L : ℝ) + 1) * (1 + ((y2 : ℝ) + 1) * L) ^ J := by
          exact_mod_cast card_built_le y2 L J
      _ ≤ (2 * L) * (3 * P * L) ^ J :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) h3 J) (by positivity)
            (by positivity)
      _ = 2 * 3 ^ J * P ^ J * (L : ℝ) ^ (J + 1) := by ring
      _ ≤ 2 * 3 ^ J * P ^ J * (A * (N : ℝ) ^ t) ^ (J + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLA _)
            (mul_nonneg (by positivity) (pow_nonneg (by linarith) J))
  have hexp : (N : ℝ) ^ (1 - δ) * P ^ J * ((N : ℝ) ^ t) ^ (J + 1) = (N : ℝ) ^ (1 - δ / 2) := by
    rw [hP, ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0,
      ← Real.rpow_add hx0]
    congr 1
    push_cast
    linarith
  rw [← hy1, ← hy2, ← hL, ← hA]
  calc (((N / (y1 + 1) + 1) * #(built y2 L J) : ℕ) : ℝ)
      = (((N / (y1 + 1) : ℕ) : ℝ) + 1) * (#(built y2 L J) : ℝ) := by push_cast; ring
    _ ≤ (2 * (N : ℝ) ^ (1 - δ)) * (2 * 3 ^ J * P ^ J * (A * (N : ℝ) ^ t) ^ (J + 1)) :=
        mul_le_mul hi hB (by positivity) (by positivity)
    _ = 4 * 3 ^ J * A ^ (J + 1) * ((N : ℝ) ^ (1 - δ) * P ^ J * ((N : ℝ) ^ t) ^ (J + 1)) := by
        ring
    _ = 4 * 3 ^ J * A ^ (J + 1) * (N : ℝ) ^ (1 - δ / 2) := by rw [hexp]

open Classical in
/-- The statement for `κ ≤ 1`. -/
theorem main_le {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) : ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N : ℕ,
    N₀ ≤ N → (#{n ∈ range N | aliquot n ∈ smoothTotients η} : ℝ) ≤ κ * N := by
  obtain ⟨J0, hJ0⟩ := pow_unbounded_of_one_lt (12 / κ) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨J, hJdef⟩ : ∃ J, J = max J0 1 := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J := hJdef ▸ le_max_right _ _
  have hJ : 12 / κ ≤ (2 : ℝ) ^ J :=
    hJ0.le.trans (pow_le_pow_right₀ one_le_two (hJdef ▸ le_max_left _ _))
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hJ0' : (J : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos hJr).ne'
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = κ / 96 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδdef]; linarith
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = δ / (8 * J) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; exact div_pos hδ (by linarith)
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = δ / (4 * (J + 1)) := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htdef]; exact div_pos hδ (by linarith)
  have hsum : 2 * η * J + t * (J + 1) = δ / 2 := by
    rw [hηdef, htdef]
    field_simp
    ring
  have hθ : 0 < κ / (12 * J) := div_pos hκ (by linarith)
  choose C hC using fun j => density_few_simple hθ j
  obtain ⟨K, hKdef⟩ : ∃ K, K = ⌈24 / κ⌉₊ := ⟨_, rfl⟩
  have hK : 24 / κ ≤ K := hKdef ▸ Nat.le_ceil _
  have h24 : (1 : ℝ) ≤ 24 / κ := by rw [le_div_iff₀ hκ]; linarith
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := h24.trans hK
    exact_mod_cast this
  obtain ⟨m, hmdef⟩ : ∃ m, m = ⌈12 / κ⌉₊ := ⟨_, rfl⟩
  have hm : 12 / κ ≤ m := hmdef ▸ Nat.le_ceil _
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 4 * 3 ^ J * (J + 2 + 2 / (t * Real.log 2)) ^ (J + 1) :=
    ⟨_, rfl⟩
  have hκ12 : 0 < κ / 12 := by linarith
  have ev : ∀ᶠ N : ℕ in atTop, K * K + 2 ≤ N ∧ m * m ≤ N ∧
      3 + ∑ j ∈ range J, C j ≤ κ / 12 * N ∧ 96 * Real.log 4 / κ ≤ Real.log N ∧
      12 / κ + 1 ≤ (N : ℝ) ^ δ ∧ D / (κ / 12) ≤ (N : ℝ) ^ (δ / 2) := by
    have hc : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
    have e4 := (Real.tendsto_log_atTop.comp hc).eventually_ge_atTop (96 * Real.log 4 / κ)
    have e5 := ((tendsto_rpow_atTop hδ).comp hc).eventually_ge_atTop (12 / κ + 1)
    have e6 := ((tendsto_rpow_atTop (half_pos hδ)).comp hc).eventually_ge_atTop (D / (κ / 12))
    filter_upwards [eventually_ge_atTop (K * K + 2), eventually_ge_atTop (m * m),
      ev_const_le_mul hκ12 (3 + ∑ j ∈ range J, C j), e4, e5, e6] with N a b c d e f
    exact ⟨a, b, c, d, e, f⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ev
  refine ⟨η, hη, N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hN₀ N hN
  have hN2 : 2 ≤ N := (Nat.le_add_left 2 (K * K)).trans h1
  have hN1 : 1 ≤ N := by omega
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  obtain ⟨y1, hy1def⟩ : ∃ y1 : ℕ, y1 = ⌊(N : ℝ) ^ δ⌋₊ := ⟨_, rfl⟩
  obtain ⟨y2, hy2def⟩ : ∃ y2 : ℕ, y2 = ⌊((N : ℝ) * N) ^ η⌋₊ := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = J + 2 * Nat.log 2 N + 2 := ⟨_, rfl⟩
  have hy1 : 12 / κ ≤ (y1 : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ δ)
    rw [← hy1def] at this
    linarith
  have h12 : (12 : ℝ) ≤ 12 / κ := by rw [le_div_iff₀ hκ]; linarith
  have hy1' : 1 ≤ y1 := by
    have : (1 : ℝ) ≤ y1 := by linarith
    exact_mod_cast this
  have hY2 : ∀ p : ℕ, (p : ℝ) ≤ ((N : ℝ) * N) ^ η → p ≤ y2 := fun p hp => by
    rw [hy2def]
    exact Nat.le_floor hp
  have hL : 2 ^ J * (N * N) ≤ 2 ^ L := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    have : N * N ≤ 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) := Nat.mul_le_mul h.le h.le
    calc 2 ^ J * (N * N) ≤ 2 ^ J * (2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1)) :=
          Nat.mul_le_mul_left _ this
      _ = 2 ^ L := by
          rw [hLdef, ← pow_add, ← pow_add]
          congr 1
          omega
  have hP := card_le_pieces N J y1 y2 L η hη.le hY2 hL
  have h4' : 96 * Real.log 4 ≤ Real.log N * κ := (div_le_iff₀ hκ).1 h4
  have hq : Real.log 4 * ((N : ℝ) / Real.log N) ≤ κ / 96 * N := by
    rw [mul_div_assoc', div_le_iff₀ hlogN]
    linarith only [mul_le_mul_of_nonneg_left h4' hx0.le]
  -- the pieces
  have b0 : (#{n ∈ range N | 2 ^ J ∣ n} : ℝ) ≤ κ / 12 * N + 1 := by
    have h := card_multiples_le N (2 ^ J) (by positivity)
    have h' : ((N / 2 ^ J : ℕ) : ℝ) ≤ (N : ℝ) / 2 ^ J := by
      have := Nat.cast_div_le (α := ℝ) (m := N) (n := 2 ^ J)
      push_cast at this
      exact this
    have h'' : (N : ℝ) / 2 ^ J ≤ κ / 12 * N := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hκ] at hJ
      linarith only [mul_le_mul_of_nonneg_left hJ hx0.le]
    have : (#{n ∈ range N | 2 ^ J ∣ n} : ℝ) ≤ ((N / 2 ^ J : ℕ) : ℝ) + 1 := by exact_mod_cast h
    linarith only [this, h', h'']
  have b1 : (#(smoothBelow N y1) : ℝ) ≤ κ / 24 * N + 1 + κ / 24 * N + 4 * (κ / 96 * N) := by
    have h := smooth_le hK1 h1 (by rw [← hy1def]; exact hy1')
    rw [← hy1def, hδdef] at h
    have hK0 : (0 : ℝ) < 24 / κ := by positivity
    have hKN : (N : ℝ) / K ≤ (N : ℝ) / (24 / κ) := div_le_div_of_nonneg_left hx0.le hK0 hK
    have e : (N : ℝ) / (24 / κ) = κ / 24 * N := by rw [div_div_eq_mul_div]; ring
    linarith only [h, hKN, e, hq]
  have b1' : (#{n ∈ range N | n ≠ 0 ∧ ∃ q, q.Prime ∧ y1 < q ∧ q ^ 2 ∣ n} : ℝ) ≤ κ / 12 * N := by
    have h := card_sq_div_le (N := N) hy1'
    have h' : (N : ℝ) / y1 ≤ (N : ℝ) / (12 / κ) :=
      div_le_div_of_nonneg_left hx0.le (by positivity) hy1
    have e : (N : ℝ) / (12 / κ) = κ / 12 * N := by rw [div_div_eq_mul_div]; ring
    linarith only [h, h', e]
  have b2 : (∑ j ∈ range J, (#{m ∈ range N | #(simplePrimes m) ≤ j} : ℝ)) ≤
      κ / 12 * N + ∑ j ∈ range J, C j := by
    have e : (J : ℝ) * (κ / (12 * J) * N) = κ / 12 * N := by field_simp
    calc (∑ j ∈ range J, (#{m ∈ range N | #(simplePrimes m) ≤ j} : ℝ))
        ≤ ∑ j ∈ range J, (κ / (12 * J) * N + C j) := sum_le_sum fun j _ => hC j N
      _ = κ / 12 * N + ∑ j ∈ range J, C j := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, e]
  have b3 : (#{n ∈ range N | n.Prime} : ℝ) ≤ κ / 12 * N + 1 + 2 * (κ / 96 * N) := by
    have h := card_primes_le hN2
    have hs : m ≤ Nat.sqrt N := Nat.le_sqrt.2 h2
    have hsr : 12 / κ ≤ (Nat.sqrt N : ℝ) := hm.trans (by exact_mod_cast hs)
    have hss : (Nat.sqrt N : ℝ) * Nat.sqrt N ≤ N := by exact_mod_cast Nat.sqrt_le N
    have hks : 12 ≤ (Nat.sqrt N : ℝ) * κ := (div_le_iff₀ hκ).1 hsr
    have h12s : 12 * (Nat.sqrt N : ℝ) ≤ κ * N :=
      calc 12 * (Nat.sqrt N : ℝ) ≤ ((Nat.sqrt N : ℝ) * κ) * Nat.sqrt N :=
            mul_le_mul_of_nonneg_right hks (Nat.cast_nonneg _)
        _ = κ * ((Nat.sqrt N : ℝ) * Nat.sqrt N) := by ring
        _ ≤ κ * N := mul_le_mul_of_nonneg_left hss hκ.le
    have e : 2 * (N : ℝ) * Real.log 4 / Real.log N =
        2 * (Real.log 4 * ((N : ℝ) / Real.log N)) := by ring
    linarith only [h, h12s, hq, e]
  have bR : (((N / (y1 + 1) + 1) * #(built y2 L J) : ℕ) : ℝ) ≤ κ / 12 * N := by
    have h := rest_le hδ1 hη.le ht hsum hN1
    rw [← hy1def, ← hy2def, ← hLdef, ← hDdef] at h
    have h6' : D ≤ (N : ℝ) ^ (δ / 2) * (κ / 12) := (div_le_iff₀ hκ12).1 h6
    have e : (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (1 - δ / 2) = N := by
      rw [← Real.rpow_add hx0, show δ / 2 + (1 - δ / 2) = (1 : ℝ) by ring, Real.rpow_one]
    refine h.trans ?_
    calc D * (N : ℝ) ^ (1 - δ / 2) ≤ ((N : ℝ) ^ (δ / 2) * (κ / 12)) * (N : ℝ) ^ (1 - δ / 2) :=
          mul_le_mul_of_nonneg_right h6' (by positivity)
      _ = κ / 12 * ((N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (1 - δ / 2)) := by ring
      _ = κ / 12 * N := by rw [e]
  have hPr := (Nat.cast_le (α := ℝ)).2 hP
  push_cast at hPr
  push_cast at bR
  linarith only [hPr, b0, b1, b1', b2, b3, bR, h3, mul_nonneg hκ.le hx0.le]

/-- **Main theorem.** -/
theorem main : Statement := by
  intro κ hκ
  obtain ⟨η, hη, N₀, h⟩ := main_le (κ := min κ 1) (lt_min hκ one_pos) (min_le_right _ _)
  refine ⟨η, hη, N₀, fun N hN => (h N hN).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)

/-- The hypothesis of the statement is satisfiable. -/
theorem witness : ∃ κ : ℝ, ∃ _ : 0 < κ, True := ⟨1, one_pos, trivial⟩

end AliquotSmooth

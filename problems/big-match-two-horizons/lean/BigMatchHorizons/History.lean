import BigMatchHorizons.Model

open scoped BigOperators

namespace BigMatchHorizons

def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Payoff against a pure opponent's sequence on the unique unabsorbed history.
    The list stores previous opponent moves. Each previous action of Player 1
    was continuation on that history. -/
def historyTotal (policy : List Bool → ℝ) (x : ℕ → Bool)
    (n : ℕ) : ℕ → List Bool → ℝ :=
  Nat.rec (fun _ _ => 0) (fun remaining tail t h =>
    (1 - policy h - ((remaining : ℝ) + 1) * policy h) * sign (x t) +
      (1 - policy h) * tail (t + 1) (h ++ [x t])) n

theorem historyTotal_zero (policy : List Bool → ℝ) (x : ℕ → Bool)
    (t : ℕ) (h : List Bool) : historyTotal policy x 0 t h = 0 := rfl

theorem historyTotal_succ (policy : List Bool → ℝ) (x : ℕ → Bool)
    (n t : ℕ) (h : List Bool) :
    historyTotal policy x (n + 1) t h =
      (1 - policy h - ((n : ℝ) + 1) * policy h) * sign (x t) +
        (1 - policy h) * historyTotal policy x n (t + 1) (h ++ [x t]) := rfl

def validHistoryPolicy (policy : List Bool → ℝ) : Prop :=
  ∀ h, 0 ≤ policy h ∧ policy h ≤ 1

theorem historyTotal_congr {policy : List Bool → ℝ} {x y : ℕ → Bool}
    {n t : ℕ} {h : List Bool} (he : ∀ i, t ≤ i → i < t + n → x i = y i) :
    historyTotal policy x n t h = historyTotal policy y n t h := by
  induction n generalizing t h with
  | zero => rfl
  | succ n ih =>
    have ht : x t = y t := he t le_rfl (by omega)
    rw [historyTotal_succ, historyTotal_succ, ht]
    rw [ih fun i hlo hhi => he i (by omega) (by omega)]

theorem history_adverse_tail {policy : List Bool → ℝ} (hp : validHistoryPolicy policy)
    (n t : ℕ) (h : List Bool) :
    ∃ x : ℕ → Bool, historyTotal policy x n t h ≤ 0 := by
  induction n generalizing t h with
  | zero =>
    exact ⟨fun _ => false, le_rfl⟩
  | succ n ih =>
    let a : ℝ := 1 - policy h - ((n : ℝ) + 1) * policy h
    let b : Bool := if 0 ≤ a then false else true
    obtain ⟨x, hx⟩ := ih (t + 1) (h ++ [b])
    let y : ℕ → Bool := fun i => if i = t then b else x i
    have ht : y t = b := by simp [y]
    have htail : historyTotal policy y n (t + 1) (h ++ [b]) ≤ 0 := by
      rw [historyTotal_congr (y := x)]
      · exact hx
      · intro i hi _
        simp [y, show i ≠ t by omega]
    have hsign : a * sign b ≤ 0 := by
      dsimp [b]
      split_ifs with hh
      · simpa [sign] using hh
      · simpa [sign] using (le_of_not_ge hh)
    use y
    rw [historyTotal_succ, ht]
    exact add_nonpos hsign (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hp h).2) htail)

theorem history_first_move_bound {policy : List Bool → ℝ} (hp : validHistoryPolicy policy)
    {m : ℕ} (hm : 0 < m) :
    ∃ x : ℕ → Bool,
      historyTotal policy x m 0 [] ≤ -|1 - ((m : ℝ) + 1) * policy []| := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let a : ℝ := 1 - ((n : ℝ) + 2) * policy []
  let b : Bool := if 0 ≤ a then false else true
  obtain ⟨x, hx⟩ := history_adverse_tail hp n 1 [b]
  let y : ℕ → Bool := fun i => if i = 0 then b else x i
  have htail : historyTotal policy y n 1 [b] ≤ 0 := by
    rw [historyTotal_congr (y := x)]
    · exact hx
    · intro i hi _
      simp [y, show i ≠ 0 by omega]
  have hsign : a * sign b = -|a| := by
    dsimp [b]
    split_ifs with hh
    · rw [abs_of_nonneg hh]
      simp [sign]
    · rw [abs_of_nonpos (le_of_not_ge hh)]
      simp [sign]
  use y
  rw [historyTotal_succ]
  have h0 : y 0 = b := by simp [y]
  rw [h0]
  have hcoef : 1 - policy [] - ((n : ℝ) + 1) * policy [] = a := by
    dsimp [a]
    ring
  rw [hcoef, hsign]
  have hh : 0 ≤ 1 - policy [] := sub_nonneg.mpr (hp []).2
  have hm' : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
  rw [hm']
  change -|a| + (1 - policy []) * historyTotal policy y n (0 + 1) ([] ++ [b]) ≤ -|a|
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hh htail)

noncomputable def oneRoundMass (m : ℕ) : ℝ := ((m : ℝ) + 1) / (3 * m + 1)

noncomputable def oneRoundLoss (m : ℕ) : ℝ := ((m : ℝ) - 1) / (3 * m + 1)

theorem oneRoundLoss_nonneg {m : ℕ} (hm : 0 < m) : 0 ≤ oneRoundLoss m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold oneRoundLoss
  exact div_nonneg (by linarith) (by positivity)

theorem oneRound_balance {m : ℕ} (hm : 0 < m) :
    1 - 2 * oneRoundMass m = oneRoundLoss m ∧
    ((m : ℝ) + 1) * oneRoundMass m - 1 = m * oneRoundLoss m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold oneRoundMass oneRoundLoss
  constructor <;> field_simp <;> ring

theorem two_horizon_history_lower {policy : List Bool → ℝ} (hp : validHistoryPolicy policy)
    {m : ℕ} (hm : 0 < m) :
    ∃ x : ℕ → Bool,
      historyTotal policy x 1 0 [] ≤ -oneRoundLoss m ∨
        historyTotal policy x m 0 [] ≤ -(m : ℝ) * oneRoundLoss m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨h₁, h₂⟩ := oneRound_balance hm
  by_cases hq : policy [] ≤ oneRoundMass m
  · obtain ⟨x, hx⟩ := history_first_move_bound hp (m := 1) (by decide)
    refine ⟨x, Or.inl (hx.trans ?_)⟩
    norm_num
    have hh := le_abs_self (1 - 2 * policy [])
    linarith
  · obtain ⟨x, hx⟩ := history_first_move_bound hp hm
    refine ⟨x, Or.inr (hx.trans ?_)⟩
    have hh := neg_abs_le (1 - ((m : ℝ) + 1) * policy [])
    have hmul := mul_le_mul_of_nonneg_left (le_of_not_ge hq)
      (show 0 ≤ (m : ℝ) + 1 by positivity)
    linarith

noncomputable def balancedPolicy (m : ℕ) (h : List Bool) : ℝ :=
  if h.isEmpty then oneRoundMass m else
    1 / max 2 ((m : ℝ) - h.length + 1)

theorem balancedPolicy_valid {m : ℕ} (hm : 0 < m) :
    validHistoryPolicy (balancedPolicy m) := by
  intro h
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold balancedPolicy
  split
  · unfold oneRoundMass
    exact ⟨div_nonneg (by positivity) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  · have htwo : (2 : ℝ) ≤ max 2 ((m : ℝ) - h.length + 1) := le_max_left _ _
    exact ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

theorem balancedPolicy_countdown (m n t : ℕ) (x : ℕ → Bool) (h : List Bool)
    (hlen : h.length + n = m) (hpos : 0 < h.length) :
    historyTotal (balancedPolicy m) x n t h = 0 := by
  induction n generalizing t h with
  | zero => rfl
  | succ n ih =>
    rw [historyTotal_succ, ih (t := t + 1) (h := h ++ [x t])]
    · have hne : h.isEmpty = false := by
        cases h <;> simp_all
      have hcast : (h.length : ℝ) + ((n : ℝ) + 1) = m := by
        exact_mod_cast hlen
      have hmax : max 2 ((m : ℝ) - h.length + 1) = (n : ℝ) + 2 := by
        rw [max_eq_right (by linarith)]
        linarith
      simp only [balancedPolicy, hne, Bool.false_eq_true, if_false, hmax, mul_zero, add_zero]
      have hz : 1 - 1 / ((n : ℝ) + 2) - ((n : ℝ) + 1) * (1 / ((n : ℝ) + 2)) = 0 := by
        field_simp
        ring
      rw [hz, zero_mul]
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simp

theorem balancedPolicy_attains {m : ℕ} (hm : 0 < m) (x : ℕ → Bool) :
    -oneRoundLoss m ≤ historyTotal (balancedPolicy m) x 1 0 [] ∧
      -(m : ℝ) * oneRoundLoss m ≤ historyTotal (balancedPolicy m) x m 0 [] := by
  obtain ⟨h₁, h₂⟩ := oneRound_balance hm
  have hl := oneRoundLoss_nonneg hm
  constructor
  · simp only [historyTotal_succ, historyTotal_zero, balancedPolicy, List.isEmpty_nil,
      if_true, Nat.cast_zero,
      zero_add, one_mul, mul_zero, add_zero]
    rw [show 1 - oneRoundMass m - oneRoundMass m = oneRoundLoss m by linarith]
    cases x 0 <;> (simp only [sign, if_true, if_false, Bool.false_eq_true]; linarith)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [historyTotal_succ]
    simp only [List.nil_append]
    rw [balancedPolicy_countdown (m := n + 1) (h := [x 0])]
    · simp only [balancedPolicy, List.isEmpty_nil, if_true, mul_zero, add_zero, Nat.cast_succ]
      have he : 1 - oneRoundMass (n + 1) - ((n : ℝ) + 1) * oneRoundMass (n + 1) =
          -((n : ℝ) + 1) * oneRoundLoss (n + 1) := by
        push_cast at h₂
        linarith
      rw [he]
      have hmul : 0 ≤ ((n : ℝ) + 1) * oneRoundLoss (n + 1) := mul_nonneg (by positivity) hl
      cases x 0 <;> (simp only [sign, if_true, if_false, Bool.false_eq_true]; linarith)
    · simp [add_comm]
    · simp

theorem exact_two_horizon_history {m : ℕ} (hm : 0 < m) :
    IsGreatest {v | ∃ policy : List Bool → ℝ, validHistoryPolicy policy ∧
      ∀ x : ℕ → Bool, v ≤ historyTotal policy x 1 0 [] ∧
        (m : ℝ) * v ≤ historyTotal policy x m 0 []} (-oneRoundLoss m) := by
  refine ⟨⟨balancedPolicy m, balancedPolicy_valid hm, fun x => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂⟩ := balancedPolicy_attains hm x
    exact ⟨h₁, by simpa only [mul_neg, neg_mul] using h₂⟩
  · rintro v ⟨p, hp, hv⟩
    obtain ⟨x, hx | hx⟩ := two_horizon_history_lower hp hm
    · exact (hv x).1.trans hx
    · have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
      apply le_of_mul_le_mul_left _ hmR
      exact (hv x).2.trans (by simpa only [mul_neg, neg_mul] using hx)

end BigMatchHorizons

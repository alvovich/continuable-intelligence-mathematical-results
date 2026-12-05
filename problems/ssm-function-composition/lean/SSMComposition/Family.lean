import SSMComposition.Square

set_option autoImplicit false

/-!
# One family of tasks

For the tasks `booleanComposition N (log₂ N)` the lower bound `N ≤ 2 L (d² + d) p + 1` holds at
every fixed depth `L ≤ log₂ N + 1`, with a constant that depends on the depth, and depth
`log₂ N + 1`, which grows with `N`, solves them with `d² ≤ 36 N` and one bit. A constant that does
not depend on the depth is impossible: with as many layers as tokens every task is solved with state
dimension one.
-/

namespace SSMComposition

open Matrix

/-- The lower bound of the Boolean composition task for every depth `1 ≤ L ≤ k + 1`. -/
theorem boolean_lower {L k N d m p : ℕ} (S : SSM L d m) (hL : 1 ≤ L) (hLk : L ≤ k + 1)
    (hS : Solves S (booleanComposition N k)) (hp : HasPrecision S (booleanComposition N k) p) :
    N ≤ 2 * L * (d ^ 2 + d) * p + 1 := by
  obtain ⟨V, hV, h⟩ := hp
  obtain ⟨W, hW, hW'⟩ := exists_summaries (d := d) V hV
  have := lower_core S hL hLk hS W hW fun I ℓ s j h1 h2 h3 h4 =>
    hW' _ (h I ℓ s j h1 h2 h3 h4).1 (h I ℓ s j h1 h2 h3 h4).2
  calc N ≤ _ := this
    _ = _ := by ring

/-- The family: `log₂ N` functions on `[N]` and a Boolean last table. -/
def family (N : ℕ) : Task := booleanComposition N (Nat.log 2 N)

theorem family_lower {L N d m p : ℕ} (S : SSM L d m) (hL : 1 ≤ L) (hLN : L ≤ Nat.log 2 N + 1)
    (hS : Solves S (family N)) (hp : HasPrecision S (family N) p) :
    N ≤ 2 * L * (d ^ 2 + d) * p + 1 :=
  boolean_lower S hL hLN hS hp

/-- Depth `log₂ N + 1` suffices with `d² ≤ 36 N` and one bit. -/
theorem family_upper (N : ℕ) (hN : 1 ≤ N) :
    ∃ (d m : ℕ) (S : SSM (Nat.log 2 N + 1) d m), d ^ 2 ≤ 36 * N ∧ Solves S (family N) ∧
      HasFullPrecision S (family N) 1 :=
  (main_square (Nat.log 2 N)).2 N hN

/-- One family of tasks for all depths: at each fixed depth `L`, every SSM solving `T N` satisfies
`N ≤ 2 L (d² + d) p + 1` for all large `N` (all `N` with `L ≤ log₂ N + 1`), while for every `N` some
SSM, of a depth `log₂ N + 1` that grows with `N`, solves `T N` with `d² ≤ 36 N` and `p = 1`. -/
theorem family_statement : ∃ T : ℕ → Task,
    (∀ L : ℕ, 1 ≤ L → (∀ N, 2 ^ (L - 1) ≤ N → ∀ (d m p : ℕ) (S : SSM L d m), Solves S (T N) →
      HasPrecision S (T N) p → N ≤ 2 * L * (d ^ 2 + d) * p + 1)) ∧
    ∀ N : ℕ, 1 ≤ N → ∃ (L d m : ℕ) (S : SSM L d m), 1 ≤ L ∧ d ^ 2 ≤ 36 * N ∧ Solves S (T N) ∧
      HasFullPrecision S (T N) 1 := by
  refine ⟨family, fun L hL N hN d m p S hS hp => ?_, fun N hN => ?_⟩
  · refine family_lower S hL ?_ hS hp
    have := Nat.le_log_of_pow_le (show 1 < 2 by omega) hN
    omega
  · obtain ⟨d, m, S, h1, h2, h3⟩ := family_upper N hN
    exact ⟨_, d, m, S, by omega, h1, h2, h3⟩

namespace Collapse

/-- Layer `ℓ` stores the token `ℓ`; a layer output is the current token (coordinate `0`) and the
record of the stored tokens (coordinate `i` for the token `i`). -/
noncomputable def ssm (n : ℕ) : SSM n 1 (n + 1) where
  emb a _ i := if (i : ℕ) = 0 then a else 0
  init _ _ := 0
  A _ _ _ := 1
  B ℓ t _ := Matrix.of fun _ i => if t = ℓ ∧ (i : ℕ) = 0 then 1 else 0
  out ℓ _ h v i := if (i : ℕ) = ℓ then h 0 else v i

variable (n : ℕ)

theorem y_zero (x : ℕ → ℕ) (ℓ t : ℕ) : (ssm n).y x ℓ t 0 = x t := by
  induction ℓ with
  | zero => simp [SSM.y, ssm]
  | succ ℓ ih =>
    rw [SSM.y_succ]
    simpa [ssm] using ih

theorem B_mulVec (x : ℕ → ℕ) (ℓ t : ℕ) (v : Fin (n + 1) → ℝ) (i : Fin 1) :
    ((ssm n).B ℓ t v *ᵥ (ssm n).y x (ℓ - 1) t) i = if t = ℓ then (x ℓ : ℝ) else 0 := by
  by_cases h : t = ℓ
  · subst h
    rw [if_pos rfl, ← y_zero n x (t - 1) t]
    simp only [ssm, mulVec, dotProduct, Matrix.of_apply, true_and]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · simp [ssm, mulVec, dotProduct, h]

theorem segment_eq (x : ℕ → ℕ) (ℓ s k : ℕ) :
    (ssm n).segment x ℓ s k =
      (1, fun _ => if s < ℓ ∧ ℓ ≤ s + k then (x ℓ : ℝ) else 0) := by
  induction k with
  | zero =>
    rw [SSM.segment, Prod.mk.injEq]
    refine ⟨rfl, funext fun _ => ?_⟩
    rw [if_neg (by omega)]
    rfl
  | succ k ih =>
    rw [SSM.segment, ih, Prod.mk.injEq]
    refine ⟨one_mul _, funext fun i => ?_⟩
    rw [Pi.add_apply, B_mulVec, show (ssm n).A ℓ (s + k + 1) ((ssm n).y x (ℓ - 1) (s + k + 1)) = 1
      from rfl, one_mulVec]
    by_cases h1 : s + k + 1 = ℓ
    · rw [if_neg (by omega), if_pos h1, if_pos (by omega), zero_add]
    · rw [if_neg h1, add_zero]
      exact if_congr (by omega) rfl rfl

theorem h_eq (x : ℕ → ℕ) (ℓ t : ℕ) (i : Fin 1) :
    (ssm n).h x ℓ t i = if 0 < ℓ ∧ ℓ ≤ t then (x ℓ : ℝ) else 0 := by
  have h := scan_add (ssm n) x ℓ 0 t
  rw [segment_eq, Nat.zero_add] at h
  rw [h, one_mulVec, Pi.add_apply]
  simp [SSM.h, SSM.scan, ssm]

theorem y_eq (x : ℕ → ℕ) (ℓ t : ℕ) (i : Fin (n + 1)) (hi : (i : ℕ) ≠ 0) :
    (ssm n).y x ℓ t i = if (i : ℕ) ≤ ℓ ∧ (i : ℕ) ≤ t then (x i : ℝ) else 0 := by
  induction ℓ with
  | zero =>
    rw [if_neg (by omega)]
    exact if_neg hi
  | succ ℓ ih =>
    rw [SSM.y_succ]
    change (if (i : ℕ) = ℓ + 1 then (ssm n).h x (ℓ + 1) t 0 else (ssm n).y x ℓ t i) = _
    rw [h_eq, ih]
    split_ifs <;> first | rfl | omega | simp_all

end Collapse

/-- A task solved by some SSM is determined by the tokens at the times `1, …, n`. -/
theorem Solves.answer_congr {L d m : ℕ} {S : SSM L d m} {T : Task} (hS : Solves S T)
    (hn : 1 ≤ T.length) (I J : T.Instance)
    (h : ∀ t, 1 ≤ t → t ≤ T.length → T.stream I t = T.stream J t) : T.answer I = T.answer J := by
  obtain ⟨dec, hdec⟩ := hS
  rw [← hdec I, ← hdec J]
  have := S.y_congr (x := T.stream I) (x' := T.stream J) (s := 0) (k := T.length) (n := L)
    (fun j hj => h _ (by omega) (by omega)) (fun _ _ => rfl) L le_rfl (T.length - 1) (by omega)
  rw [show 0 + (T.length - 1) + 1 = T.length by omega] at this
  rw [this]

/-- With as many layers as tokens, every task whose answer is determined by its tokens is solved
with state dimension one, with full precision `p` as soon as the tokens are below `2 ^ p`. -/
theorem depth_collapse (T : Task)
    (hT : ∀ I J, (∀ t, 1 ≤ t → t ≤ T.length → T.stream I t = T.stream J t) →
      T.answer I = T.answer J) :
    ∃ (m : ℕ) (S : SSM T.length 1 m), Solves S T ∧ ∀ p : ℕ, 1 ≤ p →
      (∀ I t, 1 ≤ t → t ≤ T.length → T.stream I t < 2 ^ p) → HasFullPrecision S T p := by
  classical
  refine ⟨T.length + 1, Collapse.ssm T.length, ?_, fun p hp htok => ?_⟩
  · refine ⟨fun v => if h : ∃ I, (Collapse.ssm T.length).y (T.stream I) T.length T.length = v then
      T.answer h.choose else 0, fun I => ?_⟩
    have h : ∃ J, (Collapse.ssm T.length).y (T.stream J) T.length T.length =
        (Collapse.ssm T.length).y (T.stream I) T.length T.length := ⟨I, rfl⟩
    simp only [dif_pos h]
    refine hT _ _ fun t h1 h2 => ?_
    have h3 := congrFun h.choose_spec ⟨t, by omega⟩
    rw [Collapse.y_eq _ _ _ _ _ (by simp only; omega),
      Collapse.y_eq _ _ _ _ _ (by simp only; omega), if_pos ⟨h2, h2⟩, if_pos ⟨h2, h2⟩] at h3
    exact_mod_cast h3
  · have h2p : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
    have h0 : (0 : ℝ) ∈ natSet (2 ^ p) := zero_mem_natSet (by omega)
    have h1 : (1 : ℝ) ∈ natSet (2 ^ p) := one_mem_natSet (by omega)
    have htk : ∀ I t, 1 ≤ t → t ≤ T.length → (T.stream I t : ℝ) ∈ natSet (2 ^ p) :=
      fun I t h2 h3 => natCast_mem_natSet (htok I t h2 h3)
    refine ⟨natSet (2 ^ p), Finset.card_image_le.trans (Finset.card_range _).le, fun I =>
      ⟨fun ℓ s k hℓ hℓL _ _ => ?_, fun ℓ t hℓ hℓL _ _ => ⟨fun i j => ?_, fun i => ?_⟩,
        fun _ _ _ _ => h0, fun ℓ t i hℓ ht htn => ?_⟩⟩
    · rw [Collapse.segment_eq]
      refine ⟨fun i j => ?_, fun i => ?_⟩
      · change (1 : Matrix (Fin 1) (Fin 1) ℝ) i j ∈ _
        rw [Matrix.one_apply]
        split_ifs <;> assumption
      · dsimp only
        split_ifs
        · exact htk I ℓ hℓ hℓL
        · exact h0
    · simp only [Collapse.ssm, Matrix.of_apply]
      split_ifs <;> assumption
    · rw [Collapse.h_eq]
      split_ifs
      · exact htk I ℓ hℓ hℓL
      · exact h0
    · by_cases hi : (i : ℕ) = 0
      · obtain rfl : i = 0 := Fin.ext hi
        rw [Collapse.y_zero]
        exact htk I t ht htn
      · rw [Collapse.y_eq _ _ _ _ _ hi]
        split_ifs with hc
        · exact htk I i (by omega) (by omega)
        · exact h0

/-- The family itself is solved with state dimension one and `log₂ N + 1` bits, with as many layers
as tokens. -/
theorem family_collapse (N : ℕ) (hN : 1 ≤ N) :
    ∃ (m : ℕ) (S : SSM (family N).length 1 m), Solves S (family N) ∧
      HasFullPrecision S (family N) (Nat.log 2 N + 1) := by
  obtain ⟨d, m', S', -, hS', -⟩ := family_upper N hN
  have hlen : 1 ≤ (family N).length := by
    simp only [family, booleanComposition]
    omega
  obtain ⟨m, S, hS, hp⟩ := depth_collapse (family N) fun I J => hS'.answer_congr hlen I J
  refine ⟨m, S, hS, hp _ (by omega) fun I t h1 h2 => ?_⟩
  have hlog := Nat.lt_pow_succ_log_self (show 1 < 2 by omega) N
  have htwo : 2 ≤ 2 ^ (Nat.log 2 N + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow (Nat.log 2 N) 2 (by omega)
    omega
  simp only [family, booleanComposition, tableStream]
  split_ifs with h3 h4 h5
  · exact lt_trans (Fin.is_lt _) hlog
  · exact lt_trans (Fin.is_lt _) hlog
  · exact lt_of_lt_of_le (Bool.toNat_lt _) htwo
  · omega

/-- No constant `C` independent of the depth gives `N ≤ C d² p` for the family, for all `N ≥ 2`. -/
theorem family_no_uniform_constant :
    ¬ ∃ C : ℝ, ∀ (N L d m p : ℕ) (S : SSM L d m), 2 ≤ N → 1 ≤ L → Solves S (family N) →
      HasFullPrecision S (family N) p → (N : ℝ) ≤ C * (d ^ 2 * p) := by
  rintro ⟨C, hC⟩
  obtain ⟨c, hc⟩ := exists_nat_ge C
  have hN : 2 ≤ 2 ^ (2 * (2 * (c + 1))) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨m, S, hS, hp⟩ := family_collapse (2 ^ (2 * (2 * (c + 1)))) (by omega)
  have hl : 1 ≤ (family (2 ^ (2 * (2 * (c + 1))))).length := by
    simp only [family, booleanComposition]
    omega
  have h := hC _ _ _ _ _ S hN hl hS hp
  rw [Nat.log_pow (by omega)] at h
  have h1 : ((2 ^ (2 * (2 * (c + 1))) : ℕ) : ℝ) ≤ ((c * (2 * (2 * (c + 1)) + 1) : ℕ) : ℝ) := by
    refine h.trans ?_
    push_cast
    nlinarith [hc, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have h2 : 2 ^ (2 * (2 * (c + 1))) ≤ c * (2 * (2 * (c + 1)) + 1) := by exact_mod_cast h1
  rw [mul_comm 2 (2 * (c + 1)), pow_mul] at h2
  have h3 : 2 * (c + 1) + 1 ≤ 2 ^ (2 * (c + 1)) := Nat.lt_two_pow_self
  nlinarith

end SSMComposition

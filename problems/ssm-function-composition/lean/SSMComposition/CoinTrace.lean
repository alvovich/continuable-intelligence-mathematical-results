import SSMComposition.CoinMachine

set_option autoImplicit false

/-!
# The registers on an instance

The contents of the registers before and after the first hit. Block `i` is hit if `x_i` lies in the
windows of the layers `0, …, i`.
-/

namespace SSMComposition

namespace Coin

variable {N L r : ℕ} [NeZero N] (ω : Fin L → Fin N) (I : Fin N × (Fin L → Fin N → Fin N))

/-- The token stream of the instance. -/
def strm : ℕ → ℕ := tableStream N (compositionPointer I 0) (compositionTable I)

/-- Block `i` is hit. -/
def Hit (r i : ℕ) : Prop := offset ω i (compositionPointer I i) < (i + 1) * r

omit [NeZero N] in
theorem hit_iff (i : Fin L) :
    Hit ω I r i ↔ (compositionPointer I i + N - ω i) % N < (i + 1) * r := by
  rw [Hit, offset, shift, dif_pos i.2]

theorem strm_entry {i j : ℕ} (hj : j < N) :
    strm I (2 + i * N + j) % N = compositionTable I i j := by
  rw [strm, tableStream_entry _ _ _ _ _ hj]
  exact Nat.mod_eq_of_lt (compositionTable_lt NeZero.one_le I i j)

theorem st_table {i q t : ℕ} (u : Fin r) (h1 : 1 + (i + 1) * N ≤ t) (h2 : t ≤ 1 + (i + 2) * N) :
    st ω (strm I) q t (Sum.inr (Fin.ofNat 2 i, u)) =
      compositionTable I i ((shift ω i + q * r + u) % N) + 1 := by
  have hN : 1 ≤ N := NeZero.one_le
  have hj : (shift ω i + q * r + u) % N < N := Nat.mod_lt _ hN
  have hb := block_eq (i := i) hj
  have hi1 : (i + 1) * N = i * N + N := by ring
  rw [← strm_entry I hj]
  refine st_load ω (strm I) (by omega) (by omega) ?_ ?_
  · refine ⟨by omega, ?_, ?_⟩
    · rw [hb.1]
    · rw [hb.1, hb.2]
  · rintro t' h3 h4 ⟨h5, h6, h7⟩
    obtain ⟨i', j', hj', rfl, h8, h9⟩ := exists_block hN h5
    rw [h8] at h6 h7
    rw [h9] at h7
    have h10 : i' < i + 2 := block_lt (N := N) (j := j') (by omega)
    have h11 : i ≤ i' := le_block hj' (by omega)
    have h12 : i' % 2 = i % 2 := congrArg Fin.val h6
    obtain rfl : i' = i := by omega
    omega

theorem st_pointer {q t : ℕ} (hq : q < L) (ht : 1 + q * N ≤ t) :
    st (r := r) ω (strm I) q t (Sum.inl 0) = compositionPointer I q + 1 := by
  have hN : 1 ≤ N := NeZero.one_le
  induction q generalizing t with
  | zero =>
    rw [st_load ω (strm I) (q := 0) (ρ := Sum.inl 0) (τ := 1) le_rfl (by omega)
      (show Sel _ _ _ _ _ from Or.inl ⟨rfl, rfl⟩)]
    · rw [strm, tableStream_one, Nat.mod_eq_of_lt (compositionPointer_lt I 0)]
    · rintro t' h1 h2 (⟨-, h3⟩ | ⟨h3, -⟩) <;> omega
  | succ q ih =>
    have hx := compositionPointer_lt I q
    have hb := block_eq (i := q) hx
    have hi1 : (q + 1) * N = q * N + N := by ring
    have key : ∀ t, 1 + q * N ≤ t → below (r := r) ω (strm I) (q + 1) t q (Sum.inl 0) =
        compositionPointer I q + 1 := fun t h => by
      rw [below_eq ω _ (by omega) t q (by omega), ih (by omega) h]
    rw [← compositionTable_pointer I (by omega : q < L), ← strm_entry I hx]
    refine st_load ω (strm I) (by omega) (by omega) (Or.inr ⟨by omega, by omega, ?_, ?_⟩) ?_
    · rw [hb.1]
    · rw [hb.2, Nat.add_sub_cancel, key _ (by omega)]
    · rintro t' h3 h4 (⟨h5, -⟩ | ⟨-, h5, h6, h7⟩)
      · omega
      · obtain ⟨i', j', hj', rfl, h8, h9⟩ := exists_block hN h5
        rw [h8] at h6
        obtain rfl : i' = q := by omega
        rw [h9, Nat.add_sub_cancel, key _ (by omega)] at h7
        omega

omit [NeZero N] in
theorem shift_offset {i x : ℕ} (hx : x < N) : (shift ω i + offset ω i x) % N = x := by
  have hs : shift ω i ≤ N := by
    unfold shift
    split_ifs
    · exact (Fin.is_lt _).le
    · omega
  rw [offset, Nat.add_mod_mod, show shift ω i + (x + N - shift ω i) = x + N by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hx]

open Classical in
theorem look_eq {q t : ℕ} (hq : q < L) (h1 : 1 + (q + 1) * N ≤ t) (h2 : t ≤ 1 + (q + 2) * N) :
    look ω q (below (r := r) ω (strm I) (q + 1) t) (compositionPointer I q) =
      if Hit ω I r q then compositionPointer I (q + 1) + 1 else 0 := by
  unfold look
  by_cases h : offset ω q (compositionPointer I q) < (q + 1) * r
  · have hl : offset ω q (compositionPointer I q) / r < q + 1 := Nat.div_lt_of_lt_mul (by
      rw [mul_comm]; exact h)
    rw [dif_pos h, if_pos (show Hit ω I r q from h), below_eq ω _ (by omega) t _ hl,
      st_table ω I _ h1 h2]
    simp only
    rw [add_assoc, mul_comm, Nat.div_add_mod, shift_offset ω (compositionPointer_lt I q),
      compositionTable_pointer I hq]
  · rw [dif_neg h, if_neg (show ¬ Hit ω I r q from h)]

open Classical in
theorem ahead_aux {q t : ℕ} (hq : q < L) (h1 : 1 + (q + 1) * N ≤ t) (h2 : t ≤ 1 + (q + 2) * N)
    (hP : st (r := r) ω (strm I) q t (Sum.inl 1) =
      if ∃ i < q, Hit ω I r i then compositionPointer I (q + 1) + 1 else 0) :
    ahead ω q (below (r := r) ω (strm I) (q + 1) t) =
      if ∃ i < q + 1, Hit ω I r i then compositionPointer I (q + 1) + 1 else 0 := by
  have hi1 : (q + 1) * N = q * N + N := by ring
  rw [ahead, below_eq ω _ (by omega) t q (by omega), hP, st_pointer ω I hq (by omega),
    Nat.add_sub_cancel, look_eq ω I hq h1 h2]
  by_cases h : ∃ i < q, Hit ω I r i
  · have h' : ∃ i < q + 1, Hit ω I r i := by
      obtain ⟨i, hi, h⟩ := h
      exact ⟨i, by omega, h⟩
    rw [if_pos h, if_pos h', if_pos (by omega)]
  · rw [if_neg h, if_neg (by simp)]
    have h' : (∃ i < q + 1, Hit ω I r i) ↔ Hit ω I r q := by
      refine ⟨?_, fun h => ⟨q, by omega, h⟩⟩
      rintro ⟨i, hi, hh⟩
      by_cases hiq : i = q
      · exact hiq ▸ hh
      · exact absurd ⟨i, by omega, hh⟩ h
    simp only [h']

open Classical in
theorem st_ahead {q t : ℕ} (hq : q < L) (ht : 1 + (q + 1) * N ≤ t) :
    st (r := r) ω (strm I) q t (Sum.inl 1) =
      if ∃ i < q, Hit ω I r i then compositionPointer I (q + 1) + 1 else 0 := by
  have hN : 1 ≤ N := NeZero.one_le
  induction q generalizing t with
  | zero =>
    rw [if_neg (by simp)]
    refine st_none ω _ fun t' _ _ h => ?_
    have := h.1
    omega
  | succ q ih =>
    have hx := compositionPointer_lt I (q + 1)
    have hb := block_eq (i := q + 1) hx
    have hi1 : (q + 1 + 1) * N = (q + 1) * N + N := by ring
    have hi2 : (q + 2) * N = (q + 1) * N + N := by ring
    have key : ∀ t, 1 + (q + 1) * N ≤ t → t ≤ 1 + (q + 2) * N →
        ahead ω q (below (r := r) ω (strm I) (q + 1) t) =
          if ∃ i < q + 1, Hit ω I r i then compositionPointer I (q + 1) + 1 else 0 :=
      fun t h1 h2 => ahead_aux ω I (by omega) h1 h2 (ih (by omega) h1)
    by_cases hh : ∃ i < q + 1, Hit ω I r i
    · simp only [if_pos hh] at key ⊢
      rw [← compositionTable_pointer I hq, ← strm_entry I hx]
      refine st_load ω (strm I) (by omega) (by omega) ⟨by omega, by omega, hb.1, ?_⟩ ?_
      · rw [hb.2, Nat.add_sub_cancel, key _ (by omega) (by omega)]
      · rintro t' h3 h4 ⟨-, h5, h6, h7⟩
        obtain ⟨i', j', hj', rfl, h8, h9⟩ := exists_block hN h5
        obtain rfl : i' = q + 1 := by omega
        rw [h9, Nat.add_sub_cancel, key _ (by omega) (by omega)] at h7
        omega
    · simp only [if_neg hh] at key ⊢
      refine st_none ω _ ?_
      rintro t' h3 h4 ⟨-, h5, h6, h7⟩
      obtain ⟨i', j', hj', rfl, h8, h9⟩ := exists_block hN h5
      obtain rfl : i' = q + 1 := by omega
      rw [h9, Nat.add_sub_cancel, key _ (by omega) (by omega)] at h7
      omega

/-- After a hit the output of the last layer at the last time is the answer. -/
theorem answer_of_hit (hL : 1 ≤ L) (h : ∃ i < L, Hit ω I r i) :
    (((machine (r := r) ω).y ((composition N L).stream I) L (composition N L).length).2.1 : ℕ) - 1 =
      (composition N L).answer I := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
  have hi2 : (q + 2) * N = (q + 1) * N + N := by ring
  have hx := compositionPointer_lt I (q + 1)
  change (((machine (r := r) ω).y (strm I) (q + 1) (1 + (q + 1) * N)).2.1 : ℕ) - 1 =
    compositionPointer I (q + 1)
  rw [y_snd, ahead_aux ω I (by omega) le_rfl (by omega) (st_ahead ω I (by omega) le_rfl),
    if_pos h, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel]

end Coin

end SSMComposition

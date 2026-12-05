import BCMPK5.K2.Edges

/-!
# Eve wins `G_s` with `s + 1` memory states

The parenthesis "Actually, Eve can win using `s + 1` memory states" (arXiv:2611.10136v1, p. 29)
is realised by a pointer memory `ℓ ∈ {0, …, s}`: Eve's priority-3 edge sets `ℓ := 0`, her
priority-2 edge from `p_i` sets `ℓ := i`, and every other edge leaves `ℓ` unchanged. At `p_i` Eve
produces priority 3 if `ℓ ≥ i` and priority 2 otherwise. (Here the level `i` of the paper is
`i.val + 1` for `i : Fin s`.)
-/

set_option autoImplicit false

namespace BCMPK2

open BCMP

variable (s : ℕ) (hs : 0 < s)

/-- Eve's priority-3 edge at `(w, p_i)`: direction `c_1`, state `q_i`. -/
def edge3 (w : List (Fin (2 * s))) (i : Fin s) : (Gs s hs).arena.Edge :=
  ⟨(w, .p i), 2, ⟨0, by omega⟩, .q i, ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- Eve's priority-2 edge at `(w, p_i)`: direction `c_{2i}`, state `q_i`. -/
def edge2 (w : List (Fin (2 * s))) (i : Fin s) : (Gs s hs).arena.Edge :=
  ⟨(w, .p i), 1, ⟨2 * i.val + 1, by omega⟩, .q i, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- The pointer update. -/
def upUpdate (ℓ : Fin (s + 1)) (e : (Gs s hs).arena.Edge) : Fin (s + 1) :=
  match e.src.2 with
  | .p i => if e.label = 2 then 0 else ⟨i.val + 1, by omega⟩
  | .hat => ℓ
  | .q _ => ℓ

/-- The pointer choice at `p_i`. -/
def upChoose (ℓ : Fin (s + 1)) :
    (v : Pos (Fin (2 * s)) (GsState s)) → (Gs s hs).arena.owner v = .eve → (Gs s hs).arena.Edge
  | (w, .p i), _ => if i.val + 1 ≤ ℓ.val then edge3 s hs w i else edge2 s hs w i
  | (_, .hat), h => nomatch h
  | (_, .q _), h => nomatch h

/-- The pointer strategy with memory `Fin (s + 1)`. -/
def upStrategy : MemStrategy (Gs s hs).arena .eve (Fin (s + 1)) where
  init := 0
  update := upUpdate s hs
  choose := upChoose s hs
  choose_src := by
    rintro ℓ ⟨w, _ | i | i⟩ h
    · exact nomatch h
    · exact nomatch h
    · simp only [upChoose]
      split <;> rfl

variable {s hs}

/-- One step of a play consistent with the pointer strategy from a state `p_i`. -/
theorem up_p_step {π : ℕ → (Gs s hs).arena.Edge} (hπ : (Gs s hs).arena.IsPlay π)
    (hc : (upStrategy s hs).toStrategy.Consistent π) (n : ℕ) {i : Fin s}
    (hi : (π n).src.2 = .p i) :
    let ℓ := (upStrategy s hs).memory ((Gs s hs).arena.hist π n)
    ((i.val + 1 ≤ ℓ.val ∧ (π n).label = 2 ∧ (π n).dir.val = 0 ∧
        (upStrategy s hs).memory ((Gs s hs).arena.hist π (n + 1)) = 0) ∨
      (¬ i.val + 1 ≤ ℓ.val ∧ (π n).label = 1 ∧ (π n).dir.val = 2 * i.val + 1 ∧
        ((upStrategy s hs).memory ((Gs s hs).arena.hist π (n + 1))).val = i.val + 1)) := by
  intro ℓ
  have hsrc : (π n).src = ((π n).src.1, .p i) := Prod.ext rfl hi
  have hstep := consistent_step (upStrategy s hs) hπ hc n (by rw [hsrc]; rfl)
  rw [choose_congr (upStrategy s hs) _ hsrc _ (owner_p _ i)] at hstep
  have hmem := memory_hist_succ _ (upStrategy s hs) π n
  change _ = upUpdate s hs ℓ (π n) at hmem
  simp only [upUpdate, hi] at hmem
  have hstep' : π n = upChoose s hs ℓ ((π n).src.1, .p i) (owner_p _ i) := hstep
  clear hstep
  have hstep := hstep'
  simp only [upChoose] at hstep
  by_cases hle : i.val + 1 ≤ ℓ.val
  · rw [if_pos hle] at hstep
    have hl : (π n).label = 2 := by rw [hstep]; rfl
    refine Or.inl ⟨hle, hl, by rw [hstep]; rfl, ?_⟩
    rw [hmem, if_pos hl]
  · rw [if_neg hle] at hstep
    have hl : (π n).label = 1 := by rw [hstep]; rfl
    refine Or.inr ⟨hle, hl, by rw [hstep]; rfl, ?_⟩
    rw [hmem, if_neg (by rw [hl]; decide)]

/-- Away from the states `p_i` the pointer does not move. -/
theorem up_other_step {π : ℕ → (Gs s hs).arena.Edge} (n : ℕ)
    (hi : ∀ i : Fin s, (π n).src.2 ≠ .p i) :
    (upStrategy s hs).memory ((Gs s hs).arena.hist π (n + 1)) =
      (upStrategy s hs).memory ((Gs s hs).arena.hist π n) := by
  rw [memory_hist_succ]
  change upUpdate s hs _ (π n) = _
  unfold upUpdate
  rcases h : (π n).src.2 with _ | j | j
  · rfl
  · rfl
  · exact absurd h (hi j)

/-- With finitely many priorities 3, the play has finitely many priorities 2: each priority 2
strictly raises the pointer, and nothing lowers it. -/
theorem up_not_max_two {π : ℕ → (Gs s hs).arena.Edge} (hπ : (Gs s hs).arena.IsPlay π)
    (hc : (upStrategy s hs).toStrategy.Consistent π)
    (hk : IsMaxInfOften (fun n => (π n).label) 1) : False := by
  set ℓ : ℕ → ℕ := fun n => ((upStrategy s hs).memory ((Gs s hs).arena.hist π n)).val with hℓ
  obtain ⟨N, hN⟩ := IsMaxInfOften.eventually_le hk
  have step : ∀ n, N ≤ n → ℓ n ≤ ℓ (n + 1) ∧ ((π n).label = 1 → ℓ n < ℓ (n + 1)) := by
    intro n hn
    by_cases hp : ∃ i : Fin s, (π n).src.2 = .p i
    · obtain ⟨i, hi⟩ := hp
      rcases up_p_step hπ hc n hi with ⟨-, hl, -⟩ | ⟨hle, -, -, hm⟩
      · have := hN n hn
        simp only [hl] at this
        exact absurd this (by decide)
      · simp only [hℓ, hm]
        omega
    · push Not at hp
      have hm := up_other_step (π := π) n hp
      refine ⟨by simp only [hℓ, hm]; exact le_rfl, fun hl => ?_⟩
      obtain ⟨i, hi⟩ := edge_label_ne_zero (π n) (by rw [hl]; decide)
      exact absurd hi (hp i)
  have mono : ∀ k, ℓ N ≤ ℓ (N + k) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (step (N + k) (by omega)).1
  have mono' : ∀ n m, N ≤ n → n ≤ m → ℓ n ≤ ℓ m := by
    intro n m hn hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (by omega)).trans (step (n + k) (by omega)).1
  have grow : ∀ k, ∃ n, N ≤ n ∧ k ≤ ℓ n := by
    intro k
    induction k with
    | zero => exact ⟨N, le_rfl, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨n, hn, hkn⟩ := ih
      obtain ⟨m, hm, hlm⟩ := InfOften.exists_ge hk.1 n
      have h1 := mono' n m hn hm
      have h2 := (step m (by omega)).2 hlm
      exact ⟨m + 1, by omega, by omega⟩
  obtain ⟨n, -, hn⟩ := grow (s + 1)
  have := ((upStrategy s hs).memory ((Gs s hs).arena.hist π n)).isLt
  simp only [hℓ] at hn
  omega

/-- With infinitely many priorities 3, the highest direction seen infinitely often is even. -/
theorem up_w3 {π : ℕ → (Gs s hs).arena.Edge} (hπ : (Gs s hs).arena.IsPlay π)
    (hc : (upStrategy s hs).toStrategy.Consistent π)
    (hk : IsMaxInfOften (fun n => (π n).label) 2) : (Gs s hs).arena.branch π ∈ GsW3 s := by
  rw [branch_eq]
  obtain ⟨j, hj, -⟩ := exists_unique_isMaxInfOften fun n => (π n).dir
  refine ⟨j, hj, ?_⟩
  by_contra hodd
  set I := j.val / 2 with hI
  have hjI : j.val = 2 * I := by
    rw [Nat.even_add_one, not_not] at hodd
    obtain ⟨r, hr⟩ := hodd
    omega
  have hIs : I < s := by have := j.isLt; omega
  set ℓ : ℕ → ℕ := fun n => ((upStrategy s hs).memory ((Gs s hs).arena.hist π n)).val with hℓ
  obtain ⟨N, hN⟩ := IsMaxInfOften.eventually_le hj
  have hdir : ∀ n, N ≤ n → (π n).dir.val ≤ 2 * I := fun n hn => by
    have := hN n hn
    rw [Fin.le_def] at this
    omega
  obtain ⟨T, hT, hlT⟩ := InfOften.exists_ge hk.1 N
  -- the pointer stays at most `I` after the priority 3 at time `T`
  have hbound : ∀ k, ℓ (T + 1 + k) ≤ I := by
    intro k
    induction k with
    | zero =>
      obtain ⟨i, hi⟩ := edge_label_ne_zero (π T) (by rw [hlT]; decide)
      rcases up_p_step hπ hc T hi with ⟨-, -, -, hm⟩ | ⟨-, hl, -⟩
      · simp only [hℓ, Nat.add_zero, hm, Fin.val_zero, Nat.zero_le]
      · rw [hlT] at hl
        exact absurd hl (by decide)
    | succ k ih =>
      have hn : N ≤ T + 1 + k := by omega
      by_cases hp : ∃ i : Fin s, (π (T + 1 + k)).src.2 = .p i
      · obtain ⟨i, hi⟩ := hp
        rcases up_p_step hπ hc (T + 1 + k) hi with ⟨-, -, -, hm⟩ | ⟨-, -, hd, hm⟩
        · simp only [hℓ, ← Nat.add_assoc, hm, Fin.val_zero, Nat.zero_le]
        · have := hdir _ hn
          simp only [hℓ, ← Nat.add_assoc, hm]
          omega
      · push Not at hp
        simp only [hℓ, ← Nat.add_assoc, up_other_step _ hp]
        exact ih
  have hbound' : ∀ n, T + 1 ≤ n → ℓ n ≤ I := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hbound k
  -- a position `q̂` after `T + 1`
  obtain ⟨T2, hT2, hlT2⟩ := InfOften.exists_ge hk.1 (T + 2)
  obtain ⟨m0, rfl⟩ : ∃ m0, T2 = m0 + 1 := ⟨T2 - 1, by omega⟩
  have hhat : (π m0).src.2 = .hat := by
    obtain ⟨i, hi⟩ := edge_label_ne_zero (π (m0 + 1)) (by rw [hlT2]; decide)
    rw [src_succ hπ] at hi
    exact (edge_tgt_p _ hi).1
  -- from `m0` on, the play visits only `q̂` and states of levels below `I`
  let Inv : ℕ → Prop := fun n => (π n).src.2 = .hat ∨
    (∃ i : Fin s, (π n).src.2 = .p i ∧ i.val < I) ∨ (∃ i : Fin s, (π n).src.2 = .q i ∧ i.val < I)
  have hinv : ∀ k, Inv (m0 + k) := by
    intro k
    induction k with
    | zero => exact Or.inl hhat
    | succ k ih =>
      have hn : T + 1 ≤ m0 + k := by omega
      rw [← Nat.add_assoc]
      rcases ih with h | ⟨i, hi, hiI⟩ | ⟨i, hi, hiI⟩
      · obtain ⟨i, -, hd, ht⟩ := edge_hat _ h
        refine Or.inr (Or.inl ⟨i, by rw [src_succ hπ, ht], ?_⟩)
        have hiI : i.val ≤ I := by have := hdir _ (by omega : N ≤ m0 + k); omega
        rcases Nat.lt_or_ge i.val I with hlt | hge
        · exact hlt
        · exfalso
          have hp : (π (m0 + k + 1)).src.2 = .p i := by rw [src_succ hπ, ht]
          have hm := up_other_step (π := π) (m0 + k) (fun j hj => by rw [h] at hj; cases hj)
          rcases up_p_step hπ hc _ hp with ⟨hle, -⟩ | ⟨-, -, hd', -⟩
          · have := hbound' (m0 + k) hn
            simp only [hℓ] at this
            rw [hm] at hle
            omega
          · have := hdir _ (by omega : N ≤ m0 + k + 1)
            omega
      · refine Or.inr (Or.inr ⟨i, ?_, hiI⟩)
        rw [src_succ hπ, (edge_p _ hi).1]
      · rcases (edge_q _ hi).2.2 with ht | ht
        · exact Or.inr (Or.inr ⟨i, by rw [src_succ hπ, ht], hiI⟩)
        · exact Or.inl (by rw [src_succ hπ, ht])
  -- hence the direction `j = c_{2I+1}` does not occur after `m0`
  obtain ⟨n, hn, hjn⟩ := InfOften.exists_ge hj.1 m0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hval : (π (m0 + k)).dir.val = 2 * I := by rw [hjn, hjI]
  rcases hinv k with h | ⟨i, hi, hiI⟩ | ⟨i, hi, hiI⟩
  · obtain ⟨i, -, hd, ht⟩ := edge_hat _ h
    rcases hinv (k + 1) with h' | ⟨i', hi', hiI'⟩ | ⟨i', hi', -⟩
    · rw [← Nat.add_assoc, src_succ hπ, ht] at h'
      cases h'
    · rw [← Nat.add_assoc, src_succ hπ, ht] at hi'
      cases hi'
      omega
    · rw [← Nat.add_assoc, src_succ hπ, ht] at hi'
      cases hi'
  · rcases (edge_p _ hi).2 with ⟨-, hd⟩ | ⟨-, hd⟩ <;> omega
  · have := (edge_q _ hi).2.1
    omega

/-- Eve wins `G_s` with the pointer strategy. -/
theorem upStrategy_wins : (Gs s hs).toGame.IsWinning (upStrategy s hs).toStrategy := by
  intro π hπ hc
  change (Gs s hs).eveWins π
  obtain ⟨k, hk, -⟩ := exists_unique_isMaxInfOften fun n => (π n).label
  refine ⟨k, hk, ?_⟩
  fin_cases k
  · exact Set.mem_univ _
  · exact (up_not_max_two hπ hc hk).elim
  · exact up_w3 hπ hc hk

/-- "Actually, Eve can win using `s + 1` memory states" (p. 29). -/
theorem upper (s : ℕ) (hs : 0 < s) : WinsWithMemory (Gs s hs).toGame .eve (Fin (s + 1)) :=
  ⟨upStrategy s hs, upStrategy_wins⟩

end BCMPK2

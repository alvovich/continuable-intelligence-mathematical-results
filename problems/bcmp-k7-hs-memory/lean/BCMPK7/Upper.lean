import BCMPK7.Edges

/-!
# Eve wins `H_s` with `s + 1` memory states

A pointer memory `ℓ ∈ {0, …, s}`: Eve's priority-3 edge sets `ℓ := 0`, her priority-2 edge
entering `q_j` sets `ℓ := j + 1`, and every other edge leaves `ℓ` unchanged. At a node whose last
letter is `c_{2j+1}` (a request of paper level `j + 1`), Eve produces priority 3 if `ℓ ≥ j + 1`
and priority 2 otherwise; at the other positions of `p` (not reachable) she takes the totality
edge. This is the pointer strategy of `G_s`; the proof follows the one for `G_s`, with the
invariant "after the last priority 3 seen, every state has level below the top direction" read on
the states `q_i` and on the request letters.
-/

set_option autoImplicit false

namespace BCMPK7

open BCMP BCMPK2

variable (s : ℕ) (hs : 0 < s)

/-- Eve's priority-3 answer at `(w, p)` for a node ending in `c_{2j+1}`. -/
def edge3 (w : List (Fin (2 * s))) (j : Fin s)
    (hw : w.getLast?.map Fin.val = some (2 * j.val)) : (Hs s hs).arena.Edge :=
  ⟨(w, .p), 2, ⟨0, by omega⟩, .q j, Or.inl ⟨j, hw, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- Eve's priority-2 answer at `(w, p)` for a node ending in `c_{2j+1}`. -/
def edge2 (w : List (Fin (2 * s))) (j : Fin s)
    (hw : w.getLast?.map Fin.val = some (2 * j.val)) : (Hs s hs).arena.Edge :=
  ⟨(w, .p), 1, ⟨2 * j.val + 1, by omega⟩, .q j, Or.inl ⟨j, hw, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- The totality edge at `(w, p)` for a node without a request letter at its end. -/
def edgeT (w : List (Fin (2 * s)))
    (hw : ∀ j : Fin s, w.getLast?.map Fin.val ≠ some (2 * j.val)) : (Hs s hs).arena.Edge :=
  ⟨(w, .p), 0, ⟨0, by omega⟩, .q ⟨0, hs⟩, Or.inr ⟨hw, rfl, rfl, ⟨0, hs⟩, rfl, rfl⟩⟩

/-- The pointer after a priority-2 edge entering a state. -/
def ptrOf : HState s → Fin (s + 1) → Fin (s + 1)
  | .q j, _ => ⟨j.val + 1, by omega⟩
  | .p, ℓ => ℓ

/-- The pointer update. -/
def upUpdate (ℓ : Fin (s + 1)) (e : (Hs s hs).arena.Edge) : Fin (s + 1) :=
  if e.label = 2 then 0 else if e.label = 1 then ptrOf s e.tgt ℓ else ℓ

open Classical in
/-- The pointer choice at `p`. -/
noncomputable def upChoose (ℓ : Fin (s + 1)) :
    (v : Pos (Fin (2 * s)) (HState s)) → (Hs s hs).arena.owner v = .eve → (Hs s hs).arena.Edge
  | (w, .p), _ =>
    if h : ∃ j : Fin s, w.getLast?.map Fin.val = some (2 * j.val) then
      if h.choose.val + 1 ≤ ℓ.val then edge3 s hs w h.choose h.choose_spec
      else edge2 s hs w h.choose h.choose_spec
    else edgeT s hs w fun j hj => h ⟨j, hj⟩
  | (_, .q _), h => nomatch h

/-- The pointer strategy with memory `Fin (s + 1)`. -/
noncomputable def upStrategy : MemStrategy (Hs s hs).arena .eve (Fin (s + 1)) where
  init := 0
  update := upUpdate s hs
  choose := upChoose s hs
  choose_src := by
    rintro ℓ ⟨w, _ | i⟩ h
    · simp only [upChoose]
      split
      · split <;> rfl
      · rfl
    · exact nomatch h

variable {s hs}

theorem upChoose_level (ℓ : Fin (s + 1)) (w : List (Fin (2 * s))) (j : Fin s)
    (hw : w.getLast?.map Fin.val = some (2 * j.val)) (ho : (Hs s hs).arena.owner (w, .p) = .eve) :
    upChoose s hs ℓ (w, .p) ho =
      if j.val + 1 ≤ ℓ.val then edge3 s hs w j hw else edge2 s hs w j hw := by
  have hex : ∃ j : Fin s, w.getLast?.map Fin.val = some (2 * j.val) := ⟨j, hw⟩
  have hc : hex.choose = j := by
    have h2 : some (2 * hex.choose.val) = some (2 * j.val) := hex.choose_spec.symm.trans hw
    have h3 := Option.some.inj h2
    exact Fin.ext (by omega)
  simp only [upChoose, dif_pos hex]
  subst hc
  rfl

/-- One step of a play consistent with the pointer strategy from `p` at a node ending in a request
letter of level `j`. -/
theorem up_p_step {π : ℕ → (Hs s hs).arena.Edge} (hπ : (Hs s hs).arena.IsPlay π)
    (hc : (upStrategy s hs).toStrategy.Consistent π) (n : ℕ) (hi : (π n).src.2 = .p) {j : Fin s}
    (hw : (π n).src.1.getLast?.map Fin.val = some (2 * j.val)) :
    let ℓ := (upStrategy s hs).memory ((Hs s hs).arena.hist π n)
    (π n).tgt = .q j ∧
    ((j.val + 1 ≤ ℓ.val ∧ (π n).label = 2 ∧ (π n).dir.val = 0 ∧
        (upStrategy s hs).memory ((Hs s hs).arena.hist π (n + 1)) = 0) ∨
      (¬ j.val + 1 ≤ ℓ.val ∧ (π n).label = 1 ∧ (π n).dir.val = 2 * j.val + 1 ∧
        ((upStrategy s hs).memory ((Hs s hs).arena.hist π (n + 1))).val = j.val + 1)) := by
  intro ℓ
  have hsrc : (π n).src = ((π n).src.1, .p) := Prod.ext rfl hi
  have hstep := consistent_step (upStrategy s hs) hπ hc n (by rw [hsrc]; rfl)
  rw [choose_congr (upStrategy s hs) _ hsrc _ (owner_p _)] at hstep
  have hmem := memory_hist_succ _ (upStrategy s hs) π n
  change _ = upUpdate s hs ℓ (π n) at hmem
  have hstep' : π n = upChoose s hs ℓ ((π n).src.1, .p) (owner_p _) := hstep
  rw [upChoose_level ℓ _ j hw] at hstep'
  by_cases hle : j.val + 1 ≤ ℓ.val
  · rw [if_pos hle] at hstep'
    have hl : (π n).label = 2 := by rw [hstep']; rfl
    refine ⟨by rw [hstep']; rfl, Or.inl ⟨hle, hl, by rw [hstep']; rfl, ?_⟩⟩
    rw [hmem, upUpdate, if_pos hl]
  · rw [if_neg hle] at hstep'
    have hl : (π n).label = 1 := by rw [hstep']; rfl
    have ht : (π n).tgt = .q j := by rw [hstep']; rfl
    refine ⟨ht, Or.inr ⟨hle, hl, by rw [hstep']; rfl, ?_⟩⟩
    rw [hmem, upUpdate, if_neg (by rw [hl]; decide), if_pos hl, ht]
    rfl

/-- An edge with label 0 leaves the pointer unchanged. -/
theorem up_zero_step {π : ℕ → (Hs s hs).arena.Edge} (n : ℕ) (hl : (π n).label = 0) :
    (upStrategy s hs).memory ((Hs s hs).arena.hist π (n + 1)) =
      (upStrategy s hs).memory ((Hs s hs).arena.hist π n) := by
  rw [memory_hist_succ]
  change upUpdate s hs _ (π n) = _
  rw [upUpdate, if_neg (by rw [hl]; decide), if_neg (by rw [hl]; decide)]

/-- Every step: a label-0 edge keeps the pointer, otherwise it is an answer of `up_p_step`. -/
theorem up_step {π : ℕ → (Hs s hs).arena.Edge} (hπ : (Hs s hs).arena.IsPlay π)
    (hc : (upStrategy s hs).toStrategy.Consistent π) (n : ℕ) :
    let ℓ := (upStrategy s hs).memory ((Hs s hs).arena.hist π n)
    let ℓ' := (upStrategy s hs).memory ((Hs s hs).arena.hist π (n + 1))
    ((π n).label = 0 ∧ ℓ' = ℓ) ∨
    ((π n).label = 2 ∧ ℓ' = 0) ∨
    (∃ j : Fin s, (π n).label = 1 ∧ ¬ j.val + 1 ≤ ℓ.val ∧ (π n).dir.val = 2 * j.val + 1 ∧
      ℓ'.val = j.val + 1) := by
  intro ℓ ℓ'
  by_cases hl : (π n).label = 0
  · exact Or.inl ⟨hl, up_zero_step n hl⟩
  · obtain ⟨hp, j, hj⟩ := edge_label_ne_zero (π n) hl
    rcases (up_p_step hπ hc n hp hj).2 with ⟨-, h2, -, hm⟩ | ⟨hle, h1, hd, hm⟩
    · exact Or.inr (Or.inl ⟨h2, hm⟩)
    · exact Or.inr (Or.inr ⟨j, h1, hle, hd, hm⟩)

/-- With finitely many priorities 3, the play has finitely many priorities 2: each priority 2
strictly raises the pointer, and nothing lowers it. -/
theorem up_not_max_two {π : ℕ → (Hs s hs).arena.Edge} (hπ : (Hs s hs).arena.IsPlay π)
    (hc : (upStrategy s hs).toStrategy.Consistent π)
    (hk : IsMaxInfOften (fun n => (π n).label) 1) : False := by
  set ℓ : ℕ → ℕ := fun n => ((upStrategy s hs).memory ((Hs s hs).arena.hist π n)).val with hℓ
  obtain ⟨N, hN⟩ := IsMaxInfOften.eventually_le hk
  have step : ∀ n, N ≤ n → ℓ n ≤ ℓ (n + 1) ∧ ((π n).label = 1 → ℓ n < ℓ (n + 1)) := by
    intro n hn
    rcases up_step hπ hc n with ⟨hl, hm⟩ | ⟨hl, -⟩ | ⟨j, hl, hle, -, hm⟩
    · refine ⟨by simp only [hℓ, hm]; exact le_rfl, fun h1 => ?_⟩
      rw [hl] at h1
      exact absurd h1 (by decide)
    · have := hN n hn
      simp only [hl] at this
      exact absurd this (by decide)
    · simp only [hℓ, hm]
      omega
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
  have := ((upStrategy s hs).memory ((Hs s hs).arena.hist π n)).isLt
  simp only [hℓ] at hn
  omega

/-- With infinitely many priorities 3, the highest direction seen infinitely often is even. -/
theorem up_w3 {π : ℕ → (Hs s hs).arena.Edge} (hπ : (Hs s hs).arena.IsPlay π)
    (hc : (upStrategy s hs).toStrategy.Consistent π)
    (hk : IsMaxInfOften (fun n => (π n).label) 2) : (Hs s hs).arena.branch π ∈ GsW3 s := by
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
  set ℓ : ℕ → ℕ := fun n => ((upStrategy s hs).memory ((Hs s hs).arena.hist π n)).val with hℓ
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
      rcases up_step hπ hc T with ⟨hl, -⟩ | ⟨-, hm⟩ | ⟨-, hl, -⟩
      · rw [hlT] at hl
        exact absurd hl (by decide)
      · simp only [hℓ, Nat.add_zero, hm, Fin.val_zero, Nat.zero_le]
      · rw [hlT] at hl
        exact absurd hl (by decide)
    | succ k ih =>
      have hn : N ≤ T + 1 + k := by omega
      rcases up_step hπ hc (T + 1 + k) with ⟨-, hm⟩ | ⟨-, hm⟩ | ⟨j', -, -, hd, hm⟩
      · simp only [hℓ, ← Nat.add_assoc, hm]
        exact ih
      · simp only [hℓ, ← Nat.add_assoc, hm, Fin.val_zero, Nat.zero_le]
      · have := hdir _ hn
        simp only [hℓ, ← Nat.add_assoc, hm]
        omega
  have hbound' : ∀ n, T + 1 ≤ n → ℓ n ≤ I := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hbound k
  -- after `T`, no request of level `I` is made
  have hnoreq : ∀ n, T + 1 ≤ n → (π n).dir.val = 2 * I → (π n).tgt = .p → False := by
    intro n hn hd ht
    have hp : (π (n + 1)).src.2 = .p := by rw [src_succ hπ, ht]
    have hw : (π (n + 1)).src.1.getLast?.map Fin.val = some (2 * (⟨I, hIs⟩ : Fin s).val) := by
      rw [src_succ_node hπ]
      simp [hd]
    rcases (up_p_step hπ hc (n + 1) hp hw).2 with ⟨hle, -⟩ | ⟨-, -, hd', -⟩
    · have := hbound' (n + 1) (by omega)
      simp only [hℓ] at this
      change I + 1 ≤ _ at hle
      omega
    · have := hdir (n + 1) (by omega)
      change _ = 2 * I + 1 at hd'
      omega
  -- a priority 3 after `T + 1`
  obtain ⟨T2, hT2, hlT2⟩ := InfOften.exists_ge hk.1 (T + 1)
  obtain ⟨hpT2, j0, hj0⟩ := edge_label_ne_zero (π T2) (by rw [hlT2]; decide)
  have hj0I : j0.val < I ∧ (π T2).tgt = .q j0 := by
    obtain ⟨ht, h⟩ := up_p_step hπ hc T2 hpT2 hj0
    rcases h with ⟨hle, -⟩ | ⟨-, hl, -⟩
    · have := hbound' T2 (by omega)
      simp only [hℓ] at this
      exact ⟨by omega, ht⟩
    · rw [hlT2] at hl
      exact absurd hl (by decide)
  -- from `T2 + 1` on, the play visits only states of levels below `I`
  let Inv : ℕ → Prop := fun n =>
    ((π n).src.2 = .p ∧
        ∃ i : Fin s, i.val < I ∧ (π n).src.1.getLast?.map Fin.val = some (2 * i.val)) ∨
      (∃ i : Fin s, i.val < I ∧ (π n).src.2 = .q i)
  have hinv : ∀ k, Inv (T2 + 1 + k) := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨j0, hj0I.1, by rw [Nat.add_zero, src_succ hπ, hj0I.2]⟩
    | succ k ih =>
      have hn : T + 1 ≤ T2 + 1 + k := by omega
      rw [← Nat.add_assoc]
      rcases ih with ⟨hp, i, hiI, hw⟩ | ⟨i, hiI, hq⟩
      · refine Or.inr ⟨i, hiI, ?_⟩
        rw [src_succ hπ, (up_p_step hπ hc _ hp hw).1]
      · rcases (edge_q _ hq).2 with ⟨hd, ht | ⟨i', hi', ht⟩⟩ | ⟨j', hd, ht⟩
        · exact Or.inr ⟨i, hiI, by rw [src_succ hπ, ht]⟩
        · exact Or.inr ⟨i', by rw [Fin.lt_def] at hi'; omega, by rw [src_succ hπ, ht]⟩
        · have hj'I : j'.val ≤ I := by have := hdir _ (by omega : N ≤ T2 + 1 + k); omega
          rcases Nat.lt_or_ge j'.val I with hlt | hge
          · refine Or.inl ⟨by rw [src_succ hπ, ht], j', hlt, ?_⟩
            rw [src_succ_node hπ]
            simp [hd]
          · exact (hnoreq _ hn (by omega) ht).elim
  -- hence the direction `j = c_{2I+1}` does not occur after `T2`
  obtain ⟨n, hn, hjn⟩ := InfOften.exists_ge hj.1 (T2 + 1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hval : (π (T2 + 1 + k)).dir.val = 2 * I := by rw [hjn, hjI]
  rcases hinv k with ⟨hp, i, hiI, hw⟩ | ⟨i, hiI, hq⟩
  · rcases (up_p_step hπ hc _ hp hw).2 with ⟨-, -, hd, -⟩ | ⟨-, -, hd, -⟩ <;> omega
  · rcases (edge_q _ hq).2 with ⟨hd, -⟩ | ⟨j', hd, ht⟩
    · omega
    · exact hnoreq _ (by omega) hval ht

/-- Eve wins `H_s` with the pointer strategy. -/
theorem upStrategy_wins : (Hs s hs).toGame.IsWinning (upStrategy s hs).toStrategy := by
  intro π hπ hc
  change (Hs s hs).eveWins π
  obtain ⟨k, hk, -⟩ := exists_unique_isMaxInfOften fun n => (π n).label
  refine ⟨k, hk, ?_⟩
  fin_cases k
  · exact Set.mem_univ _
  · exact (up_not_max_two hπ hc hk).elim
  · exact up_w3 hπ hc hk

/-- Eve wins `H_s` with `s + 1` memory states. -/
theorem upper (s : ℕ) (hs : 0 < s) : WinsWithMemory (Hs s hs).toGame .eve (Fin (s + 1)) :=
  ⟨upStrategy s hs, upStrategy_wins⟩

end BCMPK7

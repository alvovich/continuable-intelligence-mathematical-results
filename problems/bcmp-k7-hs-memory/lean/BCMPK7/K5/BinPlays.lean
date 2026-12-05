import BCMPK7.K5.Arena

/-!
# Lemma 9 of the accompanying note on the binary simulation: plays of `G` and of `bin G`
correspond block by block

* `encPlay π`: the binary play of a play `π` of `G`, block `n` being `binEdge (π n)`; it is a play
  of the binary arena (`encPlay_isPlay`).
* Every play of the binary arena is `encPlay π` for a play `π` of `G` (`exists_play_of_binPlay`),
  by the block lemma applied to each block.
* The branch of `encPlay π` decodes to the branch of `π`, and the maximal label seen infinitely
  often is the same on both plays, because the labels inside blocks are `0`, the least label
  (`eveWins_encPlay`, `wonBy_encPlay`).
-/

set_option autoImplicit false

namespace BCMPK5

open BCMP

/-- Every `t` is `b n + r` with `r < b`. -/
theorem forall_block {b : ℕ} (hb : 0 < b) {P : ℕ → Prop} (h : ∀ n (r : Fin b), P (b * n + r))
    (t : ℕ) : P t := by
  have := h (t / b) ⟨t % b, Nat.mod_lt _ hb⟩
  simpa [Nat.div_add_mod] using this

section Plays

variable {D Q : Type} {k b : ℕ} {G : PrioritizedGame D Q k} {K : BlockCode D b} {hk : 0 < k}

variable (G K hk) in
/-- The binary play of a play of `G`: step `b n + r` is binary edge `r` of the block of `π n`. -/
noncomputable def encPlay (π : ℕ → G.arena.Edge) : ℕ → (binArena G K hk).Edge :=
  fun t => binEdge G K hk (π (t / b)) ⟨t % b, Nat.mod_lt _ K.pos⟩

variable (G K hk) in
/-- The sequence of edges of `G` read from the last binary edges of the blocks. -/
noncomputable def decPlay (π' : ℕ → (binArena G K hk).Edge) : ℕ → G.arena.Edge :=
  fun n => toG G K hk (π' (b * n + (b - 1)))

theorem encPlay_block (π : ℕ → G.arena.Edge) (n : ℕ) (r : Fin b) :
    encPlay G K hk π (b * n + r) = binEdge G K hk (π n) r := by
  have h1 := block_div (n := n) r.isLt
  have h3 : (⟨(b * n + r) % b, Nat.mod_lt _ K.pos⟩ : Fin b) = r := Fin.ext (block_mod r.isLt)
  simp only [encPlay, h3, h1]

theorem encPlay_label (π : ℕ → G.arena.Edge) (t : ℕ) :
    (encPlay G K hk π t).label = if t % b + 1 < b then ⟨0, hk⟩ else (π (t / b)).label := rfl

theorem encPlay_dir (π : ℕ → G.arena.Edge) (t : ℕ) :
    (encPlay G K hk π t).dir = K.c (π (t / b)).dir ⟨t % b, Nat.mod_lt _ K.pos⟩ := rfl

/-- The binary play of a play of `G` is a play of the binary arena. -/
theorem encPlay_isPlay {π : ℕ → G.arena.Edge} (hπ : G.arena.IsPlay π) :
    (binArena G K hk).IsPlay (encPlay G K hk π) := by
  refine ⟨?_, forall_block K.pos fun n r => ?_⟩
  · simp only [encPlay, Nat.zero_div, Nat.zero_mod]
    rw [binEdge_src_zero, hπ.1]
    rfl
  · by_cases hr : (r : ℕ) + 1 < b
    · have h1 : b * n + r + 1 = b * n + ((⟨r + 1, hr⟩ : Fin b) : ℕ) := rfl
      rw [h1, encPlay_block, encPlay_block, binEdge_target_inter _ _ hr]
    · have hr' : (r : ℕ) + 1 = b := by omega
      have h1 : b * n + r + 1 = b * (n + 1) + ((⟨0, K.pos⟩ : Fin b) : ℕ) := by
        simp only [Nat.mul_succ]
        omega
      rw [h1, encPlay_block, encPlay_block, binEdge_src_zero, binEdge_target_last _ _ hr',
        hπ.2 n]

/-- **Lemma 9 (2) of the accompanying note on the binary simulation.** Every play of the binary
arena is the binary play of a play of `G`. -/
theorem exists_play_of_binPlay {π' : ℕ → (binArena G K hk).Edge}
    (h : (binArena G K hk).IsPlay π') :
    ∃ π : ℕ → G.arena.Edge, G.arena.IsPlay π ∧ π' = encPlay G K hk π := by
  have hblk : ∀ n u q, (π' (b * n)).src = (K.encL u, q) →
      (decPlay G K hk π' n).src = (u, q) ∧
        ∀ r : Fin b, π' (b * n + r) = binEdge G K hk (decPlay G K hk π' n) r :=
    fun n u q h0 => block (fun r => π' (b * n + r)) u q h0 (fun r _ => h.2 (b * n + r))
  have h0 : (π' (b * 0)).src = (K.encL G.arena.init.1, G.arena.init.2) := by
    rw [Nat.mul_zero]
    exact h.1
  have hnext : ∀ n u q, (π' (b * n)).src = (K.encL u, q) →
      (π' (b * (n + 1))).src =
        (K.encL (decPlay G K hk π' n).target.1, (decPlay G K hk π' n).target.2) := by
    intro n u q hn
    have := K.pos
    have hb1 : b * (n + 1) = b * n + (b - 1) + 1 := by rw [Nat.mul_succ]; omega
    have hr := (hblk n u q hn).2 ⟨b - 1, by omega⟩
    simp only at hr
    rw [hb1, h.2, hr, binEdge_target_last _ _ (by simp only; omega)]
  have halign : ∀ n, (π' (b * n)).src =
      (K.encL (decPlay G K hk π' n).src.1, (decPlay G K hk π' n).src.2) := by
    intro n
    induction n with
    | zero => rw [(hblk 0 _ _ h0).1]; exact h0
    | succ n ih =>
      have hs := hnext n _ _ ih
      rw [(hblk (n + 1) _ _ hs).1]
      exact hs
  refine ⟨decPlay G K hk π', ⟨(hblk 0 _ _ h0).1, fun n => ?_⟩, ?_⟩
  · exact (hblk (n + 1) _ _ (hnext n _ _ (halign n))).1
  · exact funext (forall_block K.pos fun n r => by
      rw [encPlay_block, (hblk n _ _ (halign n)).2 r])

/-! ## Branch and labels -/

theorem branch_encPlay (π : ℕ → G.arena.Edge) :
    (binArena G K hk).branch (encPlay G K hk π) = encB K.c K.pos (G.arena.branch π) := by
  funext t
  have hlen : (binArena G K hk).init.1.length = b * G.arena.init.1.length := K.length_encL _
  unfold Arena.branch encB
  by_cases h1 : t < (binArena G K hk).init.1.length
  · have h2 : t / b < G.arena.init.1.length := Nat.div_lt_of_lt_mul (hlen ▸ h1)
    beta_reduce
    rw [dif_pos h1, dif_pos h2]
    have hg : (binArena G K hk).init.1[t]'h1 = (K.encL G.arena.init.1).getD t false :=
      (List.getD_eq_getElem _ _ _).symm
    rw [hg, K.getD_encL _ _ (hlen ▸ h1), List.getD_eq_getElem _ _ h2]
  · have h2 : ¬ t / b < G.arena.init.1.length := fun h2 =>
      h1 (by rw [hlen, Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul K.pos).mp h2)
    beta_reduce
    rw [dif_neg h1, dif_neg h2]
    push Not at h1
    rw [hlen] at h1 ⊢
    rw [encPlay_dir, Nat.sub_mul_div t b _]
    congr 1
    exact Fin.ext (Nat.sub_mul_mod h1)

theorem decB_branch_encPlay (π : ℕ → G.arena.Edge) :
    decB K.c K.d0 ((binArena G K hk).branch (encPlay G K hk π)) = G.arena.branch π := by
  rw [branch_encPlay, decB_encB K.c K.inj K.pos]

theorem infOften_enc_of (π : ℕ → G.arena.Edge) {i : Fin k}
    (h : InfOften (fun n => (π n).label) i) :
    InfOften (fun t => (encPlay G K hk π t).label) i := by
  rw [infOften_iff_forall_exists] at h ⊢
  intro N
  obtain ⟨n, hn, hi⟩ := h N
  have := K.pos
  refine ⟨b * n + (b - 1), ?_, ?_⟩
  · have : n ≤ b * n := Nat.le_mul_of_pos_left n K.pos
    omega
  · have he := encPlay_block (K := K) (hk := hk) π n ⟨b - 1, by omega⟩
    simp only at he
    simp only [he, binEdge]
    rw [if_neg (by omega)]
    exact hi

theorem infOften_of_enc (π : ℕ → G.arena.Edge) {j : Fin k} (hj : j ≠ ⟨0, hk⟩)
    (h : InfOften (fun t => (encPlay G K hk π t).label) j) :
    InfOften (fun n => (π n).label) j := by
  rw [infOften_iff_forall_exists] at h ⊢
  intro N
  obtain ⟨t, ht, hl⟩ := h (b * N)
  simp only [encPlay_label] at hl
  split_ifs at hl with hr
  · exact absurd hl.symm hj
  · refine ⟨t / b, ?_, hl⟩
    exact (Nat.le_div_iff_mul_le K.pos).mpr (by rw [Nat.mul_comm]; exact ht)

/-- The maximal label seen infinitely often is the same on `π` and on `encPlay π`. -/
theorem isMaxInfOften_enc (π : ℕ → G.arena.Edge) (i : Fin k) :
    IsMaxInfOften (fun t => (encPlay G K hk π t).label) i ↔
      IsMaxInfOften (fun n => (π n).label) i := by
  have back : ∀ i, IsMaxInfOften (fun n => (π n).label) i →
      IsMaxInfOften (fun t => (encPlay G K hk π t).label) i := by
    intro i hi
    refine ⟨infOften_enc_of π hi.1, fun j hj => ?_⟩
    by_cases hj0 : j = ⟨0, hk⟩
    · rw [hj0]
      exact Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    · exact hi.2 j (infOften_of_enc π hj0 hj)
  refine ⟨fun hi => ?_, back i⟩
  obtain ⟨j, hj, -⟩ := exists_unique_isMaxInfOften (fun n => (π n).label)
  rwa [hi.unique (back j hj)]

theorem eveWins_encPlay (π : ℕ → G.arena.Edge) :
    (binGame G K hk).eveWins (encPlay G K hk π) ↔ G.eveWins π := by
  unfold PrioritizedGame.eveWins
  constructor
  · rintro ⟨i, hi, hb⟩
    refine ⟨i, (isMaxInfOften_enc π i).mp hi, ?_⟩
    have hb' : (binArena G K hk).branch (encPlay G K hk π) ∈ decB K.c K.d0 ⁻¹' G.W i := hb
    rwa [Set.mem_preimage, decB_branch_encPlay] at hb'
  · rintro ⟨i, hi, hb⟩
    refine ⟨i, (isMaxInfOften_enc π i).mpr hi, ?_⟩
    change (binArena G K hk).branch (encPlay G K hk π) ∈ decB K.c K.d0 ⁻¹' G.W i
    rw [Set.mem_preimage, decB_branch_encPlay]
    exact hb

/-- The same player wins `π` in `G` and `encPlay π` in the binary game. -/
theorem wonBy_encPlay (π : ℕ → G.arena.Edge) (pl : Player) :
    (binGame G K hk).toGame.WonBy pl (encPlay G K hk π) ↔ G.toGame.WonBy pl π := by
  cases pl
  · exact not_congr (eveWins_encPlay π)
  · exact eveWins_encPlay π

end Plays

end BCMPK5

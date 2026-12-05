import ArborescencePacking.Sharp

/-!
# Further facts stated in the note

The value `2 p - ⌈p / k⌉` written with the rational ceiling, its size and its relation to the bound
of Theorem 4.2 of the source, the case `k = 2` with free roots, distances in glued digraphs, the
distance between the two states of `Sharp`, and Example 1.3 as the smallest case of that family.
-/

set_option autoImplicit false

namespace ArborescencePacking

open Finset

/-! ### The value -/

/-- The quotient `(p + k - 1) / k` of natural numbers is the ceiling of `p / k`. -/
theorem ceil_eq {k : ℕ} (hk : 1 ≤ k) (p : ℕ) : (p + k - 1) / k = ⌈(p : ℚ) / k⌉₊ := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  apply le_antisymm
  · have h : (p : ℚ) / k ≤ ⌈(p : ℚ) / k⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ hk'] at h
    have h' : p ≤ ⌈(p : ℚ) / k⌉₊ * k := by exact_mod_cast h
    have : p + k - 1 < (⌈(p : ℚ) / k⌉₊ + 1) * k := by
      rw [Nat.add_mul]; omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr this)
  · rw [Nat.ceil_le, div_le_iff₀ hk']
    have h1 := Nat.div_add_mod (p + k - 1) k
    have h2 := Nat.mod_lt (p + k - 1) hk
    have : p ≤ (p + k - 1) / k * k := by rw [Nat.mul_comm]; omega
    exact_mod_cast this

/-- The main theorem with the rational ceiling. -/
theorem maximum_ceil {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    Within k p (2 * p - ⌈(p : ℚ) / k⌉₊) ∧ WithinFree k p (2 * p - ⌈(p : ℚ) / k⌉₊) ∧
      Attained k p (2 * p - ⌈(p : ℚ) / k⌉₊) ∧ AttainedFree k p (2 * p - ⌈(p : ℚ) / k⌉₊) := by
  rw [← ceil_eq hk]
  exact maximum k hk p

theorem le_mul_ceil {k : ℕ} (hk : 1 ≤ k) (p : ℕ) : p ≤ k * ((p + k - 1) / k) := by
  have h1 := Nat.div_add_mod (p + k - 1) k
  have h2 := Nat.mod_lt (p + k - 1) hk
  omega

theorem ceil_le {k : ℕ} (hk : 1 ≤ k) (p : ℕ) : (p + k - 1) / k ≤ p := by
  rw [Nat.div_le_iff_le_mul_add_pred hk]
  have := Nat.le_mul_of_pos_left p hk
  omega

/-- The subtraction does not truncate, and the value is at least `p`. -/
theorem value_add {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    2 * p - (p + k - 1) / k + (p + k - 1) / k = 2 * p ∧ p ≤ 2 * p - (p + k - 1) / k := by
  have := ceil_le hk p
  omega

/-- For `k = 1` the value is `p`. -/
theorem value_one (p : ℕ) : 2 * p - (p + 1 - 1) / 1 = p := by omega

/-- For `1 ≤ p ≤ k` the value is `2 p - 1`. -/
theorem value_small {k p : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    2 * p - (p + k - 1) / k = 2 * p - 1 := by
  rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]

/-- The value is at most `(2 - 1 / k) p`, with equality exactly for the multiples `p` of `k`. -/
theorem value_ratio {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    k * (2 * p - (p + k - 1) / k) ≤ (2 * k - 1) * p ∧
      (k * (2 * p - (p + k - 1) / k) = (2 * k - 1) * p ↔ k ∣ p) := by
  have h1 := le_mul_ceil hk p
  have h2 : k * (2 * p - (p + k - 1) / k) + k * ((p + k - 1) / k) = (2 * k - 1) * p + p := by
    rw [← mul_add, (value_add hk p).1, ← Nat.succ_mul, show (2 * k - 1).succ = 2 * k by omega]
    ring
  refine ⟨by omega, fun h => ⟨(p + k - 1) / k, by omega⟩, fun ⟨m, hm⟩ => ?_⟩
  have h3 : (p + k - 1) / k = m := by
    rw [hm]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [mul_comm]; omega
    · rw [Nat.succ_mul, mul_comm]; omega
  rw [h3, ← hm] at h2
  rw [h3]
  omega

/-- The upper bound of Theorem 4.2 of the source. -/
def sourceBound (k p : ℕ) : ℕ :=
  if p ≤ k then p * (p + 1) / 2 else k * (k + 1) / 2 + (p - k) * k

theorem value_lt_sourceBound {k p : ℕ} (hk : 2 ≤ k) (hp : 3 ≤ p) :
    2 * p - (p + k - 1) / k < sourceBound k p := by
  unfold sourceBound
  split_ifs with hpk
  · rw [value_small (by omega) hpk]
    have : 2 * p ≤ p * (p + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    omega
  · have hn : 2 ≤ (p + k - 1) / k := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    rcases Nat.lt_or_ge k 3 with h3 | h3
    · obtain rfl : k = 2 := by omega
      omega
    · have h4 : 2 * k ≤ k * (k + 1) / 2 := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        nlinarith
      have h5 : (p - k) * 2 ≤ (p - k) * k := Nat.mul_le_mul_left _ hk
      omega

/-- The value is never above the bound of Theorem 4.2, and equals it exactly if `k = 1` or
`p ≤ 2`. -/
theorem value_le_sourceBound {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    2 * p - (p + k - 1) / k ≤ sourceBound k p ∧
      (2 * p - (p + k - 1) / k = sourceBound k p ↔ k = 1 ∨ p ≤ 2) := by
  by_cases h : k = 1 ∨ p ≤ 2
  · have heq : 2 * p - (p + k - 1) / k = sourceBound k p := by
      rcases h with rfl | h
      · rw [value_one]
        unfold sourceBound
        split_ifs with h1
        · interval_cases p <;> rfl
        · omega
      · rcases Nat.eq_zero_or_pos p with rfl | hp
        · simp [sourceBound]
        · unfold sourceBound
          split_ifs with h1
          · rw [value_small hp h1]
            interval_cases p <;> rfl
          · obtain rfl : k = 1 := by omega
            obtain rfl : p = 2 := by omega
            rfl
    exact ⟨heq.le, iff_of_true heq h⟩
  · have hlt := value_lt_sourceBound (k := k) (p := p) (by omega) (by omega)
    exact ⟨hlt.le, iff_of_false hlt.ne h⟩

/-! ### The auxiliary digraph of a pair -/

/-- If no arc of `S \ T` can be exchanged with an arc of `T \ S`, every inserted arc has a minimal
tight set, the arc that it replaces has its tail outside, and some removed arc lies inside. -/
theorem Multidigraph.exists_auxiliary {V A : Type*} [Finite V] [DecidableEq V] [DecidableEq A]
    {D : Multidigraph V A} {k : ℕ} {r : V} {S T : Finset A} (hS : S ∈ D.rootedFamily k r)
    (hT : T ∈ D.rootedFamily k r)
    (hex : ∀ a ∈ S \ T, ∀ f ∈ T \ S, insert f (S.erase a) ∉ D.rootedFamily k r)
    (φ : {a // a ∈ S \ T} ≃ {a // a ∈ T \ S}) (hφ : ∀ a, D.head (φ a).1 = D.head a.1) :
    ∃ X : {a // a ∈ S \ T} → Finset V,
      Multidigraph.MinTightK D k r S (fun i => i.1) (fun i => (φ i).1) X ∧
        ∀ i, ∃ j : {a // a ∈ S \ T}, D.Inside j.1 (X i) := by
  have hmin := fun i : {a // a ∈ S \ T} => Multidigraph.exists_minTightK hS
    (mem_sdiff.mp i.2).1 (mem_sdiff.mp (φ i).2).2 (hφ i) (hex _ i.2 _ (φ i).2)
  choose X hX using hmin
  have hM : Multidigraph.MinTightK D k r S (fun i => i.1) (fun i => (φ i).1) X :=
    ⟨fun i => (mem_sdiff.mp i.2).1, fun i => (hφ i).symm, fun i => (hX i).1,
      fun i => (hX i).2.1, fun i => (hX i).2.2.1, fun i => (hX i).2.2.2⟩
  refine ⟨X, hM, fun i => ?_⟩
  obtain ⟨l, hl1, hl2⟩ := Multidigraph.exists_entering (Multidigraph.cutCond_of_mem hT) φ i
    (hM.tight i) ⟨hM.out i, hM.headMem i⟩ (hM.inside i).1
  exact ⟨l, Multidigraph.inside_of_not_enters (by rw [← hφ l]; exact hl1.2) hl2⟩

/-! ### Two arborescences with free roots -/

/-- The maximum for `k = 2` with free roots. -/
theorem exact_free (p : ℕ) : WithinFree 2 p (3 * p / 2) ∧ AttainedFree 2 p (3 * p / 2) :=
  ⟨withinFree_two p, (attained_two p).free⟩

/-- For `k = 2` and `|S \ T| = 3` four exchanges suffice with free roots, and distance four
occurs. -/
theorem three_free : WithinFree 2 3 4 ∧ AttainedFree 2 3 4 := exact_free 3

/-! ### Glued digraphs and the sharp digraphs -/

/-- Distances add when two digraphs are glued at their roots. -/
theorem glue_isDistance {V A W B : Type*} [Finite V] [Finite W] [DecidableEq V] [DecidableEq A]
    [DecidableEq W] [DecidableEq B] {D : Multidigraph V A} {E : Multidigraph W B} {r : V} {s : W}
    {k m n : ℕ} {S S' : Finset A} {T T' : Finset B}
    (h : IsDistance (D.rootedFamily k r) S S' m) (h' : IsDistance (E.rootedFamily k s) T T' n) :
    IsDistance ((Multidigraph.glue D E r s).rootedFamily k (Multidigraph.wl r s r))
      (S.disjSum T) (S'.disjSum T') (m + n) := by
  have := Fintype.ofFinite V
  exact IsDistance.prod (fun _ _ => Multidigraph.glue_rootedFamily)
    (fun _ hU _ hU' => (D.rooted_card hU).trans (D.rooted_card hU').symm) h h'

/-- The two states of the digraph `Sharp.D` lie in `F_{k,r}`, differ in `q` arcs and have distance
`2 q - 1`. -/
theorem Sharp.distance {k q : ℕ} [NeZero q] (hk : q ≤ k) :
    Sharp.S q (Fin (k - q)) ∈ (Sharp.D q (Fin (k - q))).rootedFamily k .r ∧
    Sharp.T q (Fin (k - q)) ∈ (Sharp.D q (Fin (k - q))).rootedFamily k .r ∧
    (Sharp.S q (Fin (k - q)) \ Sharp.T q (Fin (k - q))).card = q ∧
    IsDistance ((Sharp.D q (Fin (k - q))).rootedFamily k .r) (Sharp.S q (Fin (k - q)))
      (Sharp.T q (Fin (k - q))) (2 * q - 1) := by
  have hq : 1 ≤ q := NeZero.one_le
  have hc : Fintype.card (ZMod q ⊕ Fin (k - q)) = k := by
    rw [Fintype.card_sum, ZMod.card, Fintype.card_fin]
    omega
  have hS := Sharp.S_mem (q := q) (κ := Fin (k - q))
  have hT := Sharp.T_mem (q := q) (κ := Fin (k - q))
  have hlow := fun l => Sharp.lower (q := q) (κ := Fin (k - q)) (l := l)
  rw [hc] at hS hT hlow
  obtain ⟨l, n, hln, hn, hseq⟩ :=
    exists_sequence_k _ _ (hq.trans hk) q _ hS _ hT Sharp.card_S_sdiff_T
  have h1 := hlow l hseq
  have h2 : n ≠ 0 := by
    rintro rfl
    omega
  obtain rfl : l = 2 * q - 1 := by omega
  refine ⟨hS, hT, Sharp.card_S_sdiff_T, hseq, fun m hm => ?_⟩
  have := hlow m hm
  omega

/-! ### Example 1.3 -/

/-- The vertices of `Sharp.D 2 (Fin 0)` as the vertices of Figure 1 of the source. -/
def Sharp.toExV : Sharp.SV (ZMod 2) → Fin 6
  | .x i => ![4, 2] i
  | .v i => ![1, 5] i
  | .w => 3
  | .r => 0

/-- The arcs of `Sharp.D 2 (Fin 0)` as the arcs of Figure 1 of the source. -/
def Sharp.toExA : Sharp.SA (ZMod 2) (Fin 0) → Fin 12
  | .x i (.inl j) => (![![7, 1], ![0, 6]] : Fin 2 → Fin 2 → Fin 12) i j
  | .v i (.inl j) => (![![2, 4], ![9, 11]] : Fin 2 → Fin 2 → Fin 12) i j
  | .w (.inl i) => ![5, 8] i
  | .f i => ![3, 10] i

/-- For `k = q = 2` the sharp digraph and its two states are those of Example 1.3. -/
theorem Sharp.example_iso : Function.Bijective Sharp.toExV ∧ Function.Bijective Sharp.toExA ∧
    (∀ a, Sharp.toExV ((Sharp.D 2 (Fin 0)).tail a) = Sanity.ex.tail (Sharp.toExA a) ∧
      Sharp.toExV ((Sharp.D 2 (Fin 0)).head a) = Sanity.ex.head (Sharp.toExA a)) ∧
    Sharp.toExV .r = 0 ∧ (Sharp.S 2 (Fin 0)).image Sharp.toExA = Sanity.exS ∧
    (Sharp.T 2 (Fin 0)).image Sharp.toExA = Sanity.exT := by
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩ <;> decide

/-! ### The cycle of the proof of the upper bound -/

section Cycle

open Multidigraph

variable {V A : Type*} [Finite V] [DecidableEq V] [DecidableEq A] {D : Multidigraph V A}
  {k : ℕ} {r : V} {S T : Finset A}

/-- The set `J` and the map `σ` of the minimal cycle, and the exchange of all its pairs. -/
theorem minimal_cycle (hS : S ∈ D.rootedFamily k r) (hT : T ∈ D.rootedFamily k r)
    (hne : (S \ T).Nonempty)
    (φ : {a // a ∈ S \ T} ≃ {a // a ∈ T \ S}) (hφ : ∀ a, D.head (φ a).1 = D.head a.1)
    {X : {a // a ∈ S \ T} → Finset V}
    (hM : MinTightK D k r S (fun i => i.1) (fun i => (φ i).1) X) :
    ∃ (J : Finset {a // a ∈ S \ T}) (σ : {a // a ∈ S \ T} → {a // a ∈ S \ T}), J.Nonempty ∧
      (∀ i ∈ J, σ i ∈ J) ∧ Set.InjOn σ J ∧
      (∀ i ∈ J, ∀ j ∈ J, D.Inside j.1 (X i) ↔ j = σ i) ∧
      (∀ K ⊆ J, K.Nonempty → (∀ i ∈ K, σ i ∈ K) → K = J) ∧
      (S \ J.image (fun i => i.1)) ∪ J.image (fun i => (φ i).1) ∈ D.rootedFamily k r := by
  have : Nonempty {a // a ∈ S \ T} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hout : ∀ i, ∃ j : {a // a ∈ S \ T}, D.Inside j.1 (X i) := by
    intro i
    obtain ⟨l, hl1, hl2⟩ := exists_entering (cutCond_of_mem hT) φ i (hM.tight i)
      ⟨hM.out i, hM.headMem i⟩ (hM.inside i).1
    exact ⟨l, inside_of_not_enters (by rw [← hφ l]; exact hl1.2) hl2⟩
  obtain ⟨J, σ, h1, h2, h3, h4, h5, h6⟩ := exists_minimal_cycle hout
  refine ⟨J, σ, h1, h2, h3, fun i hi j hj => ⟨h5 i hi j hj, ?_⟩, h6, ?_⟩
  · rintro rfl
    exact h4 i hi
  · exact hM.cycle_mem hS Subtype.val_injective (Subtype.val_injective.comp φ.injective)
      (fun i => (mem_sdiff.mp (φ i).2).2) h2 h3 h4 h5

/-- If the cycle is everything: `p ≤ k`, the common arc `c`, and the exchanges along a path. -/
theorem whole_cycle_path (hS : S ∈ D.rootedFamily k r)
    (hne : (S \ T).Nonempty)
    (hex : ∀ a ∈ S \ T, ∀ f ∈ T \ S, insert f (S.erase a) ∉ D.rootedFamily k r)
    (φ : {a // a ∈ S \ T} ≃ {a // a ∈ T \ S}) (hφ : ∀ a, D.head (φ a).1 = D.head a.1)
    {X : {a // a ∈ S \ T} → Finset V}
    (hM : MinTightK D k r S (fun i => i.1) (fun i => (φ i).1) X)
    {σ : {a // a ∈ S \ T} → {a // a ∈ S \ T}} (hσ : Function.Injective σ)
    (hiff : ∀ i j : {a // a ∈ S \ T}, D.Inside j.1 (X i) ↔ j = σ i)
    (hmin : ∀ K : Finset {a // a ∈ S \ T}, K.Nonempty → (∀ x ∈ K, σ x ∈ K) → K = univ) :
    (S \ T).card ≤ k ∧
    (∀ i, ∃ c ∈ S, D.head c = D.head i.1 ∧ D.Inside c (X i) ∧ ∃ l ≠ i, D.Inside c (X l)) ∧
    ∀ i, ∀ c ∈ S, D.head c = D.head i.1 → D.Inside c (X i) → ∀ l ≠ i, D.Inside c (X l) →
      c ∈ T ∧ insert (φ i).1 (S.erase c) ∈ D.rootedFamily k r ∧
      ∃ K : Finset {a // a ∈ S \ T}, i ∉ K ∧ l ∈ K ∧ σ i ∈ K ∧ (∀ x ∈ K, x ≠ l → σ x ∈ K) ∧
        σ l ∉ K ∧
        (S \ insert c (K.image fun i => i.1)) ∪ (insert i K).image (fun i => (φ i).1) ∈
          D.rootedFamily k r := by
  have hcut := cutCond_of_mem hS
  have : Nonempty {a // a ∈ S \ T} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hin : ∀ x, D.Inside (σ x).1 (X x) := fun x => (hiff x _).mpr rfl
  have huniq : ∀ x j : {a // a ∈ S \ T}, D.Inside j.1 (X x) → j = σ x := fun x j => (hiff x j).mp
  refine ⟨?_, fun i => ?_, fun i c hcS hch hci l hli hcl => ?_⟩
  · rw [← Fintype.card_coe (S \ T)]
    exact hM.card_le hcut hσ hin huniq hmin
  · refine hM.exists_common hS hσ hin huniq hmin i fun heq => ?_
    exact hex _ (σ i).2 _ (φ i).2 (swap_mem_k hS (mem_sdiff.mp (σ i).2).1
      (mem_sdiff.mp (φ i).2).2 ((hφ i).trans heq.symm)
      fun Z hZ hZi => hM.min i Z hZ hZi (hin i).1)
  · have hswap := swap_mem_k hS hcS (mem_sdiff.mp (φ i).2).2 ((hφ i).trans hch.symm)
      fun Z hZ hZi => hM.min i Z hZ hZi hci.1
    have hcT : c ∈ T := by
      by_contra hcT
      exact hex c (mem_sdiff.mpr ⟨hcS, hcT⟩) _ (φ i).2 hswap
    obtain ⟨K, hiK, hlK, hiσ, hK, hlσ⟩ := exists_path hσ hmin hli
    refine ⟨hcT, hswap, K, hiK, hlK, hiσ, hK, hlσ, ?_⟩
    exact hM.path_mem hS Subtype.val_injective (Subtype.val_injective.comp φ.injective)
      (fun i => (mem_sdiff.mp (φ i).2).2) hiK hiσ hK hlσ hσ hin huniq hcS
      (fun x hx => (mem_sdiff.mp x.2).2 (hx ▸ hcT)) hch hcl

end Cycle

end ArborescencePacking

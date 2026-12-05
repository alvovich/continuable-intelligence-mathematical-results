import SSMComposition.Diagonal

set_option autoImplicit false

/-!
# The composition task with a Boolean last table

Every layer holds the indicators of the two digits `(u, v)` of its pointer in base `ρ`. In the last
block the last layer adds `g(u ρ + v) X_v` to a third group of registers `Y_u`.
-/

namespace SSMComposition

open Pipeline

namespace Square

/-- Three groups of `ρ` registers: the indicator `U` of the high digit, the indicator `X` of the low
digit, and the accumulators `Y`. -/
abbrev Reg (ρ : ℕ) : Type := Fin ρ ⊕ Fin ρ ⊕ Fin ρ

/-- Addition of `c X_v` to `Y_u`, where `(u, v)` are the digits of `j`. -/
noncomputable def add (ρ j : ℕ) (hρ : 0 < ρ) (c : ℝ) : (Reg ρ → ℝ) →ₗ[ℝ] (Reg ρ → ℝ) where
  toFun h r := h r + Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun u : Fin ρ =>
    if (u : ℕ) = j / ρ then c * h (Sum.inr (Sum.inl ⟨j % ρ, Nat.mod_lt _ hρ⟩)) else 0) r
  map_add' h h' := by
    funext r
    rcases r with r | r | r
    · simp
    · simp
    · simp only [Pi.add_apply, Sum.elim_inr]
      split_ifs <;> ring
  map_smul' a h := by
    funext r
    rcases r with r | r | r
    · simp
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inr, RingHom.id_apply]
      split_ifs <;> ring

/-- The transitions: layer `k` adds in block `k`. -/
noncomputable def transition (N ρ k : ℕ) (hρ : 0 < ρ) (q t a : ℕ) :
    (Reg ρ → ℝ) →ₗ[ℝ] (Reg ρ → ℝ) :=
  if q = k ∧ 2 ≤ t ∧ (t - 2) / N = k then add ρ ((t - 2) % N) hρ a else LinearMap.id

/-- The indicators of the digits of the pointer. -/
def enc (ρ x : ℕ) : Reg ρ → ℝ :=
  Sum.elim (fun u => if (u : ℕ) = x / ρ then 1 else 0)
    (Sum.elim (fun v => if (v : ℕ) = x % ρ then 1 else 0) fun _ => 0)

/-- The readouts: the pointer, and in the last layer the accumulator of its high digit. -/
noncomputable def readout (ρ k q : ℕ) (h : Reg ρ → ℝ) : ℕ :=
  if q = k then ⌊∑ u, h (Sum.inl u) * h (Sum.inr (Sum.inr u))⌋₊
  else ⌊∑ u : Fin ρ, (u : ℝ) * h (Sum.inl u)⌋₊ * ρ +
    ⌊∑ v : Fin ρ, (v : ℝ) * h (Sum.inr (Sum.inl v))⌋₊

theorem sum_indicator {ρ x : ℕ} (hx : x < ρ) (F : Fin ρ → ℝ) :
    ∑ u : Fin ρ, F u * (if (u : ℕ) = x then 1 else 0) = F ⟨x, hx⟩ := by
  rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin ρ)]
  · simp
  · intro r _ hr
    have : (r : ℕ) ≠ x := fun h => hr (Fin.ext h)
    simp [this]
  · simp

theorem readout_enc {ρ k q x : ℕ} (hq : q ≠ k) (hx : x < ρ ^ 2) :
    readout ρ k q (enc ρ x) = x := by
  have hρ : 0 < ρ := by
    by_contra h
    have : ρ = 0 := by omega
    subst this
    simp at hx
  have h1 : x / ρ < ρ := by
    rw [Nat.div_lt_iff_lt_mul hρ, ← sq]
    exact hx
  simp only [readout, if_neg hq, enc, Sum.elim_inl, Sum.elim_inr]
  rw [sum_indicator h1, sum_indicator (Nat.mod_lt x hρ), Nat.floor_natCast, Nat.floor_natCast]
  exact Nat.div_add_mod' x ρ

theorem transition_apply {N ρ k : ℕ} (hN : 0 < N) (hρ : 0 < ρ) (a : ℕ) (tab : ℕ → ℕ → ℕ) (q t : ℕ)
    (h : Reg ρ → ℝ) (r : Reg ρ) (v : Fin ρ) (c : ℝ)
    (hX : ∀ v' : Fin ρ, h (Sum.inr (Sum.inl v')) = if v' = v then c else 0) :
    transition N ρ k hρ q t (tableStream N a tab t) h r = h r +
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun u : Fin ρ =>
        if q = k ∧ u * ρ + v < N ∧ t = 2 + k * N + (u * ρ + v) then
          (tab k (u * ρ + v) : ℝ) * c else 0) r := by
  unfold transition
  by_cases hc : q = k ∧ 2 ≤ t ∧ (t - 2) / N = k
  · rw [if_pos hc]
    have h4 := Nat.div_add_mod (t - 2) N
    have h5 := Nat.mod_lt (t - 2) hN
    rw [hc.2.2, mul_comm] at h4
    have ht : t = 2 + k * N + (t - 2) % N := by omega
    generalize (t - 2) % N = j at *
    subst ht
    rcases r with r | r | r
    · simp [add]
    · simp [add]
    · simp only [add, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, hX,
        tableStream_entry _ _ _ _ _ h5]
      congr 1
      have h6 := Nat.div_add_mod' j ρ
      have h7 := Nat.mod_lt j hρ
      by_cases hj : j = r * ρ + v
      · have h8 : j / ρ = r := by
          rw [hj, mul_comm, Nat.mul_add_div hρ, Nat.div_eq_of_lt v.2, Nat.add_zero]
        have h9 : j % ρ = v := by
          rw [hj, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
        rw [if_pos h8.symm, if_pos (Fin.ext h9), if_pos ⟨hc.1, by omega, by omega⟩, hj]
      · rw [if_neg (show ¬(q = k ∧ r * ρ + v < N ∧ 2 + k * N + j = 2 + k * N + (r * ρ + v)) from
          fun h => hj (by omega))]
        split_ifs with h8 h9
        · exfalso
          apply hj
          rw [h8, ← congrArg Fin.val h9]
          exact h6.symm
        · simp
        · rfl
  · rw [if_neg hc, LinearMap.id_apply]
    rcases r with r | r | r
    · simp
    · simp
    · simp only [Sum.elim_inr]
      rw [if_neg, add_zero]
      rintro ⟨h1, h2, h3⟩
      refine hc ⟨h1, by omega, ?_⟩
      have h4 : t - 2 = r * ρ + v + k * N := by omega
      rw [h4, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt h2, Nat.zero_add]

theorem orbit_apply {N ρ k : ℕ} (hN : 0 < N) (hρ : 0 < ρ) (a : ℕ) (tab : ℕ → ℕ → ℕ) (q s : ℕ)
    (h : Reg ρ → ℝ) (r : Reg ρ) (v : Fin ρ) (c : ℝ)
    (hX : ∀ v' : Fin ρ, h (Sum.inr (Sum.inl v')) = if v' = v then c else 0) (n : ℕ) :
    orbit (fun t => transition N ρ k hρ q t (tableStream N a tab t)) s h n r = h r +
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun u : Fin ρ =>
        if q = k ∧ u * ρ + v < N ∧ s < 2 + k * N + (u * ρ + v) ∧
          2 + k * N + (u * ρ + v) ≤ s + n then (tab k (u * ρ + v) : ℝ) * c else 0) r := by
  induction n generalizing r with
  | zero =>
    rcases r with r | r | r
    · simp [orbit]
    · simp [orbit]
    · simp only [Sum.elim_inr]
      rw [if_neg (by omega), add_zero]
      rfl
  | succ n ih =>
    rw [orbit, transition_apply hN hρ a tab q (s + n + 1) _ r v c, ih, add_assoc]
    · congr 1
      rcases r with r | r | r
      · simp
      · simp
      · simp only [Sum.elim_inr]
        by_cases h1 : q = k ∧ r * ρ + v < N ∧ s + n + 1 = 2 + k * N + (r * ρ + v)
        · rw [if_pos h1, if_neg (by omega), if_pos (by omega), zero_add]
        · rw [if_neg h1, add_zero]
          by_cases h2 : q = k ∧ r * ρ + v < N ∧ s < 2 + k * N + (r * ρ + v) ∧
            2 + k * N + (r * ρ + v) ≤ s + n
          · rw [if_pos h2, if_pos (by omega)]
          · rw [if_neg h2, if_neg (by omega)]
    · intro v'
      rw [ih]
      simp [hX]

end Square

/-- The tables of an instance of the Boolean task. -/
def booleanTable {N k : ℕ} (I : Fin N × (Fin k → Fin N → Fin N) × (Fin N → Bool)) (i j : ℕ) : ℕ :=
  if hij : i < k ∧ j < N then I.2.1 ⟨i, hij.1⟩ ⟨j, hij.2⟩
  else if hj : j < N then (I.2.2 ⟨j, hj⟩).toNat else 0

/-- The pointers of an instance of the Boolean task. -/
def booleanPointer {N k : ℕ} (I : Fin N × (Fin k → Fin N → Fin N) × (Fin N → Bool)) (i : ℕ) : ℕ :=
  pointer I.1 I.2.1 i

theorem booleanPointer_lt {N k : ℕ} (I : Fin N × (Fin k → Fin N → Fin N) × (Fin N → Bool))
    (i : ℕ) : booleanPointer I i < N := Fin.is_lt _

theorem booleanTable_pointer {N k : ℕ} (I : Fin N × (Fin k → Fin N → Fin N) × (Fin N → Bool))
    {i : ℕ} (hi : i < k) : booleanTable I i (booleanPointer I i) = booleanPointer I (i + 1) := by
  have h : booleanPointer I (i + 1) = I.2.1 ⟨i, hi⟩ (pointer I.1 I.2.1 i) := by
    rw [booleanPointer, pointer, dif_pos hi]
  rw [h, booleanTable, dif_pos ⟨hi, Fin.is_lt _⟩]
  rfl

theorem booleanTable_last {N k : ℕ} (I : Fin N × (Fin k → Fin N → Fin N) × (Fin N → Bool)) :
    booleanTable I k (booleanPointer I k) = (I.2.2 (pointer I.1 I.2.1 k)).toNat := by
  rw [booleanTable, dif_neg (by omega), dif_pos (booleanPointer_lt I k)]
  rfl

theorem booleanTable_last_lt {N k : ℕ} (I : Fin N × (Fin k → Fin N → Fin N) × (Fin N → Bool))
    (j : ℕ) : booleanTable I k j < 2 := by
  rw [booleanTable, dif_neg (by omega)]
  split_ifs
  · exact Bool.toNat_lt _
  · omega

theorem booleanData {N k : ℕ} (hN : 1 ≤ N)
    (I : Fin N × (Fin k → Fin N → Fin N) × (Fin N → Bool)) :
    Data N 0 (k + 1) (k + 1) (booleanTable I) (booleanPointer I) where
  pos := hN
  depth := by omega
  lt _ _ := Fin.is_lt _
  next i hi := booleanTable_pointer I (by omega)
  tok i j _ _ := by
    by_cases h : i < k ∧ j < N
    · rw [booleanTable, dif_pos h]
      have := (I.2.1 ⟨i, h.1⟩ ⟨j, h.2⟩).2
      omega
    · rw [booleanTable, dif_neg h]
      split_ifs
      · have := Bool.toNat_lt (I.2.2 ⟨j, by assumption⟩)
        omega

open Square in
theorem square_upper (k N ρ : ℕ) (hN : 1 ≤ N) (hNρ : N ≤ ρ ^ 2) :
    ∃ (m : ℕ) (S : SSM (k + 1) (3 * ρ) m), Solves S (booleanComposition N k) ∧
      HasFullPrecision S (booleanComposition N k) 1 := by
  classical
  have hρ : 0 < ρ := by
    by_contra h
    have : ρ = 0 := by omega
    subst this
    omega
  have h0 : (0 : ℝ) ∈ natSet 2 := zero_mem_natSet (by omega)
  have h1 : (1 : ℝ) ∈ natSet 2 := one_mem_natSet (by omega)
  have hbit : ∀ (P : Prop) [Decidable P], (if P then (1 : ℝ) else 0) ∈ natSet 2 := by
    intro P _
    split_ifs <;> assumption
  have hmem : ∀ (I : (booleanComposition N k).Instance) (P : Prop) [Decidable P] (j : ℕ) (c : ℝ),
      c = 0 ∨ c = 1 → (if P then (booleanTable I k j : ℝ) * c else 0) ∈ natSet 2 := by
    intro I P _ j c hc
    have h2 : (booleanTable I k j : ℝ) ∈ natSet 2 := natCast_mem_natSet (booleanTable_last_lt I j)
    rcases hc with rfl | rfl <;> split_ifs <;> simpa
  have e : Reg ρ ≃ Fin (3 * ρ) := Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin]
    ring)
  have key := Pipeline.exists_ssm (g := 0) (K := k + 1) (p := 1) (booleanComposition N k) rfl
    (by omega) e (natSet 2) (Finset.card_image_le.trans (by simp)) h0 h1 (fun _ => enc ρ)
    (transition N ρ k hρ) (readout ρ k) booleanTable booleanPointer (fun _ => rfl)
    (fun I => booleanData hN I) (fun I q hq t _ _ => ?_) (fun I => ?_) (fun I => ?_)
    (fun I q s n r r' _ _ => ?_) (fun I q n r _ _ => ?_)
  · obtain ⟨m, S, hS, hp, -⟩ := key
    exact ⟨m, S, hS, hp⟩
  · have hx := booleanPointer_lt I q
    have : final N 0 (fun _ => enc ρ) (transition N ρ k hρ) (booleanTable I) (booleanPointer I)
        q t =
        enc ρ (booleanPointer I q) := by
      funext r
      rw [final, value_zero, orbit_apply hN hρ _ _ _ _ _ _
        ⟨booleanPointer I q % ρ, Nat.mod_lt _ hρ⟩ 1 (by simp [enc, Fin.ext_iff])]
      rcases r with r | r | r
      · simp
      · simp
      · simp only [Sum.elim_inr]
        rw [if_neg (fun h => absurd h.1 (by omega)), add_zero]
    rw [this, readout_enc (by omega : q ≠ k) (by omega), Nat.zero_add]
  · have hx := booleanPointer_lt I k
    have hm := (booleanData hN I).moment_le k (by omega)
    have hdiv : booleanPointer I k / ρ < ρ := by
      rw [Nat.div_lt_iff_lt_mul hρ, ← sq]
      omega
    have hkN : 1 + (k + 1) * N = 1 + k * N + N := by ring
    have hdm := Nat.div_add_mod' (booleanPointer I k) ρ
    simp only [Nat.zero_add] at hm
    have hfin := fun r => orbit_apply (k := k) hN hρ (booleanPointer I 0) (booleanTable I) k
      (moment N 0 (booleanPointer I) k) (enc ρ (booleanPointer I k)) r
      ⟨booleanPointer I k % ρ, Nat.mod_lt _ hρ⟩ 1 (by simp [enc, Fin.ext_iff])
      (1 + (k + 1) * N - moment N 0 (booleanPointer I) k)
    rw [Nat.add_sub_cancel, readout, if_pos rfl]
    simp only [final, value_zero, hfin, Sum.elim_inl, Sum.elim_inr, add_zero]
    simp only [enc, Sum.elim_inl, Sum.elim_inr, zero_add]
    rw [Finset.sum_congr rfl fun u _ => mul_comm _ _, sum_indicator hdiv]
    simp only [hdm]
    rw [if_pos ⟨trivial, by omega, by omega, by omega⟩, mul_one, Nat.floor_natCast]
    exact booleanTable_last (N := N) (k := k) I
  · have : (booleanComposition N k).answer I < 2 := Bool.toNat_lt _
    omega
  · have hz : ∀ r : Reg ρ, (Pi.single r (1 : ℝ) : Reg ρ → ℝ) =
        fun r' => if r' = r then 1 else 0 := by
      intro r
      funext r'
      simp [Pi.single_apply]
    rw [hz]
    have hc : ∃ (v : Fin ρ) (c : ℝ), (c = 0 ∨ c = 1 ∧ r = Sum.inr (Sum.inl v)) ∧
        ∀ v' : Fin ρ, (if (Sum.inr (Sum.inl v') : Reg ρ) = r then (1 : ℝ) else 0) =
          if v' = v then c else 0 := by
      rcases r with r | r | r
      · exact ⟨⟨0, hρ⟩, 0, Or.inl rfl, by simp⟩
      · exact ⟨r, 1, Or.inr ⟨rfl, rfl⟩, by simp⟩
      · exact ⟨⟨0, hρ⟩, 0, Or.inl rfl, by simp⟩
    obtain ⟨v, c, hc, hX⟩ := hc
    refine Set.mem_of_eq_of_mem (s := (natSet 2 : Set ℝ)) (orbit_apply (k := k) hN hρ
      (booleanPointer I 0) (booleanTable I) q s _ r' v c hX n) ?_
    rcases r' with r' | r' | r'
    · simpa using hbit _
    · simpa using hbit _
    · simp only [Sum.elim_inr]
      rcases hc with rfl | ⟨rfl, rfl⟩
      · simpa using hbit _
      · simpa using hmem I _ (r' * ρ + v) 1 (Or.inr rfl)
  · refine Set.mem_of_eq_of_mem (s := (natSet 2 : Set ℝ)) (orbit_apply (k := k) hN hρ
      (booleanPointer I 0) (booleanTable I) q _ _ r
      ⟨value 0 (booleanPointer I) q % ρ, Nat.mod_lt _ hρ⟩ 1 (by simp [enc, Fin.ext_iff]) n) ?_
    rcases r with r | r | r
    · simpa [enc] using hbit _
    · simpa [enc] using hbit _
    · simpa [enc] using hmem I _ (r * ρ + value 0 (booleanPointer I) q % ρ) 1 (Or.inr rfl)

theorem main_square : SquareStatement := by
  refine fun k => ⟨fun N d m p S hS hp => square_lower S hS hp, fun N hN => ?_⟩
  have h1 := Nat.sqrt_le' N
  have h2 := Nat.lt_succ_sqrt' N
  have h3 : 1 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by omega)
  obtain ⟨m, S, hS, hp⟩ := square_upper k N (Nat.sqrt N + 1) hN h2.le
  refine ⟨_, m, S, ?_, hS, hp⟩
  nlinarith

end SSMComposition

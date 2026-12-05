import SSMComposition.Trace

set_option autoImplicit false

/-!
# Width below linear

The first layer composes `κ` functions; every further layer loads one more pointer. With `κ = 4`
this solves the composition of `L + 3` functions with state dimension `9 ρ ^ 15`, `N ≤ ρ ^ 16`.
-/

namespace SSMComposition

open Pipeline

namespace Registers

/-- The sizes for `N ≤ ρ ^ (2 ^ κ)`. -/
theorem sizes {N κ ρ : ℕ} (hρ : 0 < ρ) (hN : N ≤ ρ ^ 2 ^ κ) :
    Sizes N κ (ρ ^ (2 ^ κ - 1)) (fun i => ρ ^ (2 ^ i - 1)) (fun i => ρ ^ 2 ^ i)
      fun i => ρ ^ (2 ^ κ - 2 ^ i) where
  pos := pow_pos hρ _
  zero := by simp
  succ i := by
    have := Nat.one_le_pow i 2 (by omega)
    rw [← pow_add, pow_succ]
    congr 1
    omega
  total i hi := by
    have h1 := Nat.one_le_pow i 2 (by omega)
    have h2 := Nat.pow_le_pow_right (show 0 < 2 by omega) hi.le
    rw [← pow_add]
    congr 1
    omega
  last := rfl
  le i hi := by
    have h2 := Nat.pow_le_pow_right (show 0 < 2 by omega) hi.le
    rw [← pow_add, Nat.add_sub_cancel' h2]
    exact hN
  posW _ := pow_pos hρ _
  posβ _ := pow_pos hρ _

variable {N κ Q : ℕ} {c β W : ℕ → ℕ}

/-- The transitions of the pipeline: layer `0` composes, the others keep their registers. -/
noncomputable def layer (N κ Q : ℕ) (c β W : ℕ → ℕ) (q t a : ℕ) :
    (Reg κ Q → ℝ) →ₗ[ℝ] (Reg κ Q → ℝ) :=
  if q = 0 then transition N κ Q c β W t a else LinearMap.id

/-- The encodings: layer `0` starts a prefix, the others store a number in `Y 0`. -/
noncomputable def encode (κ Q : ℕ) (c W : ℕ → ℕ) (q x : ℕ) : Reg κ Q → ℝ :=
  if q = 0 then enc κ Q c W (single 0 0 x)
  else Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun w => if (w : ℕ) = 0 then x else 0)

/-- The readouts. -/
noncomputable def readout (β : ℕ → ℕ) (q : ℕ) (h : Reg κ Q → ℝ) : ℕ :=
  if q = 0 then ⌊getY h (readPrefix β h κ)⌋₊ else ⌊getY h 0⌋₊

theorem orbit_layer {q : ℕ} (hq : q ≠ 0) (a : ℕ) (tab : ℕ → ℕ → ℕ) (s n : ℕ) (h : Reg κ Q → ℝ) :
    orbit (fun t => layer N κ Q c β W q t (tableStream N a tab t)) s h n = h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit, ih, layer, if_neg hq]
    rfl

theorem orbit_layer_zero (a : ℕ) (tab : ℕ → ℕ → ℕ) (s n : ℕ) (h : Reg κ Q → ℝ) :
    orbit (fun t => layer N κ Q c β W 0 t (tableStream N a tab t)) s h n =
      orbit (fun t => transition N κ Q c β W t (tableStream N a tab t)) s h n := rfl

/-- `L` layers compose `κ + L - 1` functions. -/
theorem upper (H : Sizes N κ Q c β W) (L : ℕ) (hL : 1 ≤ L) (hN : 1 ≤ N) {d : ℕ}
    (hd : d = (2 * κ + 1) * Q) (K : ℕ) (hK : K + 1 = κ + L) :
    ∃ (m : ℕ) (S : SSM L d m), Solves S (composition N K) ∧
      HasFullPrecision S (composition N K) (Nat.log 2 N + 1) := by
  classical
  have h0 : (0 : ℝ) ∈ natSet (max N 2) := zero_mem_natSet (by omega)
  have h1 : (1 : ℝ) ∈ natSet (max N 2) := one_mem_natSet (by omega)
  have e : Reg κ Q ≃ Fin d := Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hd]
    ring)
  have hpt : ∀ I : (composition N K).Instance, ∀ i, compositionPointer I i < N :=
    fun I i => compositionPointer_lt I i
  have horb := fun (I : (composition N K).Instance) => orbit_enc H hN (compositionPointer I 0)
    (compositionTable I) (compositionPointer I) (fun i j _ _ => compositionTable_lt hN I i j)
    (fun i _ => hpt I i) (fun i hi => compositionTable_pointer I (by omega))
  have hgood : ∀ (x : ℕ), x < N → Good N κ β W 0 1 (single 0 0 x) := fun x hx =>
    good_single (Or.inl hx) 1
  have hfinal : ∀ (I : (composition N K).Instance) (q t : ℕ), 1 + (κ + q) * N ≤ t →
      readout β q (final N κ (encode κ Q c W) (layer N κ Q c β W) (compositionTable I)
        (compositionPointer I) q t) = compositionPointer I (κ + q) := by
    intro I q t ht
    cases q with
    | zero =>
      rw [final, orbit_layer_zero, readout, if_pos rfl, encode, if_pos rfl]
      simp only [moment, value]
      obtain ⟨g, h2, -, h4⟩ := horb I 0 1 _ (hgood _ (hpt I 0)) (t - 1)
      rw [h2, read_enc H (fun i _ => hpt I i) (h4 ?_) (by rw [Nat.add_zero] at ht; omega)]
      · rfl
      · refine ⟨by simp [single], fun i _ hi => ?_⟩
        omega
    | succ q =>
      rw [final, orbit_layer (by omega), readout, if_neg (by omega), encode, if_neg (by omega),
        getY, dif_pos H.pos]
      simp only [Sum.elim_inr, if_true, value, Nat.floor_natCast]
      rw [add_assoc]
  have key := Pipeline.exists_ssm (g := κ) (K := K) (composition N K) rfl hL e
    (natSet (max N 2)) (card_natSet_le N) h0 h1 (encode κ Q c W) (layer N κ Q c β W)
    (readout β) compositionTable compositionPointer (fun _ => rfl)
    (fun I => compositionData hN (by omega) I) (fun I q _ t h2 _ => hfinal I q t h2)
    (fun I => ?_) (fun I => ?_) (fun I q s n r r' _ _ => ?_) (fun I q n r _ _ => ?_)
  · obtain ⟨m, S, hS, hp, -⟩ := key
    exact ⟨m, S, hS, hp⟩
  · rw [hfinal I (L - 1) _ (by rw [show κ + (L - 1) = K by omega]),
      show κ + (L - 1) = K by omega]
    rfl
  · have : (composition N K).answer I < N := Fin.is_lt _
    omega
  · change orbit (fun t => layer N κ Q c β W q t
      (tableStream N (compositionPointer I 0) (compositionTable I) t)) s _ n r' ∈ _
    have hsingle : ∀ r'', (Pi.single r (1 : ℝ) : Reg κ Q → ℝ) r'' ∈ natSet (max N 2) := by
      intro r''
      rw [Pi.single_apply]
      split_ifs <;> assumption
    by_cases hq : q = 0
    swap
    · rw [orbit_layer hq]
      exact hsingle r'
    subst hq
    rw [orbit_layer_zero]
    rcases r with ⟨i, x⟩ | r
    · have he : (Pi.single (Sum.inl (i, x)) (1 : ℝ) : Reg κ Q → ℝ) =
          enc κ Q c W (single i (x / W i) (x % W i)) := by
        funext r''
        rw [enc_single H, Pi.single_apply]
      rw [he]
      obtain ⟨g, h2, h3, -⟩ := horb I i s _
        (good_single (Or.inr ⟨i.2, Nat.mod_lt _ (H.posW _)⟩) s) n
      rw [h2]
      exact enc_mem hN h3 r'
    · rw [orbit_of_getX]
      · exact hsingle r'
      · intro i x
        unfold getX
        split_ifs
        · simp
        · rfl
  · change orbit (fun t => layer N κ Q c β W q t
      (tableStream N (compositionPointer I 0) (compositionTable I) t)) _ _ n r ∈ _
    cases q with
    | zero =>
      rw [orbit_layer_zero, encode, if_pos rfl]
      obtain ⟨g, h2, h3, -⟩ := horb I 0 1 _ (hgood _ (hpt I 0)) n
      simp only [moment, value]
      rw [h2]
      exact enc_mem hN h3 r
    | succ q =>
      rw [orbit_layer (by omega), encode, if_neg (by omega)]
      rcases r with r | r | r
      · exact h0
      · exact h0
      · simp only [Sum.elim_inr, value]
        split_ifs
        · exact natCast_mem_natSet (lt_max_of_lt_left (hpt I _))
        · exact h0

end Registers

/-- The general gap: `L` layers compose `κ + L - 1` functions on `[N]` with state dimension
`(2 κ + 1) ρ ^ (2 ^ κ - 1)` when `N ≤ ρ ^ (2 ^ κ)`. -/
theorem gap_upper (κ L K N ρ : ℕ) (hL : 1 ≤ L) (hK : K + 1 = κ + L) (hN : 1 ≤ N)
    (hNρ : N ≤ ρ ^ 2 ^ κ) :
    ∃ (m : ℕ) (S : SSM L ((2 * κ + 1) * ρ ^ (2 ^ κ - 1)) m), Solves S (composition N K) ∧
      HasFullPrecision S (composition N K) (Nat.log 2 N + 1) := by
  have hρ : 0 < ρ := by
    by_contra h
    have : ρ = 0 := by omega
    subst this
    rw [zero_pow (by positivity)] at hNρ
    omega
  exact Registers.upper (Registers.sizes hρ hNρ) L hL hN rfl K hK

/-- Without a composing layer: `L = K + 1` layers compose `K` functions with state dimension one. -/
theorem pipeline_upper (K N : ℕ) (hN : 1 ≤ N) :
    ∃ (m : ℕ) (S : SSM (K + 1) 1 m), Solves S (composition N K) ∧
      HasFullPrecision S (composition N K) (Nat.log 2 N + 1) := by
  simpa using gap_upper 0 (K + 1) K N N (by omega) (by omega) hN (by simp)

theorem width_upper (L N ρ : ℕ) (hL : 1 ≤ L) (hN : 1 ≤ N) (hNρ : N ≤ ρ ^ 16) :
    ∃ (m : ℕ) (S : SSM L (9 * ρ ^ 15) m), Solves S (composition N (L + 3)) ∧
      HasFullPrecision S (composition N (L + 3)) (Nat.log 2 N + 1) := by
  have hρ : 0 < ρ := by
    by_contra h
    have : ρ = 0 := by omega
    subst this
    simp at hNρ
    omega
  exact Registers.upper (Registers.sizes (κ := 4) hρ hNρ) L hL hN rfl (L + 3) (by omega)

theorem main_width : WidthStatement := by
  refine ⟨width_upper, fun L hL => ?_⟩
  rintro ⟨P, hP⟩
  -- `N = 2 ^ (16 r)`, `ρ = 2 ^ r`, `r ≥ 1`
  have hbound : ∀ r : ℕ, 1 ≤ r → (2 : ℝ) ^ r ≤ P * (9 * (16 * r + 1)) := by
    intro r hr
    have hN : 2 ≤ (2 ^ r) ^ 16 := by
      rw [← pow_mul]
      exact Nat.le_self_pow (by omega) 2
    obtain ⟨m, S, hS, hp⟩ := width_upper L ((2 ^ r) ^ 16) (2 ^ r) hL (by omega) le_rfl
    have h := hP _ _ _ _ S hN hS hp
    rw [← pow_mul, Nat.log_pow (by omega)] at h
    push_cast at h
    have h2 : (0 : ℝ) < ((2 : ℝ) ^ r) ^ 15 := by positivity
    have h3 : (2 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ 15 ≤ P * (9 * (16 * r + 1)) * ((2 : ℝ) ^ r) ^ 15 := by
      calc (2 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ 15 = (2 : ℝ) ^ (r * 16) := by rw [pow_mul]; ring
        _ ≤ _ := h
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 h2
  have hlim : Filter.Tendsto (fun r : ℕ => P * (9 * (16 * (r : ℝ) + 1)) / (2 : ℝ) ^ r)
      Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num)
    have h2 := tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1 : ℝ) < 2 by norm_num)
    have h3 := (h1.const_mul (P * 144)).add (h2.const_mul (P * 9))
    simp only [mul_zero, add_zero] at h3
    refine h3.congr fun r => ?_
    simp only [pow_one, pow_zero]
    ring
  obtain ⟨r, hr, hr1⟩ := ((hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [div_lt_one (by positivity)] at hr
  exact absurd (hbound r hr1) (not_le.mpr hr)

end SSMComposition

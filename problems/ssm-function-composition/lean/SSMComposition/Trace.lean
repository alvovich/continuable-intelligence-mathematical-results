import SSMComposition.Registers

set_option autoImplicit false

/-!
# The partial map of a state through time

Two invariants of the partial map: no prefix is continued twice, and the prefix of the true high
digits carries the true pointers.
-/

namespace SSMComposition

open Pipeline

namespace Registers

variable {N κ Q : ℕ} {c β W : ℕ → ℕ}

/-- The partial map at time `t`, started at level `i₀`. -/
structure Good (N κ : ℕ) (β W : ℕ → ℕ) (i₀ t : ℕ) (g : ℕ → ℕ → Option ℕ) : Prop where
  start : ∀ i w y, g i w = some y → i₀ ≤ i
  parent : ∀ i w' y, i₀ ≤ i → g (i + 1) w' = some y → ∃ y₀, g i (w' / β i) = some y₀
  past : ∀ i w' y y₀, g (i + 1) w' = some y → g i (w' / β i) = some y₀ →
    2 + i * N + (w' % β i * W i + y₀ % W i) ≤ t
  val : ∀ i w y, g i w = some y → y < N ∨ i < κ ∧ y < W i

theorem Good.mono {i₀ t t' : ℕ} {g : ℕ → ℕ → Option ℕ} (hg : Good N κ β W i₀ t g) (h : t ≤ t') :
    Good N κ β W i₀ t' g :=
  ⟨hg.start, hg.parent, fun i w' y y₀ h1 h2 => (hg.past i w' y y₀ h1 h2).trans h, hg.val⟩

theorem next_of_ne {g : ℕ → ℕ → Option ℕ} {i j y i' w' : ℕ} (h : i' ≠ i + 1) :
    next β W g i j y i' w' = g i' w' := by
  rw [next, if_neg fun h' => h h'.1]

theorem next_of_fires {g : ℕ → ℕ → Option ℕ} {i j y w' : ℕ} (h : Fires β W g i j w') :
    next β W g i j y (i + 1) w' = some y := by
  rw [next, if_pos ⟨rfl, h⟩]

theorem next_of_not {g : ℕ → ℕ → Option ℕ} {i j y i' w' : ℕ}
    (h : ¬(i' = i + 1 ∧ Fires β W g i j w')) : next β W g i j y i' w' = g i' w' := by
  rw [next, if_neg h]

theorem Good.none {i₀ t : ℕ} {g : ℕ → ℕ → Option ℕ} (hg : Good N κ β W i₀ t g) {i j w' : ℕ}
    (ht : t + 1 = 2 + i * N + j) (hF : Fires β W g i j w') : g (i + 1) w' = none := by
  obtain ⟨hu, y₀, hy, hv⟩ := hF
  cases hgw : g (i + 1) w' with
  | none => rfl
  | some y =>
    exfalso
    have h := hg.past i w' y y₀ hgw hy
    rw [hu, hv, Nat.div_add_mod'] at h
    omega

theorem Good.next {i₀ t : ℕ} {g : ℕ → ℕ → Option ℕ} (hg : Good N κ β W i₀ t g) {i j y : ℕ}
    (ht : t + 1 = 2 + i * N + j) (hy : y < N) :
    Good N κ β W i₀ (t + 1) (next β W g i j y) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i' w z hz
    by_cases hc : i' = i + 1 ∧ Fires β W g i j w
    · obtain ⟨-, y₀, hy₀, -⟩ := hc.2
      have := hg.start _ _ _ hy₀
      omega
    · rw [next_of_not hc] at hz
      exact hg.start _ _ _ hz
  · intro i' w' z hi₀ hz
    have hold : ∃ y₀, g i' (w' / β i') = some y₀ := by
      by_cases hc : i' + 1 = i + 1 ∧ Fires β W g i j w'
      · obtain ⟨-, y₀, hy₀, -⟩ := hc.2
        obtain rfl : i' = i := by omega
        exact ⟨y₀, hy₀⟩
      · rw [next_of_not hc] at hz
        exact hg.parent _ _ _ hi₀ hz
    by_cases hc : i' = i + 1 ∧ Fires β W g i j (w' / β i')
    · obtain ⟨rfl, hF⟩ := hc
      exact ⟨y, next_of_fires hF⟩
    · rw [next_of_not hc]
      exact hold
  · intro i' w' z z₀ hz hz₀
    by_cases hc : i' + 1 = i + 1 ∧ Fires β W g i j w'
    · obtain ⟨h1, hF⟩ := hc
      obtain rfl : i' = i := by omega
      obtain ⟨hu, y₀, hy₀, hv⟩ := hF
      rw [next_of_ne (by omega), hy₀] at hz₀
      obtain rfl := Option.some.inj hz₀
      rw [hu, hv, Nat.div_add_mod']
      omega
    · rw [next_of_not hc] at hz
      by_cases hc' : i' = i + 1 ∧ Fires β W g i j (w' / β i')
      · exfalso
        obtain ⟨rfl, hF⟩ := hc'
        obtain ⟨-, y₀, hy₀, -⟩ := id hF
        have h1 := hg.start _ _ _ hy₀
        obtain ⟨y₁, hy₁⟩ := hg.parent (i + 1) w' z (by omega) hz
        rw [hg.none ht hF] at hy₁
        cases hy₁
      · rw [next_of_not hc'] at hz₀
        have := hg.past _ _ _ _ hz hz₀
        omega
  · intro i' w z hz
    by_cases hc : i' = i + 1 ∧ Fires β W g i j w
    · obtain ⟨rfl, hF⟩ := hc
      rw [next_of_fires hF] at hz
      obtain rfl := Option.some.inj hz
      exact Or.inl hy
    · rw [next_of_not hc] at hz
      exact hg.val _ _ _ hz

/-- The prefix of the high digits of the pointers. -/
def prefixCode (β W xs : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => prefixCode β W xs i * β i + xs i / W i

/-- The true prefix carries the true pointers. -/
structure Path (N κ : ℕ) (β W xs : ℕ → ℕ) (t : ℕ) (g : ℕ → ℕ → Option ℕ) : Prop where
  root : g 0 0 = some (xs 0)
  steps : ∀ i < κ, 2 + i * N + xs i ≤ t → g (i + 1) (prefixCode β W xs (i + 1)) = some (xs (i + 1))

theorem Path.level {xs : ℕ → ℕ} {t : ℕ} {g : ℕ → ℕ → Option ℕ} (hp : Path N κ β W xs t g)
    (hlt : ∀ i < κ, xs i < N) {i : ℕ} (hi : i ≤ κ) (ht : 1 + i * N ≤ t) :
    g i (prefixCode β W xs i) = some (xs i) := by
  cases i with
  | zero => exact hp.root
  | succ i =>
    refine hp.steps i (by omega) ?_
    have := hlt i (by omega)
    rw [add_mul, one_mul] at ht
    omega

theorem Path.next (H : Sizes N κ Q c β W) {i₀ t : ℕ} {g : ℕ → ℕ → Option ℕ} {xs : ℕ → ℕ}
    (hp : Path N κ β W xs t g) (hg : Good N κ β W i₀ t g) (hlt : ∀ i < κ, xs i < N) {i j y : ℕ}
    (hi : i < κ) (hj : j < N) (ht : t + 1 = 2 + i * N + j) (hy : j = xs i → y = xs (i + 1)) :
    Path N κ β W xs (t + 1) (next β W g i j y) := by
  classical
  refine ⟨by rw [next_of_ne (by omega)]; exact hp.root, fun i' hi' h' => ?_⟩
  by_cases hold : 2 + i' * N + xs i' ≤ t
  · have h1 := hp.steps i' hi' hold
    rw [next_of_not, h1]
    rintro ⟨h2, hF⟩
    obtain rfl : i' = i := by omega
    rw [hg.none ht hF] at h1
    cases h1
  · have hx := hlt i' hi'
    have heq : i' * N + xs i' = i * N + j := by omega
    have hii : i' = i := by
      have h1 : (i' * N + xs i') / N = i' := by
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]
      have h2 : (i * N + j) / N = i := by
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
      rw [← h1, heq, h2]
    subst hii
    have hjx : j = xs i' := by omega
    have hβ := H.posβ i'
    have hu : xs i' / W i' < β i' := by
      rw [Nat.div_lt_iff_lt_mul (H.posW i')]
      exact hx.trans_le (H.le i' hi')
    have hF : Fires β W g i' j (prefixCode β W xs (i' + 1)) := by
      refine ⟨?_, xs i', ?_, by rw [hjx]⟩
      · rw [prefixCode, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu, hjx]
      · rw [prefixCode, mul_comm, Nat.mul_add_div hβ, Nat.div_eq_of_lt hu, Nat.add_zero]
        exact hp.level hlt hi'.le (by omega)
    rw [next_of_fires hF, hy hjx]

/-- The transitions of the layer: the tables `0, …, κ - 1`. -/
noncomputable def transition (N κ Q : ℕ) (c β W : ℕ → ℕ) (t a : ℕ) :
    (Reg κ Q → ℝ) →ₗ[ℝ] (Reg κ Q → ℝ) :=
  if 2 ≤ t ∧ (t - 2) / N < κ then token κ Q c β W ((t - 2) / N) ((t - 2) % N) a else LinearMap.id

theorem orbit_enc (H : Sizes N κ Q c β W) (hN : 0 < N) (a : ℕ) (tab : ℕ → ℕ → ℕ) (xs : ℕ → ℕ)
    (htab : ∀ i j, i < κ → j < N → tab i j < N) (hlt : ∀ i < κ, xs i < N)
    (hnext : ∀ i < κ, tab i (xs i) = xs (i + 1)) (i₀ s : ℕ) (g₀ : ℕ → ℕ → Option ℕ)
    (hg₀ : Good N κ β W i₀ s g₀) (n : ℕ) :
    ∃ g, orbit (fun t => transition N κ Q c β W t (tableStream N a tab t)) s (enc κ Q c W g₀) n =
      enc κ Q c W g ∧ Good N κ β W i₀ (s + n) g ∧
      (Path N κ β W xs s g₀ → Path N κ β W xs (s + n) g) := by
  induction n with
  | zero => exact ⟨g₀, rfl, hg₀, id⟩
  | succ n ih =>
    obtain ⟨g, h1, h2, h3⟩ := ih
    simp only [orbit, h1]
    by_cases hc : 2 ≤ s + n + 1 ∧ (s + n + 1 - 2) / N < κ
    · have hj := Nat.mod_lt (s + n + 1 - 2) hN
      have h4 := Nat.div_add_mod (s + n + 1 - 2) N
      rw [mul_comm] at h4
      have ht : s + n + 1 = 2 + (s + n + 1 - 2) / N * N + (s + n + 1 - 2) % N := by omega
      have htok : tableStream N a tab (s + n + 1) =
          tab ((s + n + 1 - 2) / N) ((s + n + 1 - 2) % N) := by
        rw [tableStream, if_neg (by omega)]
      rw [transition, if_pos hc, htok]
      generalize (s + n + 1 - 2) / N = i at *
      generalize (s + n + 1 - 2) % N = j at *
      refine ⟨next β W g i j (tab i j), token_enc H g hc.2 fun w' => h2.none ht,
        h2.next ht (htab i j hc.2 hj), fun hp => ?_⟩
      exact (h3 hp).next H h2 hlt hc.2 hj ht fun h => by rw [h, hnext i hc.2]
    · rw [transition, if_neg hc, LinearMap.id_apply]
      refine ⟨g, rfl, h2.mono (by omega), fun hp => ⟨(h3 hp).root, fun i hi ht => ?_⟩⟩
      refine (h3 hp).steps i hi ?_
      by_cases h5 : 2 ≤ s + n + 1
      · have h6 : κ ≤ (s + n + 1 - 2) / N := by
          by_contra h
          exact hc ⟨h5, by omega⟩
        rw [Nat.le_div_iff_mul_le hN] at h6
        have h7 := Nat.mul_le_mul (show i + 1 ≤ κ by omega) (le_refl N)
        rw [add_mul, one_mul] at h7
        have := hlt i hi
        omega
      · omega

theorem token_of_getX {i j y : ℕ} {h : Reg κ Q → ℝ} (hX : ∀ i q, getX h i q = 0) :
    token κ Q c β W i j y h = h := by
  funext r
  simp only [token, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, incr, hX, mul_zero]
  rcases r with r | r | r <;> simp

theorem orbit_of_getX (a : ℕ) (tab : ℕ → ℕ → ℕ) (s n : ℕ) {h : Reg κ Q → ℝ}
    (hX : ∀ i q, getX h i q = 0) :
    orbit (fun t => transition N κ Q c β W t (tableStream N a tab t)) s h n = h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit, ih, transition]
    split_ifs
    · exact token_of_getX hX
    · rfl

/-- A partial map with one value. -/
def single (i w y i' w' : ℕ) : Option ℕ := if i' = i ∧ w' = w then some y else none

theorem single_eq {i w y i' w' y' : ℕ} (h : single i w y i' w' = some y') :
    i' = i ∧ w' = w ∧ y' = y := by
  unfold single at h
  split_ifs at h with hc
  exact ⟨hc.1, hc.2, (Option.some.inj h).symm⟩

theorem good_single {i w y : ℕ} (hy : y < N ∨ i < κ ∧ y < W i) (t : ℕ) :
    Good N κ β W i t (single i w y) where
  start i' w' y' h := (single_eq h).1.ge
  parent i' w' y' hi h := by have := (single_eq h).1; omega
  past i' w' y' y₀ h h' := by have := (single_eq h).1; have := (single_eq h').1; omega
  val i' w' y' h := by
    obtain ⟨rfl, -, rfl⟩ := single_eq h
    exact hy

theorem enc_single (H : Sizes N κ Q c β W) (i : Fin κ) (q : Fin Q) (r : Reg κ Q) :
    enc κ Q c W (single i (q / W i) (q % W i)) r = if r = Sum.inl (i, q) then 1 else 0 := by
  have hi := i.2
  rcases r with ⟨i', q'⟩ | ⟨i', w'⟩ | w'
  · simp only [enc, Sum.elim_inl, single, Sum.inl.injEq, Prod.mk.injEq]
    by_cases hii : i' = i
    · subst hii
      by_cases hq : (q' : ℕ) / W i' = q / W i'
      · simp only [hq, and_self, if_true, Option.elim_some, Nat.mod_mod, true_and]
        refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
        refine Fin.ext ?_
        rw [← Nat.div_add_mod (q' : ℕ) (W i'), ← Nat.div_add_mod (q : ℕ) (W i'), hq, h]
      · have hq' : q' ≠ q := fun h => hq (by rw [h])
        simp [hq, hq']
    · have : (i' : ℕ) ≠ i := fun h => hii (Fin.ext h)
      simp [this, hii]
  · have hd : (q : ℕ) % W i / W i = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ (H.posW _))
    simp only [enc, Sum.elim_inl, Sum.elim_inr, single, reduceCtorEq, if_false]
    by_cases h : (i' : ℕ) = i ∧ (w' : ℕ) = q / W i
    · simp [h, hd]
    · simp [h]
  · simp only [enc, Sum.elim_inr, single, reduceCtorEq, if_false]
    rw [if_neg (by omega)]
    rfl

theorem enc_mem {i₀ t : ℕ} {g : ℕ → ℕ → Option ℕ}
    (hN : 0 < N) (hg : Good N κ β W i₀ t g) (r : Reg κ Q) :
    enc κ Q c W g r ∈ natSet (max N 2) := by
  have h0 : (0 : ℝ) ∈ natSet (max N 2) := zero_mem_natSet (by omega)
  have h1 : (1 : ℝ) ∈ natSet (max N 2) := one_mem_natSet (by omega)
  rcases r with ⟨i, q⟩ | ⟨i, w⟩ | w
  · simp only [enc, Sum.elim_inl]
    cases g i (q / W i) with
    | none => exact h0
    | some y =>
      simp only [Option.elim_some]
      split_ifs <;> assumption
  · simp only [enc, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    swap
    · exact h0
    cases hgw : g i w with
    | none => exact h0
    | some y =>
      refine natCast_mem_natSet (lt_max_of_lt_left ?_)
      rcases hg.val _ _ _ hgw with h | h
      · exact (Nat.div_le_self _ _).trans_lt h
      · rw [Nat.div_eq_of_lt h.2]
        exact hN
  · simp only [enc, Sum.elim_inr]
    cases hgw : g κ w with
    | none => exact h0
    | some y =>
      refine natCast_mem_natSet (lt_max_of_lt_left ?_)
      rcases hg.val _ _ _ hgw with h | h
      · exact h
      · exact absurd h.1 (lt_irrefl _)

/-- The register `D (i, w)`, zero outside the range. -/
def getD (h : Reg κ Q → ℝ) (i w : ℕ) : ℝ :=
  if hw : i < κ ∧ w < Q then h (Sum.inr (Sum.inl (⟨i, hw.1⟩, ⟨w, hw.2⟩))) else 0

/-- The register `Y w`, zero outside the range. -/
def getY (h : Reg κ Q → ℝ) (w : ℕ) : ℝ := if hw : w < Q then h (Sum.inr (Sum.inr ⟨w, hw⟩)) else 0

/-- The prefix read from the registers `D`. -/
noncomputable def readPrefix (β : ℕ → ℕ) (h : Reg κ Q → ℝ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => readPrefix β h i * β i + ⌊getD h i (readPrefix β h i)⌋₊

theorem prefixCode_lt (H : Sizes N κ Q c β W) {xs : ℕ → ℕ} (hlt : ∀ i < κ, xs i < N) :
    ∀ i ≤ κ, prefixCode β W xs i < c i
  | 0, _ => by rw [H.zero]; exact Nat.one_pos
  | i + 1, hi => by
    have h1 := prefixCode_lt H hlt i (by omega)
    have h2 : xs i / W i < β i := by
      rw [Nat.div_lt_iff_lt_mul (H.posW i)]
      exact (hlt i (by omega)).trans_le (H.le i (by omega))
    rw [H.succ, prefixCode]
    calc prefixCode β W xs i * β i + xs i / W i < prefixCode β W xs i * β i + β i := by omega
      _ = (prefixCode β W xs i + 1) * β i := by ring
      _ ≤ c i * β i := Nat.mul_le_mul h1 le_rfl

theorem readPrefix_enc (H : Sizes N κ Q c β W) {xs : ℕ → ℕ} {t : ℕ} {g : ℕ → ℕ → Option ℕ}
    (hlt : ∀ i < κ, xs i < N) (hp : Path N κ β W xs t g) (ht : 1 + κ * N ≤ t) :
    ∀ i ≤ κ, readPrefix β (enc κ Q c W g) i = prefixCode β W xs i
  | 0, _ => rfl
  | i + 1, hi => by
    have h1 := prefixCode_lt H hlt i (by omega)
    have h2 : c i ≤ Q := by
      rw [← H.total i (by omega)]
      exact Nat.le_mul_of_pos_right _ (H.posW i)
    have h3 := Nat.mul_le_mul (show i ≤ κ by omega) (le_refl N)
    have h4 := hp.level hlt (show i ≤ κ by omega) (by omega)
    have h5 : getD (enc κ Q c W g) i (prefixCode β W xs i) = ((xs i / W i : ℕ) : ℝ) := by
      rw [getD, dif_pos ⟨by omega, by omega⟩]
      simp only [enc, Sum.elim_inl, Sum.elim_inr, h1, if_true, h4, Option.elim_some]
    rw [readPrefix, readPrefix_enc H hlt hp ht i (by omega), h5, Nat.floor_natCast, prefixCode]

/-- After the block `κ - 1` the pointer `xs κ` is read from the state. -/
theorem read_enc (H : Sizes N κ Q c β W) {xs : ℕ → ℕ} {t : ℕ} {g : ℕ → ℕ → Option ℕ}
    (hlt : ∀ i < κ, xs i < N) (hp : Path N κ β W xs t g) (ht : 1 + κ * N ≤ t) :
    ⌊getY (enc κ Q c W g) (readPrefix β (enc κ Q c W g) κ)⌋₊ = xs κ := by
  have h1 := prefixCode_lt H hlt κ le_rfl
  rw [H.last] at h1
  rw [readPrefix_enc H hlt hp ht κ le_rfl, getY, dif_pos h1]
  simp only [enc, Sum.elim_inr, hp.level hlt le_rfl ht, Option.elim_some, Nat.floor_natCast]

end Registers

end SSMComposition

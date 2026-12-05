import SSMComposition.Machine

set_option autoImplicit false

/-!
# Pipelines

Every layer of a pipeline loads one value into its registers at one moment: the first layer loads
the first token, the layer `q + 2` loads the entry of table `g + q` at the pointer carried by the
layer below. After that the layer applies linear transitions that depend on the tokens only. Layers
are counted from `0` in this file.
-/

namespace SSMComposition

namespace Pipeline

variable {R : Type}

/-- The value loaded by layer `q` at time `t`, if any. -/
def load (N g : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, t, tok, _ => if t = 1 then some tok else none
  | q + 1, t, tok, ptr => if 2 ≤ t ∧ (t - 2) / N = g + q ∧ (t - 2) % N = ptr then some tok else none

/-- The pipeline with the encodings `enc`, the transitions `A` and the readouts `read`; a layer
passes on the token and a pointer. -/
noncomputable def pipe (N g : ℕ) (enc : ℕ → ℕ → R → ℝ)
    (A : ℕ → ℕ → ℕ → (R → ℝ) →ₗ[ℝ] (R → ℝ)) (read : ℕ → (R → ℝ) → ℕ) :
    Machine R (Fin (N + 2) × Fin (N + 2)) where
  emb a _ := (Fin.ofNat _ a, 0)
  A ℓ t w := A (ℓ - 1) t w.1
  b ℓ t w := (load N g (ℓ - 1) t w.1 w.2).elim 0 (enc (ℓ - 1))
  out ℓ _ h w := (w.1, Fin.ofNat _ (read (ℓ - 1) h))

/-- The orbit of a vector under transitions, from time `s`. -/
def orbit (A : ℕ → (R → ℝ) →ₗ[ℝ] (R → ℝ)) (s : ℕ) (v : R → ℝ) : ℕ → R → ℝ
  | 0 => v
  | k + 1 => A (s + k + 1) (orbit A s v k)

/-- The moment at which layer `q` loads. -/
def moment (N g : ℕ) (xs : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | q + 1 => 2 + (g + q) * N + xs (g + q)

/-- The value loaded by layer `q`. -/
def value (g : ℕ) (xs : ℕ → ℕ) : ℕ → ℕ
  | 0 => xs 0
  | q + 1 => xs (g + q + 1)

/-- The data of one instance: a stream of `K` tables and the pointers `xs`. -/
structure Data (N g L K : ℕ) (tab : ℕ → ℕ → ℕ) (xs : ℕ → ℕ) : Prop where
  pos : 1 ≤ N
  depth : g + L ≤ K + 1
  lt : ∀ i < g + L, xs i < N
  next : ∀ i, i + 1 < g + L → tab i (xs i) = xs (i + 1)
  tok : ∀ i j, i < K → j < N → tab i j < N + 2

section

variable {N g L K : ℕ} {tab : ℕ → ℕ → ℕ} {xs : ℕ → ℕ}

theorem Data.stream_lt (D : Data N g L K tab xs) (hL : 1 ≤ L) {t : ℕ} (ht : t ≤ 1 + K * N) :
    tableStream N (xs 0) tab t < N + 2 := by
  have hpos := D.pos
  unfold tableStream
  split_ifs with h
  · have := D.lt 0 (by omega)
    omega
  · refine D.tok _ _ ?_ (Nat.mod_lt _ (by omega))
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega

theorem Data.moment_le (D : Data N g L K tab xs) (q : ℕ) (hq : q < L) :
    moment N g xs q ≤ 1 + (g + q) * N := by
  cases q with
  | zero => simp only [moment]; omega
  | succ q =>
    have := D.lt (g + q) (by omega)
    simp only [moment]
    have h2 : (g + (q + 1)) * N = (g + q) * N + N := by ring
    omega

theorem Data.one_le_moment (q : ℕ) : 1 ≤ moment N g xs q := by
  cases q <;> simp only [moment] <;> omega

theorem Data.moment_bounds (D : Data N g L K tab xs) {q t : ℕ} (hq : q < L)
    (ht : 1 + (g + q) * N ≤ t) : 0 < moment N g xs q ∧ moment N g xs q ≤ 0 + t := by
  have h1 := D.moment_le q hq
  have h2 := Data.one_le_moment (N := N) (g := g) (xs := xs) q
  omega

theorem Data.load_eq (D : Data N g L K tab xs) {q t ptr : ℕ} (hq : q < L)
    (hptr : ∀ q', q = q' + 1 → 1 + (g + q') * N ≤ t → ptr = xs (g + q')) (ht : 1 ≤ t) :
    load N g q t (tableStream N (xs 0) tab t) ptr =
      if t = moment N g xs q then some (value g xs q) else none := by
  have hpos := D.pos
  cases q with
  | zero =>
    rw [show moment N g xs 0 = 1 from rfl, load, value]
    split_ifs with h
    · subst h; rw [tableStream_one]
    · rfl
  | succ q =>
    have hlt := D.lt (g + q) (by omega)
    rw [show moment N g xs (q + 1) = 2 + (g + q) * N + xs (g + q) from rfl, load, value]
    by_cases h : t = 2 + (g + q) * N + xs (g + q)
    · have hp := hptr q rfl (by omega)
      have h2 : t - 2 = xs (g + q) + (g + q) * N := by omega
      rw [if_pos h, if_pos, h, tableStream_entry _ _ _ _ _ hlt, D.next (g + q) (by omega)]
      refine ⟨by omega, ?_, ?_⟩
      · rw [h2, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, Nat.zero_add]
      · rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, hp]
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2, h3⟩
      have h4 := Nat.div_add_mod (t - 2) N
      rw [h2, mul_comm] at h4
      have hp := hptr q rfl (by omega)
      omega

variable (enc : ℕ → ℕ → R → ℝ) (A : ℕ → ℕ → ℕ → (R → ℝ) →ₗ[ℝ] (R → ℝ))
  (read : ℕ → (R → ℝ) → ℕ)

theorem Data.y_fst (D : Data N g L K tab xs) (hL : 1 ≤ L) {t : ℕ} (ht : t ≤ 1 + K * N) (ℓ : ℕ) :
    (((pipe N g enc A read).y (tableStream N (xs 0) tab) ℓ t).1 : ℕ) =
      tableStream N (xs 0) tab t := by
  induction ℓ with
  | zero => exact Nat.mod_eq_of_lt (D.stream_lt hL ht)
  | succ ℓ ih => exact ih

theorem Data.lin_eq (D : Data N g L K tab xs) (hL : 1 ≤ L) (q s : ℕ) (v : R → ℝ) :
    ∀ k, s + k ≤ 1 + K * N →
      (pipe N g enc A read).lin (tableStream N (xs 0) tab) (q + 1) s v k =
        orbit (fun t => A q t (tableStream N (xs 0) tab t)) s v k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Machine.lin, Data.lin_eq D hL q s v k (by omega), orbit]
    change A q (s + k + 1) _ _ = _
    rw [Nat.add_sub_cancel, D.y_fst enc A read hL (by omega)]

theorem Data.aff_eq (D : Data N g L K tab xs) (hL : 1 ≤ L) {q : ℕ} (hq : q < L)
    (hptr : ∀ q' t, q = q' + 1 → 1 + (g + q') * N ≤ t → t ≤ 1 + K * N →
      (((pipe N g enc A read).y (tableStream N (xs 0) tab) (q' + 1) t).2 : ℕ) = xs (g + q'))
    (s : ℕ) : ∀ k, s + k ≤ 1 + K * N →
      (pipe N g enc A read).aff (tableStream N (xs 0) tab) (q + 1) s k =
        if s < moment N g xs q ∧ moment N g xs q ≤ s + k then
          orbit (fun t => A q t (tableStream N (xs 0) tab t)) (moment N g xs q)
            (enc q (value g xs q)) (s + k - moment N g xs q)
        else 0
  | 0, _ => by
    rw [if_neg (by omega)]
    rfl
  | k + 1, hk => by
    have h1 : (pipe N g enc A read).aff (tableStream N (xs 0) tab) (q + 1) s (k + 1) =
        A q (s + k + 1) (tableStream N (xs 0) tab (s + k + 1))
          ((pipe N g enc A read).aff (tableStream N (xs 0) tab) (q + 1) s k) +
        (if s + k + 1 = moment N g xs q then some (value g xs q) else none).elim 0 (enc q) := by
      rw [← D.load_eq (ptr := ((pipe N g enc A read).y (tableStream N (xs 0) tab) q
        (s + k + 1)).2) hq ?_ (by omega)]
      · rw [Machine.aff, Nat.add_sub_cancel]
        change A q (s + k + 1) _ _ + (load N g q _ _ _).elim 0 (enc q) = _
        rw [D.y_fst enc A read hL (by omega)]
      · rintro q' rfl h
        exact hptr q' _ rfl h (by omega)
    rw [h1, Data.aff_eq D hL hq hptr s k (by omega)]
    by_cases hm : s + k + 1 = moment N g xs q
    · rw [if_neg (by omega), if_pos hm, if_pos (by omega), map_zero, zero_add,
        show s + (k + 1) - moment N g xs q = 0 by omega]
      rfl
    · rw [if_neg hm]
      simp only [Option.elim_none, add_zero]
      by_cases hc : s < moment N g xs q ∧ moment N g xs q ≤ s + k
      · rw [if_pos hc, if_pos (by omega),
          show s + (k + 1) - moment N g xs q = s + k - moment N g xs q + 1 by omega, orbit,
          show moment N g xs q + (s + k - moment N g xs q) + 1 = s + k + 1 by omega]
      · rw [if_neg hc, if_neg (by omega), map_zero]

/-- The state of layer `q` on the instance at time `t`, after its moment. -/
noncomputable def final (N g : ℕ) (enc : ℕ → ℕ → R → ℝ)
    (A : ℕ → ℕ → ℕ → (R → ℝ) →ₗ[ℝ] (R → ℝ)) (tab : ℕ → ℕ → ℕ) (xs : ℕ → ℕ) (q t : ℕ) : R → ℝ :=
  orbit (fun t => A q t (tableStream N (xs 0) tab t)) (moment N g xs q)
    (enc q (value g xs q)) (t - moment N g xs q)

theorem Data.y_snd (D : Data N g L K tab xs) (hL : 1 ≤ L)
    (hread : ∀ q, q + 1 < L → ∀ t, 1 + (g + q) * N ≤ t → t ≤ 1 + K * N →
      read q (final N g enc A tab xs q t) = xs (g + q)) (q : ℕ) (hq : q < L) (t : ℕ)
    (h1 : 1 + (g + q) * N ≤ t) (h2 : t ≤ 1 + K * N) :
    (((pipe N g enc A read).y (tableStream N (xs 0) tab) (q + 1) t).2 : ℕ) =
      read q (final N g enc A tab xs q t) % (N + 2) := by
  induction q generalizing t with
  | zero =>
    have ha := D.aff_eq enc A read hL hq (fun q' _ h => absurd h (by omega)) 0 t (by omega)
    rw [if_pos (D.moment_bounds hq h1), ← Machine.scan_eq_aff] at ha
    simp only [Nat.zero_add] at ha
    change read 0 ((pipe N g enc A read).scan 1 _ t) % (N + 2) = _
    rw [show (pipe N g enc A read).scan 1 ((pipe N g enc A read).y (tableStream N (xs 0) tab) 0) t =
      final N g enc A tab xs 0 t from ha]
  | succ q ih =>
    have hptr : ∀ q' t, q + 1 = q' + 1 → 1 + (g + q') * N ≤ t → t ≤ 1 + K * N →
        (((pipe N g enc A read).y (tableStream N (xs 0) tab) (q' + 1) t).2 : ℕ) =
          xs (g + q') := by
      intro q' t' hq' h3 h4
      obtain rfl : q = q' := by omega
      rw [ih (by omega) t' h3 h4, hread q (by omega) t' h3 h4, Nat.mod_eq_of_lt]
      have := D.lt (g + q) (by omega)
      omega
    have ha := D.aff_eq enc A read hL hq hptr 0 t (by omega)
    rw [if_pos (D.moment_bounds hq h1), ← Machine.scan_eq_aff] at ha
    simp only [Nat.zero_add] at ha
    change read (q + 1) ((pipe N g enc A read).scan (q + 1 + 1) _ t) % (N + 2) = _
    rw [show (pipe N g enc A read).scan (q + 1 + 1)
      ((pipe N g enc A read).y (tableStream N (xs 0) tab) (q + 1)) t =
      final N g enc A tab xs (q + 1) t from ha]

end

/-- A pipeline whose registers stay in `V` and whose readouts are right gives an SSM. -/
theorem exists_ssm [DecidableEq R] {N g L K d p : ℕ} (T : Task)
    (hlen : T.length = 1 + K * N) (hL : 1 ≤ L)
    (e : R ≃ Fin d) (V : Finset ℝ) (hV : V.card ≤ 2 ^ p) (h0 : 0 ∈ V) (h1 : 1 ∈ V)
    (enc : ℕ → ℕ → R → ℝ) (A : ℕ → ℕ → ℕ → (R → ℝ) →ₗ[ℝ] (R → ℝ)) (read : ℕ → (R → ℝ) → ℕ)
    (tab : T.Instance → ℕ → ℕ → ℕ) (xs : T.Instance → ℕ → ℕ)
    (hstream : ∀ I, T.stream I = tableStream N (xs I 0) (tab I))
    (D : ∀ I, Data N g L K (tab I) (xs I))
    (hread : ∀ I q, q + 1 < L → ∀ t, 1 + (g + q) * N ≤ t → t ≤ 1 + K * N →
      read q (final N g enc A (tab I) (xs I) q t) = xs I (g + q))
    (hanswer : ∀ I, read (L - 1) (final N g enc A (tab I) (xs I) (L - 1) (1 + K * N)) = T.answer I)
    (hsmall : ∀ I, T.answer I < N + 2)
    (hlin : ∀ I q s k r r', q < L → s + k ≤ 1 + K * N →
      orbit (fun t => A q t (T.stream I t)) s (Pi.single r 1) k r' ∈ V)
    (haff : ∀ I q k r, q < L → moment N g (xs I) q + k ≤ 1 + K * N →
      orbit (fun t => A q t (T.stream I t)) (moment N g (xs I) q) (enc q (value g (xs I) q)) k r
        ∈ V) :
    ∃ (m : ℕ) (S : SSM L d m), Solves S T ∧ HasFullPrecision S T p ∧
      ((∀ q t a r r', r ≠ r' → A q t a (Pi.single r 1) r' = 0) → S.IsDiagonal) := by
  have hy := fun I => (D I).y_snd enc A read hL (hread I)
  have hptr : ∀ I q, q < L → ∀ q' t, q = q' + 1 → 1 + (g + q') * N ≤ t → t ≤ 1 + K * N →
      (((pipe N g enc A read).y (tableStream N (xs I 0) (tab I)) (q' + 1) t).2 : ℕ) =
        xs I (g + q') := by
    intro I q hq q' t hqq h3 h4
    subst hqq
    rw [hy I q' (by omega) t h3 h4, hread I q' (by omega) t h3 h4, Nat.mod_eq_of_lt]
    have := (D I).lt (g + q') (by omega)
    omega
  have key := (pipe N g enc A read).exists_ssm L (0, 0) e T p V hV h0 h1
    ⟨fun w => w.2, fun I => ?_⟩ (fun I ℓ s k r r' h2 h3 h4 => ?_) fun I ℓ s k r h2 h3 h4 => ?_
  · obtain ⟨m, S, hS, hp, hd⟩ := key
    exact ⟨m, S, hS, hp, fun h => hd fun ℓ t w r r' hr => h _ _ _ _ _ hr⟩
  · rw [hlen, hstream]
    have hle := Nat.mul_le_mul (show g + (L - 1) ≤ K by have := (D I).depth; omega) (le_refl N)
    have := hy I (L - 1) (by omega) (1 + K * N) (by omega) le_rfl
    rw [show L - 1 + 1 = L by omega] at this
    exact this.trans (by rw [hanswer, Nat.mod_eq_of_lt (hsmall I)])
  · obtain ⟨q, rfl⟩ : ∃ q, ℓ = q + 1 := ⟨ℓ - 1, by omega⟩
    have := hlin I q s k r r' (by omega) (by omega)
    rw [hstream] at this ⊢
    rwa [(D I).lin_eq enc A read hL q s _ k (by omega)]
  · obtain ⟨q, rfl⟩ : ∃ q, ℓ = q + 1 := ⟨ℓ - 1, by omega⟩
    rw [hstream, (D I).aff_eq enc A read hL (by omega) (hptr I q (by omega)) s k (by omega)]
    split_ifs with hc
    · have := haff I q (s + k - moment N g (xs I) q) r (by omega) (by omega)
      rwa [hstream] at this
    · exact h0

end Pipeline

end SSMComposition

import SSMComposition.Diagonal

set_option autoImplicit false

/-!
# One layer that composes several functions

Arguments are split into digits with a base that grows from block to block: an argument `y` of table
`i` is `(y / W i, y % W i)` with `y / W i < β i`. A prefix `w < c i` codes the high digits guessed
for the tables before `i`. The register `X (i, q)` with `q = w W_i + v` says whether the argument of
table `i` reached under the prefix `w` has the low digit `v`; the register `D (i, w)` holds its high
digit; the register `Y w` holds the value after the last table under the full prefix `w`.

The state is at all times the image of a partial map `g` (level and prefix to value).
-/

namespace SSMComposition

open Pipeline

namespace Registers

/-- Sizes: prefixes `c`, high digits `β`, low digits `W`, total `Q`, for `κ` tables on `[N]`. -/
structure Sizes (N κ Q : ℕ) (c β W : ℕ → ℕ) : Prop where
  pos : 0 < Q
  zero : c 0 = 1
  succ : ∀ i, c (i + 1) = c i * β i
  total : ∀ i < κ, c i * W i = Q
  last : c κ = Q
  le : ∀ i < κ, N ≤ β i * W i
  posW : ∀ i, 0 < W i
  posβ : ∀ i, 0 < β i

/-- Registers `X`, `D` and `Y`. -/
abbrev Reg (κ Q : ℕ) : Type := (Fin κ × Fin Q) ⊕ (Fin κ × Fin Q) ⊕ Fin Q

variable {N κ Q : ℕ} {c β W : ℕ → ℕ}

/-- The register `X (i, q)`, zero outside the range. -/
def getX (h : Reg κ Q → ℝ) (i q : ℕ) : ℝ :=
  if hq : i < κ ∧ q < Q then h (Sum.inl (⟨i, hq.1⟩, ⟨q, hq.2⟩)) else 0

/-- The state of a partial map. -/
noncomputable def enc (κ Q : ℕ) (c W : ℕ → ℕ) (g : ℕ → ℕ → Option ℕ) : Reg κ Q → ℝ :=
  Sum.elim
    (fun x => (g x.1 (x.2 / W x.1)).elim 0 fun y => if y % W x.1 = x.2 % W x.1 then 1 else 0)
    (Sum.elim (fun x => if (x.2 : ℕ) < c x.1 then
        (g x.1 x.2).elim 0 fun y => ((y / W x.1 : ℕ) : ℝ) else 0)
      fun w => (g κ w).elim 0 fun y => (y : ℝ))

/-- The increment of the registers at the entry `j` of table `i` with the value `y`. -/
noncomputable def incr (κ Q : ℕ) (c β W : ℕ → ℕ) (i j y : ℕ) (h : Reg κ Q → ℝ) : Reg κ Q → ℝ :=
  Sum.elim
    (fun x : Fin κ × Fin Q =>
      if (x.1 : ℕ) = i + 1 ∧ y % W x.1 = x.2 % W x.1 ∧ x.2 / W x.1 % β i = j / W i then
        getX h i (x.2 / W x.1 / β i * W i + j % W i) else 0)
    (Sum.elim
      (fun x : Fin κ × Fin Q =>
        if (x.1 : ℕ) = i + 1 ∧ x.2 % β i = j / W i ∧ x.2 < c (i + 1) then
          ((y / W x.1 : ℕ) : ℝ) * getX h i (x.2 / β i * W i + j % W i) else 0)
      fun w : Fin Q => if κ = i + 1 ∧ w % β i = j / W i then
        (y : ℝ) * getX h i (w / β i * W i + j % W i) else 0)

theorem getX_add (h h' : Reg κ Q → ℝ) (i q : ℕ) : getX (h + h') i q = getX h i q + getX h' i q := by
  unfold getX
  split_ifs <;> simp

theorem getX_smul (a : ℝ) (h : Reg κ Q → ℝ) (i q : ℕ) : getX (a • h) i q = a * getX h i q := by
  unfold getX
  split_ifs <;> simp

theorem incr_add (i j y : ℕ) (h h' : Reg κ Q → ℝ) :
    incr κ Q c β W i j y (h + h') = incr κ Q c β W i j y h + incr κ Q c β W i j y h' := by
  funext r
  rcases r with r | r | r <;>
    simp only [incr, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, getX_add] <;> split_ifs <;> ring

theorem incr_smul (i j y : ℕ) (a : ℝ) (h : Reg κ Q → ℝ) :
    incr κ Q c β W i j y (a • h) = a • incr κ Q c β W i j y h := by
  funext r
  rcases r with r | r | r <;>
    simp only [incr, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, getX_smul] <;>
    split_ifs <;> ring

/-- The transition at the entry `j` of table `i` with the value `y`. -/
noncomputable def token (κ Q : ℕ) (c β W : ℕ → ℕ) (i j y : ℕ) :
    (Reg κ Q → ℝ) →ₗ[ℝ] (Reg κ Q → ℝ) where
  toFun h := h + incr κ Q c β W i j y h
  map_add' h h' := by rw [incr_add]; abel
  map_smul' a h := by rw [incr_smul, RingHom.id_apply, smul_add]

/-- The entry `(j, y)` of table `i` continues the prefix `w'`. -/
def Fires (β W : ℕ → ℕ) (g : ℕ → ℕ → Option ℕ) (i j w' : ℕ) : Prop :=
  w' % β i = j / W i ∧ ∃ y₀, g i (w' / β i) = some y₀ ∧ y₀ % W i = j % W i

open Classical in
/-- The partial map after the entry `(j, y)` of table `i`. -/
noncomputable def next (β W : ℕ → ℕ) (g : ℕ → ℕ → Option ℕ) (i j y : ℕ) (i' w' : ℕ) : Option ℕ :=
  if i' = i + 1 ∧ Fires β W g i j w' then some y else g i' w'

open Classical in
theorem getX_enc (H : Sizes N κ Q c β W) (g : ℕ → ℕ → Option ℕ) {i w v : ℕ} (hi : i < κ)
    (hw : w < c i) (hv : v < W i) : getX (enc κ Q c W g) i (w * W i + v) =
      if ∃ y₀, g i w = some y₀ ∧ y₀ % W i = v then 1 else 0 := by
  have hlt : w * W i + v < Q := by
    rw [← H.total i hi]
    calc w * W i + v < w * W i + W i := by omega
      _ = (w + 1) * W i := by ring
      _ ≤ c i * W i := Nat.mul_le_mul hw le_rfl
  have h1 : (w * W i + v) / W i = w := by
    rw [mul_comm, Nat.mul_add_div (H.posW i), Nat.div_eq_of_lt hv, Nat.add_zero]
  have h2 : (w * W i + v) % W i = v := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  rw [getX, dif_pos ⟨hi, hlt⟩]
  simp only [enc, Sum.elim_inl, h1, h2]
  cases hg : g i w with
  | none => simp
  | some y => simp

theorem div_lt_c (H : Sizes N κ Q c β W) {i w' : ℕ} (hw : w' < c (i + 1)) : w' / β i < c i := by
  rw [Nat.div_lt_iff_lt_mul (H.posβ i), ← H.succ]
  exact hw

open Classical in
theorem getX_enc' (H : Sizes N κ Q c β W) (g : ℕ → ℕ → Option ℕ) {i j w' : ℕ} (hi : i < κ)
    (hw : w' < c (i + 1)) (hu : w' % β i = j / W i) :
    getX (enc κ Q c W g) i (w' / β i * W i + j % W i) = if Fires β W g i j w' then 1 else 0 := by
  rw [getX_enc H g hi (div_lt_c H hw) (Nat.mod_lt _ (H.posW i))]
  simp [Fires, hu]

/-- The transition acts on the state of a partial map as the continuation of prefixes. -/
theorem token_enc (H : Sizes N κ Q c β W) (g : ℕ → ℕ → Option ℕ) {i j y : ℕ} (hi : i < κ)
    (hnone : ∀ w', Fires β W g i j w' → g (i + 1) w' = none) :
    token κ Q c β W i j y (enc κ Q c W g) = enc κ Q c W (next β W g i j y) := by
  classical
  funext r
  simp only [token, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, incr]
  rcases r with ⟨⟨i', hi'⟩, ⟨q', hq'⟩⟩ | ⟨⟨i', hi'⟩, ⟨w', hw'⟩⟩ | ⟨w', hw'⟩
  · simp only [Sum.elim_inl]
    by_cases hii : i' = i + 1
    · subst hii
      have hw : q' / W (i + 1) < c (i + 1) := by
        rw [Nat.div_lt_iff_lt_mul (H.posW _), H.total _ hi']
        exact hq'
      by_cases hF : Fires β W g i j (q' / W (i + 1))
      · rw [getX_enc' H g hi hw hF.1, if_pos hF]
        simp [enc, next, hF, hnone _ hF, hF.1]
      · have h0 : (if i + 1 = i + 1 ∧ y % W (i + 1) = q' % W (i + 1) ∧
            q' / W (i + 1) % β i = j / W i then
            getX (enc κ Q c W g) i (q' / W (i + 1) / β i * W i + j % W i) else 0) = 0 := by
          split_ifs with h
          · rw [getX_enc' H g hi hw h.2.2, if_neg hF]
          · rfl
        rw [h0, add_zero]
        simp [enc, next, hF]
    · rw [if_neg (fun h => hii h.1), add_zero]
      simp [enc, next, hii]
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases hii : i' = i + 1
    · subst hii
      by_cases hwc : w' < c (i + 1)
      · by_cases hF : Fires β W g i j w'
        · rw [if_pos ⟨rfl, hF.1, hwc⟩, getX_enc' H g hi hwc hF.1, if_pos hF]
          simp [enc, next, hF, hnone _ hF, hwc]
        · have h0 : (if i + 1 = i + 1 ∧ w' % β i = j / W i ∧ w' < c (i + 1) then
              ((y / W (i + 1) : ℕ) : ℝ) *
              getX (enc κ Q c W g) i (w' / β i * W i + j % W i) else 0) = 0 := by
            split_ifs with h
            · rw [getX_enc' H g hi hwc h.2.1, if_neg hF, mul_zero]
            · rfl
          rw [h0, add_zero]
          simp [enc, next, hF]
      · rw [if_neg (fun h => hwc h.2.2), add_zero]
        simp [enc, hwc]
    · rw [if_neg (fun h => hii h.1), add_zero]
      simp [enc, next, hii]
  · simp only [Sum.elim_inr]
    by_cases hii : κ = i + 1
    · have hwc : w' < c (i + 1) := by rw [← hii, H.last]; exact hw'
      by_cases hF : Fires β W g i j w'
      · rw [if_pos ⟨hii, hF.1⟩, getX_enc' H g hi hwc hF.1, if_pos hF]
        simp [enc, next, hF, hnone _ hF, hii]
      · have h0 : (if κ = i + 1 ∧ w' % β i = j / W i then (y : ℝ) *
            getX (enc κ Q c W g) i (w' / β i * W i + j % W i) else 0) = 0 := by
          split_ifs with h
          · rw [getX_enc' H g hi hwc h.2, if_neg hF, mul_zero]
          · rfl
        rw [h0, add_zero]
        simp [enc, next, hF]
    · rw [if_neg (fun h => hii h.1), add_zero]
      simp [enc, next, hii]

end Registers

end SSMComposition

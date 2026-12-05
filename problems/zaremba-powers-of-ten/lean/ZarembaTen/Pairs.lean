import ZarembaTen.Fold

set_option autoImplicit false

namespace ZarembaTen

open Mat

/-! Pairs of words whose values differ by one half, also after reversal, and their folds. -/

/-- Two words with the denominator `q` and letters between one and five, whose values differ by
one half; the same holds for the reversed words. One value is in the lower half of the unit
interval and begins with a letter from two to four, the other begins with a one and a letter from
one to three; likewise at the end. -/
def Pair (q : ℤ) : Prop :=
  ∃ t₁ t₂ w v : List ℕ, StartA t₁ ∧ StartB t₂ ∧ Letters w ∧ Letters v ∧
    det (mat w) = 1 ∧ det (mat v) = 1 ∧ (mat w).q = q ∧ (mat v).q = q ∧
    2 * (mat v).a = 2 * (mat w).a + q ∧
    ((EndA t₁ w ∧ EndB t₂ v ∧ 2 * (mat v).b = 2 * (mat w).b + q) ∨
      (EndB t₁ w ∧ EndA t₂ v ∧ 2 * (mat w).b = 2 * (mat v).b + q))

/-- Words folded with themselves give a pair. -/
theorem pair_straight {t₁ t₂ m₁ m₂ : List ℕ} {q x : ℤ} {X Y : Mat} (h₁ : StartA t₁)
    (h₂ : StartB t₂) (l₁ : Letters t₁) (l₂ : Letters t₂) (k₁ : Letters m₁) (k₂ : Letters m₂)
    (e₁ : mat (t₁ ++ m₁ ++ t₁.reverse) = fold X x X)
    (e₂ : mat (t₂ ++ m₂ ++ t₂.reverse) = fold Y x Y)
    (dX : det X = 1) (dY : det Y = 1) (qX : X.q = q) (qY : Y.q = q)
    (ha : 2 * Y.a = 2 * X.a + q) : Pair (x * q ^ 2) := by
  obtain ⟨r₁, f₁⟩ := sandwich_A (t := t₁) m₁ h₁
  obtain ⟨r₂, f₂⟩ := sandwich_B (t := t₂) m₂ h₂
  obtain ⟨p1, p2, p3, p4⟩ := fold_entries X X x
  obtain ⟨s1, s2, s3, s4⟩ := fold_entries Y Y x
  refine ⟨t₁ ++ r₁, t₂ ++ r₂, _, _, h₁.append r₁, h₂.append r₂,
    letters_append.2 ⟨letters_append.2 ⟨l₁, k₁⟩, letters_reverse.2 l₁⟩,
    letters_append.2 ⟨letters_append.2 ⟨l₂, k₂⟩, letters_reverse.2 l₂⟩, ?_, ?_, ?_, ?_, ?_,
    .inl ⟨f₁, f₂, ?_⟩⟩
  · rw [e₁, p4, dX, mul_one]
  · rw [e₂, s4, dY, mul_one]
  · rw [e₁, p1, qX]; ring
  · rw [e₂, s1, qY]; ring
  · rw [e₁, e₂, p3, s3]
    simp only [det] at dX dY
    rw [qX] at dX ⊢
    rw [qY] at dY ⊢
    linear_combination x * q * ha + 2 * dY - 2 * dX
  · rw [e₁, e₂, p2, s2]
    simp only [det] at dX dY
    rw [qX] at dX ⊢
    rw [qY] at dY ⊢
    linear_combination x * q * ha - 2 * dY + 2 * dX

/-- Words folded with the companions give a pair; the connectors are those of five halves. -/
theorem pair_cross {t₁ t₂ m₁ m₂ : List ℕ} {q Q x y : ℤ} {X Y : Mat} (h₁ : StartA t₁)
    (h₂ : StartB t₂) (l₁ : Letters t₁) (l₂ : Letters t₂) (k₁ : Letters m₁) (k₂ : Letters m₂)
    (e₁ : mat (t₁ ++ m₁ ++ t₂.reverse) = fold X x Y)
    (e₂ : mat (t₂ ++ m₂ ++ t₁.reverse) = fold Y y X)
    (dX : det X = 1) (dY : det Y = 1) (qX : X.q = q) (qY : Y.q = q)
    (ha : 2 * Y.a = 2 * X.a + q) (hx : 2 * Y.b = 2 * X.b + (2 * x - 5) * q)
    (hy : 2 * X.b = 2 * Y.b + (2 * y - 5) * q) (hQ : 2 * Q = 5 * q ^ 2) : Pair Q := by
  obtain ⟨r₁, f₁⟩ := sandwich_B (t := t₁) m₁ h₂
  obtain ⟨r₂, f₂⟩ := sandwich_A (t := t₂) m₂ h₁
  obtain ⟨p1, p2, p3, p4⟩ := fold_entries X Y x
  obtain ⟨s1, s2, s3, s4⟩ := fold_entries Y X y
  have cX := dX
  have cY := dY
  simp only [det] at cX cY
  rw [qX] at cX
  rw [qY] at cY
  refine ⟨t₁ ++ r₁, t₂ ++ r₂, _, _, h₁.append r₁, h₂.append r₂,
    letters_append.2 ⟨letters_append.2 ⟨l₁, k₁⟩, letters_reverse.2 l₂⟩,
    letters_append.2 ⟨letters_append.2 ⟨l₂, k₂⟩, letters_reverse.2 l₁⟩, ?_, ?_, ?_, ?_, ?_,
    .inr ⟨f₁, f₂, ?_⟩⟩
  · rw [e₁, p4, dX, dY, mul_one]
  · rw [e₂, s4, dX, dY, mul_one]
  · rw [e₁, p1, qX, qY]
    have : 2 * (x * q * q + X.b * q - q * Y.b) = 2 * Q := by
      linear_combination -q * hx - hQ
    linarith
  · rw [e₂, s1, qX, qY]
    have : 2 * (y * q * q + Y.b * q - q * X.b) = 2 * Q := by
      linear_combination -q * hy - hQ
    linarith
  · rw [e₁, e₂, p3, s3, qX, qY]
    have : 2 * (2 * (y * Y.a * q + Y.s * q - Y.a * X.b)) =
        2 * (2 * (x * X.a * q + X.s * q - X.a * Y.b) + Q) := by
      linear_combination 4 * cY - 4 * cX - 2 * Y.a * hy + 2 * X.a * hx + 5 * q * ha - hQ
    linarith
  · rw [e₁, e₂, p2, s2, qX, qY]
    have : 2 * (2 * (x * q * Y.a + X.b * Y.a - q * Y.s)) =
        2 * (2 * (y * q * X.a + Y.b * X.a - q * X.s) + Q) := by
      linear_combination -4 * cY + 4 * cX - 2 * Y.a * hx + 2 * X.a * hy + 5 * q * ha - hQ
    linarith

/-- The two words of a pair contain their beginnings. -/
theorem letters_of_prefix {t w : List ℕ} (h : ∃ e, w = t ++ e) (lw : Letters w) : Letters t := by
  obtain ⟨e, rfl⟩ := h
  exact (letters_append.1 lw).1

/-- The fold with the connector one. -/
theorem Pair.one {q : ℤ} (h : Pair q) : Pair (q ^ 2) := by
  obtain ⟨t₁, t₂, w, v, h₁, h₂, lw, lv, dw, dv, qw, qv, ha, hb⟩ := h
  have ew : EndA t₁ w ∨ EndB t₁ w := hb.imp (·.1) (·.1)
  have ev : EndA t₂ v ∨ EndB t₂ v := hb.symm.imp (·.2.1) (·.2.1)
  obtain ⟨m₁, k₁, e₁⟩ := fold_one ew
  obtain ⟨m₂, k₂, e₂⟩ := fold_one ev
  have := pair_straight h₁ h₂ (letters_of_prefix (ew.elim EndA.prefix EndB.prefix) lw)
    (letters_of_prefix (ev.elim EndA.prefix EndB.prefix) lv) k₁ k₂ e₁ e₂ dw dv qw qv ha
  simpa using this

/-- The fold with an integer connector from two to five. -/
theorem Pair.int {q : ℤ} (h : Pair q) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 4) :
    Pair ((j + 1) * q ^ 2) := by
  obtain ⟨t₁, t₂, w, v, h₁, h₂, lw, lv, dw, dv, qw, qv, ha, hb⟩ := h
  have ew : EndA t₁ w ∨ EndB t₁ w := hb.imp (·.1) (·.1)
  have ev : EndA t₂ v ∨ EndB t₂ v := hb.symm.imp (·.2.1) (·.2.1)
  have pw := ew.elim EndA.prefix EndB.prefix
  have pv := ev.elim EndA.prefix EndB.prefix
  obtain ⟨m₁, k₁, e₁⟩ := fold_word j hj hj' pw ew lw
  obtain ⟨m₂, k₂, e₂⟩ := fold_word j hj hj' pv ev lv
  exact pair_straight h₁ h₂ (letters_of_prefix pw lw) (letters_of_prefix pv lv) k₁ k₂ e₁ e₂
    dw dv qw qv ha

/-- The fold with the connector five halves. -/
theorem Pair.half {q Q : ℤ} (h : Pair q) (hQ : 2 * Q = 5 * q ^ 2) : Pair Q := by
  obtain ⟨t₁, t₂, w, v, h₁, h₂, lw, lv, dw, dv, qw, qv, ha, hb⟩ := h
  rcases hb with ⟨ew, ev, hb⟩ | ⟨ew, ev, hb⟩
  · obtain ⟨m₁, k₁, e₁⟩ := fold_word 2 (by omega) (by omega) ew.prefix (.inr ev) lw
    obtain ⟨m₂, k₂, e₂⟩ := fold_word 1 (by omega) (by omega) ev.prefix (.inl ew) lv
    exact pair_cross h₁ h₂ (letters_of_prefix ew.prefix lw) (letters_of_prefix ev.prefix lv)
      k₁ k₂ e₁ e₂ dw dv qw qv ha (by push_cast; linarith) (by push_cast; linarith) hQ
  · obtain ⟨m₁, k₁, e₁⟩ := fold_word 1 (by omega) (by omega) ew.prefix (.inl ev) lw
    obtain ⟨m₂, k₂, e₂⟩ := fold_word 2 (by omega) (by omega) ev.prefix (.inr ew) lv
    exact pair_cross h₁ h₂ (letters_of_prefix ew.prefix lw) (letters_of_prefix ev.prefix lv)
      k₁ k₂ e₁ e₂ dw dv qw qv ha (by push_cast; linarith) (by push_cast; linarith) hQ

/-- The denominator of a pair satisfies the conjecture with the constant five. -/
theorem Pair.isZaremba {q : ℤ} (h : Pair q) (n : ℕ) (hn : (n : ℤ) = q) : IsZaremba 5 n := by
  obtain ⟨t₁, t₂, w, v, -, -, lw, lv, -, -, qw, qv, -, hb⟩ := h
  rcases hb with ⟨⟨k, hk, -, rfl⟩, -, -⟩ | ⟨-, ⟨k, hk, -, rfl⟩, -⟩
  · refine isZaremba_word t₁ (k + 1) n (by omega) lw ?_
    rw [(mat_den _).1, ← hn] at qw
    exact_mod_cast qw
  · refine isZaremba_word t₂ (k + 1) n (by omega) lv ?_
    rw [(mat_den _).1, ← hn] at qv
    exact_mod_cast qv

end ZarembaTen

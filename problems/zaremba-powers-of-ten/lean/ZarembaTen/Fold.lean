import ZarembaTen.Words

set_option autoImplicit false

namespace ZarembaTen

open Mat

/-! The two ends of a word and the junctions of a fold. -/

/-- The word begins with a letter from two to four. -/
def StartA (t : List ℕ) : Prop := ∃ (k : ℕ) (s : List ℕ), 2 ≤ k ∧ k ≤ 4 ∧ t = k :: s

/-- The word begins with a one and a letter from one to three. -/
def StartB (t : List ℕ) : Prop := ∃ (c : ℕ) (s : List ℕ), 1 ≤ c ∧ c ≤ 3 ∧ t = 1 :: c :: s

/-- The word is `t` followed by a letter from two to four. -/
def EndA (t w : List ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ w = t ++ [k + 1]

/-- The word is `t` followed by a letter from one to three and a one. -/
def EndB (t w : List ℕ) : Prop := ∃ c : ℕ, 1 ≤ c ∧ c ≤ 3 ∧ w = t ++ [c, 1]

theorem letters_append {u v : List ℕ} : Letters (u ++ v) ↔ Letters u ∧ Letters v := by
  simp only [Letters, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem letters_reverse {u : List ℕ} : Letters u.reverse ↔ Letters u := by
  simp [Letters]

theorem EndA.prefix {t w : List ℕ} (h : EndA t w) : ∃ e, w = t ++ e :=
  let ⟨_, _, _, h⟩ := h; ⟨_, h⟩

theorem EndB.prefix {t w : List ℕ} (h : EndB t w) : ∃ e, w = t ++ e :=
  let ⟨_, _, _, h⟩ := h; ⟨_, h⟩

/-- The matrix of the fold of the words of `X` and `Y` with the connector `x`. -/
def fold (X : Mat) (x : ℤ) (Y : Mat) : Mat := mul (mul X (conn x)) (tr Y)

/-- A fold with a connector at least two is a word which begins as `u` and ends as the reversal
of `v`; the letters at the junction are at most five. -/
theorem fold_word (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 4) {tu u tv v : List ℕ} (hu : ∃ e, u = tu ++ e)
    (hv : EndA tv v ∨ EndB tv v) (lu : Letters u) :
    ∃ m, Letters m ∧ mat (tu ++ m ++ tv.reverse) = fold (mat u) (j + 1) (mat v) := by
  obtain ⟨e, rfl⟩ := hu
  have le := (letters_append.1 lu).2
  rcases hv with ⟨k, hk, hk', rfl⟩ | ⟨c, hc, hc', rfl⟩
  · refine ⟨e ++ [j, 1, k], letters_append.2 ⟨le, ?_⟩, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · rw [← List.append_assoc, mat_append, mat_append, mat_reverse, mat_append tv, fold,
        Mat.mul_assoc, Mat.mul_assoc]
      congr 1
      ext <;> simp only [mat, mul, tr, conn] <;> push_cast <;> ring
  · refine ⟨e ++ [j, c + 1], letters_append.2 ⟨le, ?_⟩, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · rw [← List.append_assoc, mat_append, mat_append, mat_reverse, mat_append tv, fold,
        Mat.mul_assoc, Mat.mul_assoc]
      congr 1
      ext <;> simp only [mat, mul, tr, conn] <;> push_cast <;> ring

/-- The fold of a word with itself with the connector one. -/
theorem fold_one {t w : List ℕ} (h : EndA t w ∨ EndB t w) :
    ∃ m, Letters m ∧ mat (t ++ m ++ t.reverse) = fold (mat w) 1 (mat w) := by
  rcases h with ⟨k, hk, hk', rfl⟩ | ⟨c, hc, hc', rfl⟩
  · refine ⟨[k + 2, k], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · rw [mat_append, mat_append, mat_reverse, mat_append t [k + 1], fold]
      ext <;> simp only [mat, mul, tr, conn] <;> push_cast <;> ring
  · refine ⟨[c, c + 2], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · rw [mat_append, mat_append, mat_reverse, mat_append t [c, 1], fold]
      ext <;> simp only [mat, mul, tr, conn] <;> push_cast <;> ring

/-- The entries of a fold of unimodular matrices. -/
theorem fold_entries (X Y : Mat) (x : ℤ) :
    (fold X x Y).q = x * X.q * Y.q + X.b * Y.q - X.q * Y.b ∧
    (fold X x Y).b = x * X.q * Y.a + X.b * Y.a - X.q * Y.s ∧
    (fold X x Y).a = x * X.a * Y.q + X.s * Y.q - X.a * Y.b ∧
    det (fold X x Y) = det X * det Y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [fold, mul, conn, tr, det] <;> ring

/-- A word which begins as `t` and ends as the reversal of `t'`, where `t'` begins with a letter
from two to four. -/
theorem sandwich_A {t t' : List ℕ} (m : List ℕ) (h' : StartA t') :
    ∃ r, EndA (t ++ r) (t ++ m ++ t'.reverse) := by
  obtain ⟨k, s, hk, hk', rfl⟩ := h'
  exact ⟨m ++ s.reverse, k - 1, by omega, by omega, by
    rw [Nat.sub_add_cancel (by omega)]; simp⟩

/-- The same where `t'` begins with a one and a letter from one to three. -/
theorem sandwich_B {t t' : List ℕ} (m : List ℕ) (h' : StartB t') :
    ∃ r, EndB (t ++ r) (t ++ m ++ t'.reverse) := by
  obtain ⟨c, s, hc, hc', rfl⟩ := h'
  exact ⟨m ++ s.reverse, c, hc, hc', by simp⟩

theorem StartA.append {t : List ℕ} (h : StartA t) (r : List ℕ) : StartA (t ++ r) := by
  obtain ⟨k, s, hk, hk', rfl⟩ := h
  exact ⟨k, s ++ r, hk, hk', rfl⟩

theorem StartB.append {t : List ℕ} (h : StartB t) (r : List ℕ) : StartB (t ++ r) := by
  obtain ⟨c, s, hc, hc', rfl⟩ := h
  exact ⟨c, s ++ r, hc, hc', rfl⟩

end ZarembaTen

import ZarembaTen.Statement

set_option autoImplicit false

namespace ZarembaTen

/-! Words of partial quotients, their continuant matrices and their values. -/

/-- A two by two integer matrix `[[q, b], [a, s]]`. -/
@[ext] structure Mat where
  /-- upper left -/
  q : ℤ
  /-- upper right -/
  b : ℤ
  /-- lower left -/
  a : ℤ
  /-- lower right -/
  s : ℤ

namespace Mat

/-- The product of matrices. -/
def mul (X Y : Mat) : Mat :=
  ⟨X.q * Y.q + X.b * Y.a, X.q * Y.b + X.b * Y.s, X.a * Y.q + X.s * Y.a, X.a * Y.b + X.s * Y.s⟩

/-- The transpose. -/
def tr (X : Mat) : Mat := ⟨X.q, X.a, X.b, X.s⟩

/-- The determinant. -/
def det (X : Mat) : ℤ := X.q * X.s - X.a * X.b

/-- The connector of a fold. -/
def conn (x : ℤ) : Mat := ⟨x, -1, 1, 0⟩

theorem mul_assoc (X Y Z : Mat) : mul (mul X Y) Z = mul X (mul Y Z) := by
  ext <;> simp only [mul] <;> ring

end Mat

open Mat

/-- The continuant matrix of a word: the product of the matrices `[[k, 1], [1, 0]]`. -/
def mat : List ℕ → Mat
  | [] => ⟨1, 0, 0, 1⟩
  | k :: l => ⟨k * (mat l).q + (mat l).a, k * (mat l).b + (mat l).s, (mat l).q, (mat l).b⟩

theorem mat_append (u v : List ℕ) : mat (u ++ v) = mul (mat u) (mat v) := by
  induction u with
  | nil => ext <;> simp [mat, mul]
  | cons k l ih => ext <;> simp only [List.cons_append, mat, ih, mul] <;> ring

theorem mat_reverse (u : List ℕ) : mat u.reverse = tr (mat u) := by
  induction u with
  | nil => rfl
  | cons k l ih =>
    rw [List.reverse_cons, mat_append, ih]
    ext <;> simp only [mat, mul, tr] <;> ring

/-- The denominator of the value of a word. -/
def den : List ℕ → ℕ
  | [] => 1
  | [k] => k
  | k :: l :: m => k * den (l :: m) + den m

/-- The numerator of the value of a word. -/
def num : List ℕ → ℕ
  | [] => 0
  | _ :: l => den l

theorem den_cons (k : ℕ) (l : List ℕ) : den (k :: l) = k * den l + num l := by
  cases l <;> simp [den, num]

theorem mat_den (w : List ℕ) : (mat w).q = den w ∧ (mat w).a = num w := by
  induction w with
  | nil => simp [mat, den, num]
  | cons k l ih => simp [mat, den_cons, num, ih.1, ih.2]

theorem coprime_word (w : List ℕ) : (num w).Coprime (den w) := by
  induction w with
  | nil => simp [num, den]
  | cons k l ih =>
    rw [den_cons, num, Nat.coprime_comm, add_comm]
    simpa using ih

/-- A word of positive letters whose last letter is at least two is the list of partial quotients
of its value. -/
theorem quotients_word (t : List ℕ) (e : ℕ) (he : 2 ≤ e) (ht : ∀ x ∈ t, 1 ≤ x) :
    0 < num (t ++ [e]) ∧ num (t ++ [e]) < den (t ++ [e]) ∧
      quotients (num (t ++ [e])) (den (t ++ [e])) = t ++ [e] := by
  induction t with
  | nil =>
    refine ⟨by simp [num, den], by simpa [num, den] using Nat.lt_of_succ_le he, ?_⟩
    simp [num, den, quotients, Nat.mod_one]
  | cons k l ih =>
    obtain ⟨h0, h1, h2⟩ := ih fun x hx => ht x (List.mem_cons_of_mem _ hx)
    have hk : 1 ≤ k := ht k List.mem_cons_self
    rw [List.cons_append, den_cons, num]
    set D := den (l ++ [e])
    set N := num (l ++ [e])
    have hD : 0 < D := h0.trans h1
    refine ⟨hD, by nlinarith, ?_⟩
    rw [quotients, if_neg hD.ne']
    have e1 : (k * D + N) / D = k := by
      rw [mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt h1, add_zero]
    have e2 : (k * D + N) % D = N := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    rw [e1, e2, h2]

/-- The letters of a word lie between one and five. -/
def Letters (w : List ℕ) : Prop := ∀ x ∈ w, 1 ≤ x ∧ x ≤ 5

/-- The denominator of a word with letters between one and five, the last one at least two. -/
theorem isZaremba_word (t : List ℕ) (e q : ℕ) (he : 2 ≤ e) (hw : Letters (t ++ [e]))
    (hq : den (t ++ [e]) = q) : IsZaremba 5 q := by
  obtain ⟨-, h1, h2⟩ := quotients_word t e he fun x hx => (hw x (by simp [hx])).1
  subst hq
  refine ⟨num (t ++ [e]), h1, coprime_word _, ?_⟩
  rw [h2]
  exact fun x hx => (hw x hx).2

end ZarembaTen

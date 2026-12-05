import CopositiveHierarchy.Sanity

/-!
# Duplication of a variable: from `n` to `n + 1`
-/

set_option autoImplicit false

namespace CopositiveHierarchy

open MvPolynomial Matrix

variable {n : ℕ}

/-- Square the last coordinate. -/
noncomputable def sqLast (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Function.update x (Fin.last n) (x (Fin.last n) ^ 2)

/-- Split of a polynomial into the parts even and odd in the last variable. -/
theorem exists_even_odd (f : MvPolynomial (Fin (n + 1)) ℝ) : ∃ a b : MvPolynomial (Fin (n + 1)) ℝ,
    ∀ x, eval x f = eval (sqLast x) a + x (Fin.last n) * eval (sqLast x) b := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, fun x => by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, h⟩ := hp
    obtain ⟨a', b', h'⟩ := hq
    exact ⟨a + a', b + b', fun x => by simp only [map_add, h, h']; ring⟩
  | mul_X p i hp =>
    obtain ⟨a, b, h⟩ := hp
    by_cases hi : i = Fin.last n
    · subst hi
      refine ⟨b * X (Fin.last n), a, fun x => ?_⟩
      simp only [map_mul, eval_X, h]
      rw [sqLast, Function.update_self]
      ring
    · refine ⟨a * X i, b * X i, fun x => ?_⟩
      simp only [map_mul, eval_X, h]
      rw [show sqLast x i = x i from Function.update_of_ne hi _ _]
      ring

/-- Identify the last two indices. -/
def merge (n : ℕ) : Fin (n + 2) → Fin (n + 1) := Fin.snoc id (Fin.last n)

@[simp] theorem merge_castSucc (i : Fin (n + 1)) : merge n i.castSucc = i := by
  simp [merge]

@[simp] theorem merge_last : merge n (Fin.last (n + 1)) = Fin.last n := by
  simp [merge]

/-- The point over which the last two coordinates are merged. -/
noncomputable def mergePoint (z : Fin (n + 2) → ℝ) : Fin (n + 1) → ℝ :=
  Function.update (fun i => z i.castSucc) (Fin.last n)
    (Real.sqrt (z (Fin.last n).castSucc ^ 2 + z (Fin.last (n + 1)) ^ 2))

/-- The substitution replacing the last variable by the sum of the last two squares. -/
noncomputable def duplicate : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin (n + 2)) ℝ :=
  aeval (Function.update (fun i => X i.castSucc) (Fin.last n)
    (X (Fin.last n).castSucc ^ 2 + X (Fin.last (n + 1)) ^ 2))

theorem mergePoint_last_sq (z : Fin (n + 2) → ℝ) : mergePoint z (Fin.last n) ^ 2 =
    z (Fin.last n).castSucc ^ 2 + z (Fin.last (n + 1)) ^ 2 := by
  rw [mergePoint, Function.update_self, Real.sq_sqrt (by positivity)]

theorem eval_duplicate (z : Fin (n + 2) → ℝ) (f : MvPolynomial (Fin (n + 1)) ℝ) :
    eval z (duplicate f) = eval (sqLast (mergePoint z)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [duplicate]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, eval_X]
    congr 1
    by_cases hi : i = Fin.last n
    · subst hi
      rw [sqLast, Function.update_self, mergePoint_last_sq]
      simp [duplicate]
    · rw [sqLast, Function.update_of_ne hi, mergePoint, Function.update_of_ne hi]
      simp [duplicate, Function.update_of_ne hi]

/-- Negate the last coordinate. -/
noncomputable def negLast (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Function.update x (Fin.last n) (-x (Fin.last n))

theorem sqLast_negLast (x : Fin (n + 1) → ℝ) : sqLast (negLast x) = sqLast x := by
  simp [sqLast, negLast]

/-- A sum of squares, symmetrised in the last variable, is a sum of squares after duplication. -/
theorem exists_isSumSq_duplicate {F : MvPolynomial (Fin (n + 1)) ℝ} (hF : IsSumSq F) :
    ∃ G : MvPolynomial (Fin (n + 2)) ℝ, IsSumSq G ∧ ∀ z, eval z G =
      eval (mergePoint z) F + eval (negLast (mergePoint z)) F := by
  induction hF with
  | zero => exact ⟨0, IsSumSq.zero, fun z => by simp⟩
  | sq_add f _ ih =>
    obtain ⟨G, hG, h⟩ := ih
    obtain ⟨a, b, hab⟩ := exists_even_odd f
    refine ⟨(C 2 * duplicate a ^ 2 + C 2 * ((X (Fin.last n).castSucc ^ 2 +
      X (Fin.last (n + 1)) ^ 2) * duplicate b ^ 2)) + G, ?_, fun z => ?_⟩
    · have h2 := isSumSq_C (σ := Fin (n + 2)) (zero_le_two (α := ℝ))
      exact ((h2.mul (isSumSq_sq _)).add (h2.mul
        (((isSumSq_sq _).add (isSumSq_sq _)).mul (isSumSq_sq _)))).add hG
    · simp only [map_add, map_mul, map_pow, eval_C, eval_X, eval_duplicate, h, hab,
        sqLast_negLast]
      rw [← mergePoint_last_sq]
      have : negLast (mergePoint z) (Fin.last n) = -mergePoint z (Fin.last n) := by
        simp [negLast]
      rw [this]
      ring

theorem eval_level (r : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (sqNorm n ^ r * biquadratic M) =
      (∑ i, x i ^ 2) ^ r * ∑ i, ∑ j, M i j * (x i ^ 2 * x j ^ 2) := by
  simp [sqNorm, biquadratic]

theorem sum_merge (z : Fin (n + 2) → ℝ) (φ : Fin (n + 1) → ℝ) :
    ∑ i, φ i * mergePoint z i ^ 2 = ∑ i, φ (merge n i) * z i ^ 2 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := n + 1), Fin.sum_univ_castSucc (n := n),
    mergePoint_last_sq]
  simp only [merge_castSucc, merge_last]
  have : ∀ i : Fin n, mergePoint z i.castSucc = z i.castSucc.castSucc := fun i => by
    rw [mergePoint, Function.update_of_ne (Fin.castSucc_lt_last i).ne]
  simp only [this]
  ring

theorem level_merge (r : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (z : Fin (n + 2) → ℝ) :
    eval (mergePoint z) (sqNorm (n + 1) ^ r * biquadratic M) =
      eval z (sqNorm (n + 2) ^ r * biquadratic (M.submatrix (merge n) (merge n))) := by
  rw [eval_level, eval_level]
  have h1 := sum_merge z fun _ => 1
  simp only [one_mul] at h1
  rw [h1]
  congr 1
  have h2 : ∀ i, ∑ j, M i j * (mergePoint z i ^ 2 * mergePoint z j ^ 2) =
      (∑ j, M i (merge n j) * z j ^ 2) * mergePoint z i ^ 2 := by
    intro i
    rw [← sum_merge z fun j => M i j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun i _ => h2 i,
    sum_merge z fun i => ∑ j, M i (merge n j) * z j ^ 2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [submatrix_apply]; ring

theorem level_negLast (r : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ) :
    eval (negLast x) (sqNorm (n + 1) ^ r * biquadratic M) =
      eval x (sqNorm (n + 1) ^ r * biquadratic M) := by
  have h : ∀ i, negLast x i ^ 2 = x i ^ 2 := by
    intro i
    by_cases hi : i = Fin.last n
    · subst hi; simp [negLast]
    · rw [negLast, Function.update_of_ne hi]
  simp only [eval_level, h]

/-- The substitution `x_{n+1} = 0`. -/
noncomputable def drop : MvPolynomial (Fin (n + 2)) ℝ →ₐ[ℝ] MvPolynomial (Fin (n + 1)) ℝ :=
  aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) ℝ) X 0)

theorem eval_drop (x : Fin (n + 1) → ℝ) (f : MvPolynomial (Fin (n + 2)) ℝ) :
    eval x (drop f) = eval (Fin.snoc (α := fun _ => ℝ) x 0) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [drop]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, eval_X]
    congr 1
    induction i using Fin.lastCases with
    | last => simp [drop]
    | cast i => simp [drop]

/-- Duplication of the last index keeps every level. -/
theorem submatrix_mem_iff (r : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    M.submatrix (merge n) (merge n) ∈ parrilo (n + 2) r ↔ M ∈ parrilo (n + 1) r := by
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨?_, ?_⟩
    · ext i j
      have := congrFun (congrFun hs i.castSucc) j.castSucc
      simpa using this
    · have hd : IsSumSq (drop (sqNorm (n + 2) ^ r *
          biquadratic (M.submatrix (merge n) (merge n)))) := by
        generalize sqNorm (n + 2) ^ r * biquadratic (M.submatrix (merge n) (merge n)) = F at h
        induction h with
        | zero => rw [map_zero]; exact IsSumSq.zero
        | sq_add b _ ih => rw [map_add, map_mul]; exact IsSumSq.sq_add _ ih
      convert hd using 1
      refine MvPolynomial.funext fun x => ?_
      rw [eval_drop, eval_level, eval_level]
      simp [Fin.sum_univ_castSucc (n := n + 1)]
  · rintro ⟨hs, h⟩
    refine ⟨?_, ?_⟩
    · ext i j
      exact congrFun (congrFun hs (merge n i)) (merge n j)
    · obtain ⟨G, hG, he⟩ := exists_isSumSq_duplicate h
      have : sqNorm (n + 2) ^ r * biquadratic (M.submatrix (merge n) (merge n)) =
          C (1 / 2) * G := by
        refine MvPolynomial.funext fun z => ?_
        rw [map_mul (eval z) (C (1 / 2)) G, eval_C, he, level_negLast, level_merge]
        ring
      rw [this]
      exact (isSumSq_C (by norm_num)).mul hG

/-- Strictness at a level passes from `n + 1` to `n + 2`. -/
theorem ssubset_succ {r : ℕ} (h : parrilo (n + 1) r ⊂ parrilo (n + 1) (r + 1)) :
    parrilo (n + 2) r ⊂ parrilo (n + 2) (r + 1) := by
  obtain ⟨M, h1, h2⟩ := (ssubset_iff _ _).1 h
  exact (ssubset_iff _ _).2 ⟨_, (submatrix_mem_iff _ M).2 h1,
    fun h => h2 ((submatrix_mem_iff _ M).1 h)⟩

end CopositiveHierarchy

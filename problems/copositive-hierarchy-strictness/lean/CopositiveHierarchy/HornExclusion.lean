import CopositiveHierarchy.Sanity
import CopositiveHierarchy.Closed

/-!
# `x₀^(2r) Q_H` is not a sum of squares
-/

set_option autoImplicit false

namespace CopositiveHierarchy

open MvPolynomial

/-- A polynomial vanishing on `x₀ = 0` is divisible by `X 0`. -/
theorem exists_eq_X_mul {f : MvPolynomial (Fin 5) ℝ} (h : ∀ x : Fin 5 → ℝ, x 0 = 0 → eval x f = 0) :
    ∃ g, f = X 0 * g := by
  let φ : MvPolynomial (Fin 5) ℝ →ₐ[ℝ] MvPolynomial (Fin 5) ℝ :=
    aeval (Function.update X 0 0)
  have hdec : ∀ p : MvPolynomial (Fin 5) ℝ, ∃ g, p = X 0 * g + φ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨0, by simp [φ]⟩
    | add p q hp hq =>
      obtain ⟨g, hg⟩ := hp
      obtain ⟨k, hk⟩ := hq
      refine ⟨g + k, ?_⟩
      rw [map_add]
      linear_combination hg + hk
    | mul_X p i hp =>
      obtain ⟨g, hg⟩ := hp
      rw [map_mul]
      by_cases hi : i = 0
      · subst hi
        exact ⟨p, by simp [φ]; ring⟩
      · refine ⟨g * X i, ?_⟩
        have : φ (X i) = X i := by simp [φ, Function.update_of_ne hi]
        rw [this]
        linear_combination X i * hg
  obtain ⟨g, hg⟩ := hdec f
  refine ⟨g, ?_⟩
  have : φ f = 0 := by
    refine MvPolynomial.funext fun x => ?_
    have h1 : eval x (φ f) = eval (Function.update x 0 0) f := by
      clear hg h g
      induction f using MvPolynomial.induction_on with
      | C a => simp [φ]
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, map_mul, hp]
        congr 1
        by_cases hi : i = 0
        · subst hi; simp [φ]
        · simp [φ, Function.update_of_ne hi]
    rw [h1, map_zero]
    exact h _ (Function.update_self ..)
  rw [this, add_zero] at hg
  exact hg

theorem isSumSq_of_sq_mul {G : MvPolynomial (Fin 5) ℝ} (h : IsSumSq (X 0 ^ 2 * G)) :
    IsSumSq G := by
  have key : ∀ F : MvPolynomial (Fin 5) ℝ, IsSumSq F → (∀ x : Fin 5 → ℝ, x 0 = 0 → eval x F ≤ 0) →
      ∃ F', IsSumSq F' ∧ F = X 0 ^ 2 * F' := by
    intro F hF
    induction hF with
    | zero => exact fun _ => ⟨0, IsSumSq.zero, by simp⟩
    | @sq_add a s hs ih =>
      intro hx
      have h1 : ∀ x : Fin 5 → ℝ, x 0 = 0 → eval x a = 0 := fun x hx0 => by
        have h2 := hx x hx0
        rw [map_add, map_mul] at h2
        have h3 := isSumSq_eval hs x
        nlinarith [mul_self_nonneg (eval x a)]
      obtain ⟨g, rfl⟩ := exists_eq_X_mul h1
      obtain ⟨F', hF', rfl⟩ := ih fun x hx0 => by
        have h2 := hx x hx0
        rw [map_add, map_mul] at h2
        nlinarith [mul_self_nonneg (eval x (X 0 * g))]
      exact ⟨g * g + F', IsSumSq.sq_add g hF', by ring⟩
  obtain ⟨F', hF', hE⟩ := key _ h fun x hx0 => by simp [hx0]
  have : G = F' := mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero 0)) hE
  rw [this]; exact hF'

/-- The parallelogram law for quadratic forms. -/
theorem parallelogram {n : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous 2)
    (x y : Fin n → ℝ) :
    eval (x + y) f + eval (x - y) f = 2 * eval x f + 2 * eval y f := by
  have hsplit : ∀ (k : ℕ) (m : Fin n →₀ ℕ), m.degree = k + 1 →
      ∃ i m', m = Finsupp.single i 1 + m' ∧ m'.degree = k := by
    intro k m hm
    have hne : m ≠ 0 := by
      rintro rfl; simp at hm
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.2 (by simpa using hi)
    refine ⟨i, m - Finsupp.single i 1, (add_tsub_cancel_of_le hle).symm, ?_⟩
    have := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single, hm] at this
    omega
  obtain ⟨v, rfl⟩ := exists_form hf
  simp only [form, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : m.1.degree = 1 + 1 := by
    rw [Finsupp.degree_eq_sum]
    exact (Finset.mem_finsuppAntidiag.1 m.2).1
  obtain ⟨i, m', h1, h2⟩ := hsplit 1 _ hm
  obtain ⟨j, m'', h3, h4⟩ := hsplit 0 _ h2
  have h5 : m'' = 0 := (Finsupp.degree_eq_zero_iff m'').1 h4
  have he : ∀ z : Fin n → ℝ, eval z (monomial m.1 (v m)) = v m * (z i * z j) := by
    intro z
    rw [h1, h3, h5, add_zero, eval_monomial, Finsupp.prod_add_index' (by simp) (by
      intro a b c; exact pow_add _ _ _)]
    simp
  simp only [he, Pi.add_apply, Pi.sub_apply]
  ring

theorem eval_horn_pair (i j : Fin 5) (hij : horn i j = -1) (t : ℝ) (ht : t ^ 2 = 1) :
    eval (Pi.single i 1 + Pi.single j t) (biquadratic horn) = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [horn] at hij <;>
    simp [biquadratic, Fin.sum_univ_five, horn, ht]

theorem eval_horn_single : eval (Pi.single 0 1) (biquadratic horn) = 1 := by
  simp [biquadratic, Fin.sum_univ_five, horn]

/-- The Horn form is not a sum of squares. -/
theorem not_isSumSq_horn : ¬ IsSumSq (biquadratic horn) := by
  have hQ : (biquadratic horn).IsHomogeneous (2 * 2) := by
    refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
    exact IsHomogeneous.C_mul
      (((isHomogeneous_X ℝ i).pow 2).mul ((isHomogeneous_X ℝ j).pow 2)) _
  have key : ∀ F : MvPolynomial (Fin 5) ℝ, IsSumSq F →
      (∀ x, eval x F ≤ eval x (biquadratic horn)) → eval (Pi.single 0 1) F = 0 := by
    intro F hF
    induction hF with
    | zero => simp
    | @sq_add a s hs ih =>
      intro hle
      have ha : ∀ x, eval x a ^ 2 ≤ eval x (biquadratic horn) := fun x => by
        have h := hle x
        rw [map_add, map_mul] at h
        nlinarith [isSumSq_eval hs x]
      have hh := isHomogeneous_of_sq_le hQ ha
      have hpair : ∀ i j : Fin 5, horn i j = -1 →
          eval (Pi.single i 1) a = - eval (Pi.single j 1) a := by
        intro i j hij
        have h0 : ∀ t : ℝ, t ^ 2 = 1 → eval (Pi.single i 1 + Pi.single j t) a = 0 := by
          intro t ht
          have := ha (Pi.single i 1 + Pi.single j t)
          rw [eval_horn_pair i j hij t ht] at this
          exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
        have h1 := h0 1 (by norm_num)
        have h2 := h0 (-1) (by norm_num)
        have h3 := parallelogram hh (Pi.single i 1) (Pi.single j 1)
        rw [h1, sub_eq_add_neg, ← Pi.single_neg, h2] at h3
        linarith
      have e1 := hpair 0 2 (by simp [horn])
      have e2 := hpair 2 4 (by simp [horn])
      have e3 := hpair 4 1 (by simp [horn])
      have e4 := hpair 1 3 (by simp [horn])
      have e5 := hpair 3 0 (by simp [horn])
      have e0 : eval (Pi.single 0 1) a = 0 := by linarith
      rw [map_add, map_mul, e0, ih fun x => ?_]
      · simp
      · have h := hle x
        rw [map_add, map_mul] at h
        nlinarith [mul_self_nonneg (eval x a)]
  intro h
  have := key _ h fun _ => le_rfl
  rw [eval_horn_single] at this
  exact one_ne_zero this

theorem not_isSumSq_pow_mul_horn (r : ℕ) :
    ¬ IsSumSq ((X 0 ^ 2) ^ r * biquadratic horn) := by
  induction r with
  | zero => simpa using not_isSumSq_horn
  | succ r ih =>
    intro h
    rw [pow_succ', mul_assoc] at h
    exact ih (isSumSq_of_sq_mul h)

end CopositiveHierarchy

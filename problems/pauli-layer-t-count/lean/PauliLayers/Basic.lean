import PauliLayers.Statement

/-! # The Pauli operators: products, traces, linear independence -/

set_option autoImplicit false

namespace PauliLayers

open Matrix Complex

/-- The sign character of `ZMod 2`. -/
def chi (x : ZMod 2) : ℂ := if x = 0 then 1 else -1

theorem zmod_two (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

theorem zmod_ne_zero {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  revert x
  decide

theorem chi_add (x y : ZMod 2) : chi (x + y) = chi x * chi y := by
  rcases zmod_two x with rfl | rfl <;> rcases zmod_two y with rfl | rfl <;>
    simp [chi, show (1 : ZMod 2) + 1 = 0 from by decide]

theorem chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

theorem sigma_mul_sigma (a b : ZMod 2 × ZMod 2) :
    ∃ c : ℂ, sigma a * sigma b = c • sigma (a + b) ∧ c ^ 2 = chi (a.1 * b.2 + a.2 * b.1) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two a₁ with rfl | rfl <;> rcases zmod_two a₂ with rfl | rfl <;>
    rcases zmod_two b₁ with rfl | rfl <;> rcases zmod_two b₂ with rfl | rfl
  all_goals first
    | (refine ⟨1, ?_, ?_⟩
       · ext i j
         fin_cases i <;> fin_cases j <;> simp [sigma, h2, Matrix.mul_apply]
       · simp [chi, h2])
    | (refine ⟨I, ?_, ?_⟩
       · ext i j
         fin_cases i <;> fin_cases j <;> simp [sigma, h2, Matrix.mul_apply]
       · simp [chi])
    | (refine ⟨-I, ?_, ?_⟩
       · ext i j
         fin_cases i <;> fin_cases j <;> simp [sigma, h2, Matrix.mul_apply]
       · simp [chi])

theorem sigma_zero : sigma 0 = 1 := by simp [sigma, ← Prod.mk_zero_zero]

theorem sigma_mul_self (a : ZMod 2 × ZMod 2) : sigma a * sigma a = 1 := by
  obtain ⟨a₁, a₂⟩ := a
  rcases zmod_two a₁ with rfl | rfl <;> rcases zmod_two a₂ with rfl | rfl <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sigma, Matrix.mul_apply]

theorem sigma_conjTranspose (a : ZMod 2 × ZMod 2) : (sigma a)ᴴ = sigma a := by
  obtain ⟨a₁, a₂⟩ := a
  rcases zmod_two a₁ with rfl | rfl <;> rcases zmod_two a₂ with rfl | rfl <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sigma]

theorem sigma_trace {a : ZMod 2 × ZMod 2} (ha : a ≠ 0) : ∑ i, sigma a i i = 0 := by
  obtain ⟨a₁, a₂⟩ := a
  rcases zmod_two a₁ with rfl | rfl <;> rcases zmod_two a₂ with rfl | rfl
  · exact absurd rfl ha
  all_goals simp [sigma, Fin.sum_univ_two]

variable {n : ℕ}

theorem label_add_self (p : Label n) : p + p = 0 := by
  funext j
  ext <;> exact CharTwo.add_self_eq_zero _

theorem label_add_cancel (q p : Label n) : q + p + p = q := by
  rw [add_assoc, label_add_self, add_zero]

theorem symp_comm (p q : Label n) : symp p q = symp q p := by
  unfold symp
  exact Finset.sum_congr rfl fun j _ => by ring

theorem symp_self (p : Label n) : symp p p = 0 := by
  unfold symp
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mul_comm (p j).2]
  exact CharTwo.add_self_eq_zero _

theorem symp_add_right (p q r : Label n) : symp p (q + r) = symp p q + symp p r := by
  unfold symp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring

theorem symp_add_left (p q r : Label n) : symp (p + q) r = symp p r + symp q r := by
  rw [symp_comm, symp_add_right, symp_comm r, symp_comm r]

theorem symp_zero_right (p : Label n) : symp p 0 = 0 := by simp [symp]

/-- The symplectic form as a linear functional of the second argument. -/
def sympLin (p : Label n) : Label n →ₗ[ZMod 2] ZMod 2 where
  toFun := symp p
  map_add' := symp_add_right p
  map_smul' c q := by
    rcases zmod_two c with rfl | rfl <;> simp [symp_zero_right]

theorem pauli_mul_apply (p q : Label n) (u v : Index n) :
    (pauli p * pauli q) u v = ∏ j, (sigma (p j) * sigma (q j)) (u j) (v j) := by
  simp only [pauli, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem pauli_mul (p q : Label n) :
    ∃ c : ℂ, pauli p * pauli q = c • pauli (p + q) ∧ c ^ 2 = chi (symp p q) := by
  choose f hf using fun j => sigma_mul_sigma (p j) (q j)
  refine ⟨∏ j, f j, ?_, ?_⟩
  · ext u v
    rw [pauli_mul_apply]
    simp only [(hf _).1, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, pauli,
      Matrix.of_apply, Pi.add_apply]
  · rw [← Finset.prod_pow, symp, chi_sum]
    exact Finset.prod_congr rfl fun j _ => (hf j).2

theorem pauli_zero : pauli (0 : Label n) = 1 := by
  ext u v
  simp only [pauli, Matrix.of_apply, Pi.zero_apply, sigma_zero]
  by_cases h : u = v
  · subst h
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

theorem pauli_conjTranspose (p : Label n) : (pauli p)ᴴ = pauli p := by
  ext u v
  simp only [pauli, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Matrix.conjTranspose_apply, sigma_conjTranspose]

theorem pauli_mul_self (p : Label n) : pauli p * pauli p = 1 := by
  ext u v
  rw [pauli_mul_apply, ← pauli_zero]
  simp only [pauli, Matrix.of_apply, Pi.zero_apply, sigma_mul_self, sigma_zero]

/-- Commuting Pauli operators. -/
theorem pauli_comm {p q : Label n} (h : symp p q = 0) : pauli p * pauli q = pauli q * pauli p := by
  obtain ⟨c, hc, hc2⟩ := pauli_mul p q
  have hc1 : c = 1 ∨ c = -1 := by
    rw [h] at hc2
    simp only [chi, if_true] at hc2
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (hc2.trans (one_pow 2).symm)
  have := congrArg Matrix.conjTranspose hc
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, pauli_conjTranspose,
    pauli_conjTranspose, pauli_conjTranspose] at this
  rw [this, hc]
  rcases hc1 with rfl | rfl <;> simp

/-- Anticommuting Pauli operators. -/
theorem pauli_anticomm {p q : Label n} (h : symp p q = 1) :
    ∃ s : ℤˣ, pauli p * pauli q = (((s : ℤ) : ℂ) * I) • pauli (p + q) ∧
      pauli q * pauli p = -(pauli p * pauli q) := by
  obtain ⟨c, hc, hc2⟩ := pauli_mul p q
  have hcI : c = I ∨ c = -I := by
    rw [h] at hc2
    simp only [chi, one_ne_zero, if_false] at hc2
    rw [← I_sq] at hc2
    exact sq_eq_sq_iff_eq_or_eq_neg.1 hc2
  have h' := congrArg Matrix.conjTranspose hc
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, pauli_conjTranspose,
    pauli_conjTranspose, pauli_conjTranspose] at h'
  rcases hcI with rfl | rfl
  · refine ⟨1, by simpa using hc, ?_⟩
    rw [h', hc]
    simp
  · refine ⟨-1, by simpa using hc, ?_⟩
    rw [h', hc]
    simp

theorem pauli_trace {p : Label n} (hp : p ≠ 0) : (pauli p).trace = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hp
  have : (pauli p).trace = ∏ j, ∑ x, sigma (p j) x x := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rfl
  rw [this]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (sigma_trace hj)

theorem label_add_eq_zero {p q : Label n} : p + q = 0 ↔ p = q := by
  constructor
  · intro h
    have := label_add_cancel p q
    rw [h, zero_add] at this
    exact this.symm
  · rintro rfl
    exact label_add_self p

/-- The coefficients of a combination of Pauli operators are determined by the operator. -/
theorem pauli_coeff_injective {f g : Label n → ℂ}
    (h : ∑ q, f q • pauli q = ∑ q, g q • pauli q) : f = g := by
  funext p
  have key : ∀ f : Label n → ℂ, (pauli p * ∑ q, f q • pauli q).trace = f p * (2 : ℂ) ^ n := by
    intro f
    rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single p]
    · rw [Matrix.mul_smul, pauli_mul_self, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      simp
    · intro q _ hq
      obtain ⟨c, hc, -⟩ := pauli_mul p q
      rw [Matrix.mul_smul, hc, Matrix.trace_smul, Matrix.trace_smul, pauli_trace]
      · simp
      · intro h0
        exact hq (label_add_eq_zero.1 h0).symm
    · simp
  have := key f
  rw [h, key g] at this
  exact (mul_right_cancel₀ (pow_ne_zero n two_ne_zero) this).symm

end PauliLayers

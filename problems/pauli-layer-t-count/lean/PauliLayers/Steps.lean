import PauliLayers.Lattice

/-! # Conjugation by rotations, gates and Clifford unitaries -/

set_option autoImplicit false

namespace PauliLayers

open Matrix Complex

variable {n : ℕ}

theorem sign_sq (s : ℤˣ) : ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

theorem rot_conjTranspose (a : Label n × ℤˣ) : (rot a)ᴴ = rot (a.1, -a.2) := by
  simp [rot, pauli_conjTranspose, Matrix.conjTranspose_smul]

theorem rot_eq (p : Label n) (s : ℤˣ) : rot (p, s) = (Real.cos (Real.pi / 8) : ℂ) • 1 -
    (((s : ℤ) : ℂ) * Real.sin (Real.pi / 8) * I) • pauli p := rfl

theorem conj_aux {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) (α β : ℂ) :
    (α • (1 : Matrix m m ℂ) + β • P) * Q * (α • (1 : Matrix m m ℂ) - β • P) =
      (α ^ 2) • Q + (α * β) • (P * Q - Q * P) - (β ^ 2) • (P * Q * P) := by
  simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
    smul_sub]
  module

theorem conj_rot_aux (p q : Label n) (s : ℤˣ) :
    (rot (p, s))ᴴ * pauli q * rot (p, s) =
      ((Real.cos (Real.pi / 8) : ℂ) ^ 2) • pauli q +
        ((Real.cos (Real.pi / 8) : ℂ) * (((s : ℤ) : ℂ) * Real.sin (Real.pi / 8) * I)) •
          (pauli p * pauli q - pauli q * pauli p) +
        ((Real.sin (Real.pi / 8) : ℂ) ^ 2) • (pauli p * pauli q * pauli p) := by
  have hs : (((s : ℤ) : ℂ) * Real.sin (Real.pi / 8) * I) ^ 2 =
      -(Real.sin (Real.pi / 8) : ℂ) ^ 2 := by
    linear_combination ((Real.sin (Real.pi / 8) : ℂ) ^ 2 * I ^ 2) * sign_sq s +
      ((Real.sin (Real.pi / 8) : ℂ) ^ 2) * I_sq
  have h1 : (rot (p, s))ᴴ = (Real.cos (Real.pi / 8) : ℂ) • (1 : Matrix (Index n) (Index n) ℂ) +
      (((s : ℤ) : ℂ) * Real.sin (Real.pi / 8) * I) • pauli p := by
    rw [rot_conjTranspose, rot_eq]
    simp
  rw [h1, rot_eq, conj_aux, hs, neg_smul, sub_neg_eq_add]

theorem conj_rot_comm {p q : Label n} (s : ℤˣ) (h : symp p q = 0) :
    (rot (p, s))ᴴ * pauli q * rot (p, s) = pauli q := by
  have hcs : (Real.cos (Real.pi / 8) : ℂ) ^ 2 + (Real.sin (Real.pi / 8) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi / 8)
  rw [conj_rot_aux, pauli_comm h, sub_self, smul_zero, add_zero, mul_assoc, pauli_mul_self,
    mul_one, ← add_smul, hcs, one_smul]

theorem half_sqrt_two : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
  rw [div_eq_iff (by norm_num), inv_mul_eq_div, eq_div_iff (by positivity)]
  exact Real.mul_self_sqrt (by norm_num)

theorem conj_rot_anti {p q : Label n} (s : ℤˣ) (h : symp p q = 1) :
    ∃ ε : ℤˣ, (rot (p, s))ᴴ * pauli q * rot (p, s) =
      r2⁻¹ • pauli q + (r2⁻¹ * ((ε : ℤ) : ℂ)) • pauli (q + p) := by
  have hc : (Real.cos (Real.pi / 8) : ℂ) ^ 2 - (Real.sin (Real.pi / 8) : ℂ) ^ 2 = r2⁻¹ := by
    have h1 : Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 = (Real.sqrt 2)⁻¹ := by
      rw [← Real.cos_two_mul', show 2 * (Real.pi / 8) = Real.pi / 4 by ring,
        Real.cos_pi_div_four, half_sqrt_two]
    rw [r2]
    exact_mod_cast h1
  have hs : 2 * (Real.sin (Real.pi / 8) : ℂ) * (Real.cos (Real.pi / 8) : ℂ) = r2⁻¹ := by
    have h1 : 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = (Real.sqrt 2)⁻¹ := by
      rw [← Real.sin_two_mul, show 2 * (Real.pi / 8) = Real.pi / 4 by ring,
        Real.sin_pi_div_four, half_sqrt_two]
    rw [r2]
    exact_mod_cast h1
  obtain ⟨t, h1, h2⟩ := pauli_anticomm h
  refine ⟨-(s * t), ?_⟩
  have h3 : pauli p * pauli q * pauli p = -pauli q := by
    rw [show pauli p * pauli q = -(pauli q * pauli p) by rw [h2, neg_neg], neg_mul, mul_assoc,
      pauli_mul_self, mul_one]
  rw [conj_rot_aux, h2, h3, sub_neg_eq_add, h1, add_comm p q]
  have h4 : (Real.cos (Real.pi / 8) : ℂ) * (((s : ℤ) : ℂ) * Real.sin (Real.pi / 8) * I) *
      (2 * (((t : ℤ) : ℂ) * I)) = r2⁻¹ * (((-(s * t) : ℤˣ) : ℤ) : ℂ) := by
    rw [← hs]
    simp only [Units.val_neg, Units.val_mul, Int.cast_neg, Int.cast_mul]
    linear_combination (2 * (Real.cos (Real.pi / 8) : ℂ) * (Real.sin (Real.pi / 8) : ℂ) *
      ((s : ℤ) : ℂ) * ((t : ℤ) : ℂ)) * I_sq
  rw [← h4, ← hc]
  module

/-! ### The action on residues -/

theorem res_sign (s : ℤˣ) : res (((s : ℤ) : ℤ√2)) = 1 := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

/-- The coefficients of the conjugate of `P_q` by a rotation about `P_p`. -/
theorem conj_rot_vec (a : Label n × ℤˣ) (q : Label n) :
    ∃ e : Label n → ℤ√2, (rot a)ᴴ * pauli q * rot a = vec 1 e ∧
      ∀ r, res (e r) =
        if symp a.1 q = 1 then (if q = r then 1 else 0) + (if q + a.1 = r then 1 else 0)
        else 0 := by
  obtain ⟨p, s⟩ := a
  rcases zmod_two (symp p q) with h | h
  · refine ⟨fun r => root * (Pi.single q 1 : Label n → ℤ√2) r, ?_, ?_⟩
    · rw [conj_rot_comm s h, ← vec_succ, vec_single]
    · intro r
      rw [map_mul, res_root, zero_mul, h, if_neg (by decide)]
  · obtain ⟨ε, hε⟩ := conj_rot_anti s h
    refine ⟨fun r => (Pi.single q 1 : Label n → ℤ√2) r +
      ((ε : ℤ) : ℤ√2) * (Pi.single (q + p) 1 : Label n → ℤ√2) r, ?_, ?_⟩
    · rw [hε]
      unfold vec
      simp only [map_add, map_mul, mul_add, add_smul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single q]
        · simp
        · intro b _ hb
          simp [Pi.single_eq_of_ne hb]
        · simp
      · rw [Finset.sum_eq_single (q + p)]
        · simp
        · intro b _ hb
          simp [Pi.single_eq_of_ne hb]
        · simp
    · intro r
      rw [map_add, map_mul, res_sign, one_mul, if_pos h]
      congr 1
      · by_cases hr : q = r
        · subst hr; simp
        · rw [Pi.single_eq_of_ne (Ne.symm hr), if_neg hr, map_zero]
      · by_cases hr : q + p = r
        · subst hr; simp
        · rw [Pi.single_eq_of_ne (Ne.symm hr), if_neg hr, map_zero]

theorem conj_rot_step (a : Label n × ℤˣ) (k : ℕ) (c : Label n → ℤ√2) :
    ∃ c' : Label n → ℤ√2, (rot a)ᴴ * vec k c * rot a = vec (k + 1) c' ∧
      (fun r => res (c' r)) = step a.1 fun r => res (c r) := by
  choose e he hr using fun q => conj_rot_vec a q
  refine ⟨_, conj_vec (rot a) k 1 e he c, ?_⟩
  funext r
  simp only [map_sum, map_mul, hr]
  rw [step]
  have key : ∀ q, res (c q) * (if symp a.1 q = 1 then
      (if q = r then (1 : ZMod 2) else 0) + (if q + a.1 = r then 1 else 0) else 0) =
      (if q = r then (if symp a.1 r = 1 then res (c r) else 0) else 0) +
        (if q = r + a.1 then (if symp a.1 r = 1 then res (c (r + a.1)) else 0) else 0) := by
    intro q
    have h1 : q + a.1 = r ↔ q = r + a.1 := by
      constructor
      · rintro rfl; rw [label_add_cancel]
      · rintro rfl; rw [label_add_cancel]
    simp only [h1]
    have h2 : symp a.1 (r + a.1) = symp a.1 r := by rw [symp_add_right, symp_self, add_zero]
    by_cases hq : q = r
    · subst hq
      by_cases hq' : q = q + a.1
      · rw [← hq']
        by_cases hs : symp a.1 q = 1 <;> simp [hs, mul_add]
      · by_cases hs : symp a.1 q = 1 <;> simp [hs, hq']
    · by_cases hq' : q = r + a.1
      · subst hq'
        by_cases hs : symp a.1 r = 1 <;> simp [hs, hq, h2]
      · simp [hq, hq']
  simp only [key]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ r, Finset.sum_ite_eq' Finset.univ,
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  by_cases hs : symp a.1 r = 1 <;> simp [hs]

end PauliLayers

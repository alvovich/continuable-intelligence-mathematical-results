import HarmonicCubicFour.Overlap

set_option autoImplicit false

/-!
# Products of linear inequalities

The products of two nonnegative trigonometric polynomials, averaged over the roots of unity of order
four, five and six and over complex conjugation.
-/

namespace HarmonicCubicFour

open ComplexConjugate

variable {w : ℝ} {c : ℕ → ℂ}

/-- A sequence with five entries. -/
def vec (a₂ a₃ a₄ a₅ a₆ : ℝ) (k : ℕ) : ℝ :=
  if k = 2 then a₂ else if k = 3 then a₃ else if k = 4 then a₄ else if k = 5 then a₅ else a₆

section Vec

variable (a₂ a₃ a₄ a₅ a₆ : ℝ)

@[simp] theorem vec_two : vec a₂ a₃ a₄ a₅ a₆ 2 = a₂ := rfl
@[simp] theorem vec_three : vec a₂ a₃ a₄ a₅ a₆ 3 = a₃ := rfl
@[simp] theorem vec_four : vec a₂ a₃ a₄ a₅ a₆ 4 = a₄ := rfl
@[simp] theorem vec_five : vec a₂ a₃ a₄ a₅ a₆ 5 = a₅ := rfl
@[simp] theorem vec_six : vec a₂ a₃ a₄ a₅ a₆ 6 = a₆ := rfl

end Vec

/-- The linear inequality with the constant `a₀` and the complex coefficients `α k + i β k` holds
for all rotations of `c` and of its conjugate. -/
def Row (c : ℕ → ℂ) (a₀ : ℝ) (α β : ℕ → ℝ) : Prop :=
  Nonneg a₀ (fun k => (⟨α k, β k⟩ : ℂ) * c k) ∧
    Nonneg a₀ fun k => (⟨α k, β k⟩ : ℂ) * conj (c k)

theorem Nonneg.congr {a₀ : ℝ} {A B : ℕ → ℂ} (h : Nonneg a₀ A) (hAB : ∀ k ∈ freq, B k = A k) :
    Nonneg a₀ B := by
  intro u hu
  have h1 := h u hu
  rw [trig] at h1 ⊢
  rwa [Finset.sum_congr rfl fun k hk => by rw [hAB k hk]]

theorem mem_freq {k : ℕ} (hk : k ∈ freq) : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
  simpa [freq] using hk

theorem norm_mk {p q : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) : ‖(⟨p, q⟩ : ℂ)‖ = 1 := by
  have h1 : ‖(⟨p, q⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- The inequalities at a torus in real form. -/
theorem Model.rowT (h : Model w c) (a b C p q : ℝ) (hC : 0 < C) (hab : 0 < 2 * a ^ 2 + b ^ 2)
    (hCab : ((2 * a ^ 2 + b ^ 2) / 3) ^ 3 ≤ C ^ 2) (hpq : p ^ 2 + q ^ 2 = 1) :
    Row c (C - w * (a ^ 2 * b))
      (vec (-(b * (4 * a ^ 2 - b ^ 2) / 3) * (p ^ 2 - q ^ 2))
        (-(6 / 7 * (2 / 3 * a ^ 3 + 1 / 2 * (a * b ^ 2))) * (p ^ 3 - 3 * p * q ^ 2))
        (-(a ^ 2 * b) * (p ^ 4 - 6 * p ^ 2 * q ^ 2 + q ^ 4))
        (-(a * b ^ 2) * (p ^ 5 - 10 * p ^ 3 * q ^ 2 + 5 * p * q ^ 4))
        (-b ^ 3 * (p ^ 6 - 15 * p ^ 4 * q ^ 2 + 15 * p ^ 2 * q ^ 4 - q ^ 6)))
      (vec (-(b * (4 * a ^ 2 - b ^ 2) / 3) * (2 * p * q))
        (-(6 / 7 * (2 / 3 * a ^ 3 + 1 / 2 * (a * b ^ 2))) * (3 * p ^ 2 * q - q ^ 3))
        (-(a ^ 2 * b) * (4 * p ^ 3 * q - 4 * p * q ^ 3))
        (-(a * b ^ 2) * (5 * p ^ 4 * q - 10 * p ^ 2 * q ^ 3 + q ^ 5))
        (-b ^ 3 * (6 * p ^ 5 * q - 20 * p ^ 3 * q ^ 3 + 6 * p * q ^ 5))) := by
  have hv : ‖(⟨p, q⟩ : ℂ)‖ = 1 := norm_mk hpq
  have key : ∀ d : ℕ → ℂ, Nonneg (C - w * (a ^ 2 * b)) (fun k =>
      -(kap a b k : ℂ) * (⟨p, q⟩ : ℂ) ^ k * d k) → Nonneg (C - w * (a ^ 2 * b)) _ := fun d hd =>
    hd.congr (B := fun k => (⟨vec (-(b * (4 * a ^ 2 - b ^ 2) / 3) * (p ^ 2 - q ^ 2))
        (-(6 / 7 * (2 / 3 * a ^ 3 + 1 / 2 * (a * b ^ 2))) * (p ^ 3 - 3 * p * q ^ 2))
        (-(a ^ 2 * b) * (p ^ 4 - 6 * p ^ 2 * q ^ 2 + q ^ 4))
        (-(a * b ^ 2) * (p ^ 5 - 10 * p ^ 3 * q ^ 2 + 5 * p * q ^ 4))
        (-b ^ 3 * (p ^ 6 - 15 * p ^ 4 * q ^ 2 + 15 * p ^ 2 * q ^ 4 - q ^ 6)) k,
      vec (-(b * (4 * a ^ 2 - b ^ 2) / 3) * (2 * p * q))
        (-(6 / 7 * (2 / 3 * a ^ 3 + 1 / 2 * (a * b ^ 2))) * (3 * p ^ 2 * q - q ^ 3))
        (-(a ^ 2 * b) * (4 * p ^ 3 * q - 4 * p * q ^ 3))
        (-(a * b ^ 2) * (5 * p ^ 4 * q - 10 * p ^ 2 * q ^ 3 + q ^ 5))
        (-b ^ 3 * (6 * p ^ 5 * q - 20 * p ^ 3 * q ^ 3 + 6 * p * q ^ 5)) k⟩ : ℂ) * d k)
      fun k hk => by
        congr 1
        rcases mem_freq hk with rfl | rfl | rfl | rfl | rfl <;>
          (apply Complex.ext <;>
            simp only [vec_two, vec_three, vec_four, vec_five, vec_six, kap, pow_succ, pow_zero,
              one_mul, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
              Complex.ofReal_re, Complex.ofReal_im, if_true, Nat.reduceEqDiff, if_false] <;>
            ring)
  exact ⟨key _ (h.torus hC hab hCab hv), key _ (h.conj.torus hC hab hCab hv)⟩

/-- The inequality of the permutation. -/
theorem Model.swap_le (h : Model w c) {v : ℂ} (hv : ‖v‖ = 1) : 0 ≤ w / 4 +
    (-(1 / 2 : ℝ) * (c 2 * v ^ 2) + (1 / 4 : ℝ) * (c 4 * v ^ 4) -
      (3 / 2 : ℝ) * (c 6 * v ^ 6) : ℂ).re := by
  have h1 := (h.turn hv).ov_le swapMap isom_swapMap
  rw [ov_swap] at h1
  simp only [HarmonicCubicFour.turn] at h1
  simp only [Complex.sub_re, Complex.add_re, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
  linarith

/-- The inequalities of the reflection. -/
theorem Model.refl_le (h : Model w c) {v : ℂ} (hv : ‖v‖ = 1) : 0 ≤ w / 3 -
    (4 / 9 * (c 2 * v ^ 2).re + 4 / 21 * (c 3 * v ^ 3).re - 1 / 9 * (c 4 * v ^ 4).re -
      4 / 9 * (c 5 * v ^ 5).re + 4 / 3 * (c 6 * v ^ 6).re) ∧ 0 ≤ 5 / 3 * w +
    (4 / 9 * (c 2 * v ^ 2).re + 4 / 21 * (c 3 * v ^ 3).re - 1 / 9 * (c 4 * v ^ 4).re -
      4 / 9 * (c 5 * v ^ 5).re + 4 / 3 * (c 6 * v ^ 6).re) := by
  have h1 := (h.turn hv).ov_le reflMap isom_reflMap
  have h2 := (h.turn hv).ov_le (-reflMap) isom_reflMap.neg
  rw [ov_neg, ov_refl] at h2
  rw [ov_refl] at h1
  simp only [HarmonicCubicFour.turn] at h1 h2
  constructor <;> linarith

/-- The powers of a number `p + i q`. -/
theorem pow_mk (p q : ℝ) : (⟨p, q⟩ : ℂ) ^ 2 = ⟨p ^ 2 - q ^ 2, 2 * p * q⟩ ∧
    (⟨p, q⟩ : ℂ) ^ 3 = ⟨p ^ 3 - 3 * p * q ^ 2, 3 * p ^ 2 * q - q ^ 3⟩ ∧
    (⟨p, q⟩ : ℂ) ^ 4 = ⟨p ^ 4 - 6 * p ^ 2 * q ^ 2 + q ^ 4, 4 * p ^ 3 * q - 4 * p * q ^ 3⟩ ∧
    (⟨p, q⟩ : ℂ) ^ 5 = ⟨p ^ 5 - 10 * p ^ 3 * q ^ 2 + 5 * p * q ^ 4,
      5 * p ^ 4 * q - 10 * p ^ 2 * q ^ 3 + q ^ 5⟩ ∧
    (⟨p, q⟩ : ℂ) ^ 6 = ⟨p ^ 6 - 15 * p ^ 4 * q ^ 2 + 15 * p ^ 2 * q ^ 4 - q ^ 6,
      6 * p ^ 5 * q - 20 * p ^ 3 * q ^ 3 + 6 * p * q ^ 5⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply Complex.ext <;>
      simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im] <;> ring)

/-- The permutation in real form. -/
theorem Model.rowS (h : Model w c) (p q : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) : Row c (w / 4)
    (vec (1 / 2 * (p ^ 2 - q ^ 2)) 0 (1 / 4 * (p ^ 4 - 6 * p ^ 2 * q ^ 2 + q ^ 4)) 0
      (3 / 2 * (p ^ 6 - 15 * p ^ 4 * q ^ 2 + 15 * p ^ 2 * q ^ 4 - q ^ 6)))
    (vec (1 / 2 * (2 * p * q)) 0 (1 / 4 * (4 * p ^ 3 * q - 4 * p * q ^ 3)) 0
      (3 / 2 * (6 * p ^ 5 * q - 20 * p ^ 3 * q ^ 3 + 6 * p * q ^ 5))) := by
  obtain ⟨e2, -, e4, -, e6⟩ := pow_mk p q
  have key : ∀ d : ℕ → ℂ, Model w d → Nonneg (w / 4) fun k =>
      (⟨vec (1 / 2 * (p ^ 2 - q ^ 2)) 0 (1 / 4 * (p ^ 4 - 6 * p ^ 2 * q ^ 2 + q ^ 4)) 0
        (3 / 2 * (p ^ 6 - 15 * p ^ 4 * q ^ 2 + 15 * p ^ 2 * q ^ 4 - q ^ 6)) k,
      vec (1 / 2 * (2 * p * q)) 0 (1 / 4 * (4 * p ^ 3 * q - 4 * p * q ^ 3)) 0
        (3 / 2 * (6 * p ^ 5 * q - 20 * p ^ 3 * q ^ 3 + 6 * p * q ^ 5)) k⟩ : ℂ) * d k := by
    intro d hd u hu
    have hv : ‖Complex.I * (⟨p, q⟩ * u)‖ = 1 := by
      rw [norm_mul, norm_mul, Complex.norm_I, norm_mk hpq, hu, one_mul, one_mul]
    have h1 := hd.swap_le hv
    rw [trig, sum_freq]
    refine le_of_le_of_eq h1 ?_
    congr 2
    have i2 : (Complex.I * (⟨p, q⟩ * u)) ^ 2 = -((⟨p, q⟩ : ℂ) ^ 2 * u ^ 2) := by
      rw [mul_pow, mul_pow, Complex.I_sq]
      ring
    have i4 : (Complex.I * (⟨p, q⟩ * u)) ^ 4 = (⟨p, q⟩ : ℂ) ^ 4 * u ^ 4 := by
      rw [mul_pow, mul_pow, Complex.I_pow_four, one_mul]
    have i6 : (Complex.I * (⟨p, q⟩ * u)) ^ 6 = -((⟨p, q⟩ : ℂ) ^ 6 * u ^ 6) := by
      have : Complex.I ^ 6 = -1 := by
        rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, Complex.I_pow_four, Complex.I_sq, one_mul]
      rw [mul_pow, mul_pow, this]
      ring
    rw [i2, i4, i6, e2, e4, e6]
    simp only [vec_two, vec_three, vec_four, vec_five, vec_six]
    have f2 : ∀ t x y : ℝ, (⟨t * x, t * y⟩ : ℂ) = (t : ℂ) * ⟨x, y⟩ := fun t x y => by
      apply Complex.ext <;> simp
    have f0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    rw [f2, f2, f2, f0]
    push_cast
    ring
  exact ⟨key _ h, key _ h.conj⟩

/-- The permutation turned by 45 degrees in real form. -/
theorem Model.rowSt (h : Model w c) (p q : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) : Row c (w / 4)
    (vec (1 / 2 * (2 * p * q)) 0 (-1 / 4 * (p ^ 4 - 6 * p ^ 2 * q ^ 2 + q ^ 4)) 0
      (-3 / 2 * (6 * p ^ 5 * q - 20 * p ^ 3 * q ^ 3 + 6 * p * q ^ 5)))
    (vec (-1 / 2 * (p ^ 2 - q ^ 2)) 0 (-1 / 4 * (4 * p ^ 3 * q - 4 * p * q ^ 3)) 0
      (3 / 2 * (p ^ 6 - 15 * p ^ 4 * q ^ 2 + 15 * p ^ 2 * q ^ 4 - q ^ 6))) := by
  obtain ⟨e2, -, e4, -, e6⟩ := pow_mk p q
  obtain ⟨g, hg⟩ : ∃ g : ℂ, g ^ 2 = Complex.I := by
    obtain ⟨g, hg⟩ := IsAlgClosed.exists_pow_nat_eq Complex.I (n := 2) two_pos
    exact ⟨g, hg⟩
  have hgn : ‖g‖ = 1 := by
    have h1 : ‖g‖ ^ 2 = 1 := by rw [← norm_pow, hg, Complex.norm_I]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have key : ∀ d : ℕ → ℂ, Model w d → Nonneg (w / 4) fun k =>
      (⟨vec (1 / 2 * (2 * p * q)) 0 (-1 / 4 * (p ^ 4 - 6 * p ^ 2 * q ^ 2 + q ^ 4)) 0
        (-3 / 2 * (6 * p ^ 5 * q - 20 * p ^ 3 * q ^ 3 + 6 * p * q ^ 5)) k,
      vec (-1 / 2 * (p ^ 2 - q ^ 2)) 0 (-1 / 4 * (4 * p ^ 3 * q - 4 * p * q ^ 3)) 0
        (3 / 2 * (p ^ 6 - 15 * p ^ 4 * q ^ 2 + 15 * p ^ 2 * q ^ 4 - q ^ 6)) k⟩ : ℂ) * d k := by
    intro d hd u hu
    have hv : ‖g * (⟨p, q⟩ * u)‖ = 1 := by
      rw [norm_mul, norm_mul, hgn, norm_mk hpq, hu, one_mul, one_mul]
    have h1 := hd.swap_le hv
    rw [trig, sum_freq]
    refine le_of_le_of_eq h1 ?_
    congr 2
    have i2 : (g * (⟨p, q⟩ * u)) ^ 2 = Complex.I * ((⟨p, q⟩ : ℂ) ^ 2 * u ^ 2) := by
      rw [mul_pow, mul_pow, hg]
    have i4 : (g * (⟨p, q⟩ * u)) ^ 4 = -((⟨p, q⟩ : ℂ) ^ 4 * u ^ 4) := by
      have : g ^ 4 = -1 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hg, Complex.I_sq]
      rw [mul_pow, mul_pow, this]
      ring
    have i6 : (g * (⟨p, q⟩ * u)) ^ 6 = -(Complex.I * ((⟨p, q⟩ : ℂ) ^ 6 * u ^ 6)) := by
      have : g ^ 6 = -Complex.I := by
        rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hg, Complex.I_pow_three]
      rw [mul_pow, mul_pow, this]
      ring
    rw [i2, i4, i6, e2, e4, e6]
    simp only [vec_two, vec_three, vec_four, vec_five, vec_six]
    have f2 : ∀ x y : ℝ, (⟨1 / 2 * x, -1 / 2 * y⟩ : ℂ) =
        -((1 / 2 : ℝ) : ℂ) * (Complex.I * ⟨y, x⟩) := fun x y => by
      apply Complex.ext <;> simp
      ring
    have f4 : ∀ x y : ℝ, (⟨-1 / 4 * x, -1 / 4 * y⟩ : ℂ) = -((1 / 4 : ℝ) : ℂ) * ⟨x, y⟩ :=
      fun x y => by
        apply Complex.ext <;> simp <;> ring
    have f6 : ∀ x y : ℝ, (⟨-3 / 2 * x, 3 / 2 * y⟩ : ℂ) =
        ((3 / 2 : ℝ) : ℂ) * (Complex.I * ⟨y, x⟩) := fun x y => by
      apply Complex.ext <;> simp
      ring
    have f0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    rw [f2, f4, f6, f0]
    push_cast
    ring
  exact ⟨key _ h, key _ h.conj⟩

/-- The reflection in real form, with both signs. -/
theorem Model.rowR (h : Model w c) (p q : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) (a₀ t : ℝ)
    (ht : a₀ = w / 3 ∧ t = -1 ∨ a₀ = 5 / 3 * w ∧ t = 1) : Row c a₀
    (vec (t * (4 / 9) * (p ^ 2 - q ^ 2)) (t * (4 / 21) * (p ^ 3 - 3 * p * q ^ 2))
      (-t * (1 / 9) * (p ^ 4 - 6 * p ^ 2 * q ^ 2 + q ^ 4))
      (-t * (4 / 9) * (p ^ 5 - 10 * p ^ 3 * q ^ 2 + 5 * p * q ^ 4))
      (t * (4 / 3) * (p ^ 6 - 15 * p ^ 4 * q ^ 2 + 15 * p ^ 2 * q ^ 4 - q ^ 6)))
    (vec (t * (4 / 9) * (2 * p * q)) (t * (4 / 21) * (3 * p ^ 2 * q - q ^ 3))
      (-t * (1 / 9) * (4 * p ^ 3 * q - 4 * p * q ^ 3))
      (-t * (4 / 9) * (5 * p ^ 4 * q - 10 * p ^ 2 * q ^ 3 + q ^ 5))
      (t * (4 / 3) * (6 * p ^ 5 * q - 20 * p ^ 3 * q ^ 3 + 6 * p * q ^ 5))) := by
  obtain ⟨e2, e3, e4, e5, e6⟩ := pow_mk p q
  have key : ∀ d : ℕ → ℂ, Model w d → Nonneg a₀ fun k =>
      (⟨vec (t * (4 / 9) * (p ^ 2 - q ^ 2)) (t * (4 / 21) * (p ^ 3 - 3 * p * q ^ 2))
        (-t * (1 / 9) * (p ^ 4 - 6 * p ^ 2 * q ^ 2 + q ^ 4))
        (-t * (4 / 9) * (p ^ 5 - 10 * p ^ 3 * q ^ 2 + 5 * p * q ^ 4))
        (t * (4 / 3) * (p ^ 6 - 15 * p ^ 4 * q ^ 2 + 15 * p ^ 2 * q ^ 4 - q ^ 6)) k,
      vec (t * (4 / 9) * (2 * p * q)) (t * (4 / 21) * (3 * p ^ 2 * q - q ^ 3))
        (-t * (1 / 9) * (4 * p ^ 3 * q - 4 * p * q ^ 3))
        (-t * (4 / 9) * (5 * p ^ 4 * q - 10 * p ^ 2 * q ^ 3 + q ^ 5))
        (t * (4 / 3) * (6 * p ^ 5 * q - 20 * p ^ 3 * q ^ 3 + 6 * p * q ^ 5)) k⟩ : ℂ) * d k := by
    intro d hd u hu
    have hv : ‖(⟨p, q⟩ : ℂ) * u‖ = 1 := by rw [norm_mul, norm_mk hpq, hu, one_mul]
    have h1 := hd.refl_le hv
    simp only [mul_pow, e2, e3, e4, e5, e6] at h1
    rw [trig, sum_freq]
    simp only [vec_two, vec_three, vec_four, vec_five, vec_six]
    have f3 : ∀ (s x y : ℝ) (D U : ℂ), ((⟨s * x, s * y⟩ : ℂ) * D * U).re =
        s * ((⟨x, y⟩ : ℂ) * (D * U)).re := fun s x y D U => by
      have f2 : (⟨s * x, s * y⟩ : ℂ) = (s : ℂ) * ⟨x, y⟩ := by
        apply Complex.ext <;> simp
      rw [f2, mul_assoc, mul_assoc, Complex.re_ofReal_mul]
    simp only [Complex.add_re, f3]
    have g1 : ∀ k : ℕ, ∀ x : ℂ, (d k * (x * u ^ k)).re = (x * (d k * u ^ k)).re := fun k x => by
      rw [mul_left_comm]
    simp only [g1] at h1
    rcases ht with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]
      linarith [h1.1]
    · rw [h2, h3]
      linarith [h1.2]
  exact ⟨key _ h, key _ h.conj⟩

/-- The bound for one coefficient. -/
theorem rowC {θ : ℝ} (hθ : ‖c 5‖ ≤ θ) (p q : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) :
    Row c θ (vec 0 0 0 (-p) 0) (vec 0 0 0 (-q) 0) := by
  have key : ∀ d : ℕ → ℂ, ‖d 5‖ ≤ θ → Nonneg θ fun k =>
      (⟨vec 0 0 0 (-p) 0 k, vec 0 0 0 (-q) 0 k⟩ : ℂ) * d k := by
    intro d hd u hu
    rw [trig, sum_freq]
    simp only [vec_two, vec_three, vec_four, vec_five, vec_six]
    have f0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    have f5 : (⟨-p, -q⟩ : ℂ) = -⟨p, q⟩ := rfl
    rw [f0, f5]
    have h1 : ‖-(⟨p, q⟩ : ℂ) * d 5 * u ^ 5‖ ≤ θ := by
      rw [norm_mul, norm_mul, norm_neg, norm_mk hpq, norm_pow, hu, one_pow, one_mul, mul_one]
      exact hd
    have h2 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans h1)
    simp only [zero_mul, zero_add, add_zero]
    linarith
  refine ⟨key _ hθ, key _ ?_⟩
  rw [RCLike.norm_conj]
  exact hθ

/-- The average of one row. -/
theorem Row.mean {f : ℕ} (hf : 0 < f) {a₀ : ℝ} {α β : ℕ → ℝ} (hR : Row c a₀ α β) :
    0 ≤ a₀ + ∑ k ∈ freq, if f ∣ k then ((⟨α k, β k⟩ : ℂ) * c k).re else 0 := by
  have h1 : Nonneg 1 fun _ => 0 := fun u _ => by simp [trig]
  have h := average_nonneg hf h1 hR.1
  simpa using h

theorem mean_four {a₀ r : ℝ} {α β : ℕ → ℝ} (hR : Row c a₀ α β) (hc : c 4 = r) :
    0 ≤ a₀ + r * α 4 := by
  have h := hR.mean (f := 4) (by norm_num)
  simp (decide := true) [sum_freq, hc] at h
  linarith

theorem mean_five {a₀ r : ℝ} {α β : ℕ → ℝ} (hR : Row c a₀ α β) (hc : c 5 = r) :
    0 ≤ a₀ + r * α 5 := by
  have h := hR.mean (f := 5) (by norm_num)
  simp (decide := true) [sum_freq, hc] at h
  linarith

theorem mean_six {a₀ r : ℝ} {α β : ℕ → ℝ} (hR : Row c a₀ α β) (hc : c 6 = r) :
    0 ≤ a₀ + r * α 6 := by
  have h := hR.mean (f := 6) (by norm_num)
  simp (decide := true) [sum_freq, hc] at h
  linarith

/-- Products averaged over the roots of unity of order five. -/
theorem avg_five {a₀ b₀ r : ℝ} {α β γ δ : ℕ → ℝ} (hR : Row c a₀ α β) (hS : Row c b₀ γ δ)
    (hc : c 5 = r) : 0 ≤ (a₀ + r * α 5) * (b₀ + r * γ 5) + 1 / 2 * (
      (α 2 * γ 3 - β 2 * δ 3 + (α 3 * γ 2 - β 3 * δ 2)) *
        ((c 2).re * (c 3).re - (c 2).im * (c 3).im) +
      (α 4 * γ 6 - β 4 * δ 6 + (α 6 * γ 4 - β 6 * δ 4)) *
        ((c 4).re * (c 6).re - (c 4).im * (c 6).im) +
      (α 2 * γ 2 + β 2 * δ 2) * ((c 2).re ^ 2 + (c 2).im ^ 2) +
      (α 3 * γ 3 + β 3 * δ 3) * ((c 3).re ^ 2 + (c 3).im ^ 2) +
      (α 4 * γ 4 + β 4 * δ 4) * ((c 4).re ^ 2 + (c 4).im ^ 2) +
      (α 6 * γ 6 + β 6 * δ 6) * ((c 6).re ^ 2 + (c 6).im ^ 2)) := by
  have h := average_nonneg (f := 5) (by norm_num) hR.1 hS.1
  have h' := average_nonneg (f := 5) (by norm_num) hR.2 hS.2
  simp (decide := true) [sum_freq, hc] at h h'
  linarith

/-- Products averaged over the roots of unity of order six. -/
theorem avg_six {a₀ b₀ r : ℝ} {α β γ δ : ℕ → ℝ} (hR : Row c a₀ α β) (hS : Row c b₀ γ δ)
    (hc : c 6 = r) : 0 ≤ (a₀ + r * α 6) * (b₀ + r * γ 6) + 1 / 2 * (
      (α 2 * γ 4 - β 2 * δ 4 + (α 4 * γ 2 - β 4 * δ 2)) *
        ((c 2).re * (c 4).re - (c 2).im * (c 4).im) +
      (α 3 * γ 3 - β 3 * δ 3) * ((c 3).re ^ 2 - (c 3).im ^ 2) +
      (α 2 * γ 2 + β 2 * δ 2) * ((c 2).re ^ 2 + (c 2).im ^ 2) +
      (α 3 * γ 3 + β 3 * δ 3) * ((c 3).re ^ 2 + (c 3).im ^ 2) +
      (α 4 * γ 4 + β 4 * δ 4) * ((c 4).re ^ 2 + (c 4).im ^ 2) +
      (α 5 * γ 5 + β 5 * δ 5) * ((c 5).re ^ 2 + (c 5).im ^ 2)) := by
  have h := average_nonneg (f := 6) (by norm_num) hR.1 hS.1
  have h' := average_nonneg (f := 6) (by norm_num) hR.2 hS.2
  simp (decide := true) [sum_freq, hc] at h h'
  linarith

/-- Products averaged over the roots of unity of order four. -/
theorem avg_four {a₀ b₀ r : ℝ} {α β γ δ : ℕ → ℝ} (hR : Row c a₀ α β) (hS : Row c b₀ γ δ)
    (hc : c 4 = r) : 0 ≤ (a₀ + r * α 4) * (b₀ + r * γ 4) + 1 / 2 * (
      (α 2 * γ 2 - β 2 * δ 2) * ((c 2).re ^ 2 - (c 2).im ^ 2) +
      (α 6 * γ 6 - β 6 * δ 6) * ((c 6).re ^ 2 - (c 6).im ^ 2) +
      (α 2 * γ 6 - β 2 * δ 6 + (α 6 * γ 2 - β 6 * δ 2)) *
        ((c 2).re * (c 6).re - (c 2).im * (c 6).im) +
      (α 3 * γ 5 - β 3 * δ 5 + (α 5 * γ 3 - β 5 * δ 3)) *
        ((c 3).re * (c 5).re - (c 3).im * (c 5).im) +
      (α 2 * γ 6 + β 2 * δ 6 + (α 6 * γ 2 + β 6 * δ 2)) *
        ((c 2).re * (c 6).re + (c 2).im * (c 6).im) +
      (α 2 * γ 2 + β 2 * δ 2) * ((c 2).re ^ 2 + (c 2).im ^ 2) +
      (α 3 * γ 3 + β 3 * δ 3) * ((c 3).re ^ 2 + (c 3).im ^ 2) +
      (α 5 * γ 5 + β 5 * δ 5) * ((c 5).re ^ 2 + (c 5).im ^ 2) +
      (α 6 * γ 6 + β 6 * δ 6) * ((c 6).re ^ 2 + (c 6).im ^ 2)) := by
  have h := average_nonneg (f := 4) (by norm_num) hR.1 hS.1
  have h' := average_nonneg (f := 4) (by norm_num) hR.2 hS.2
  simp (decide := true) [sum_freq, hc] at h h'
  linarith

end HarmonicCubicFour

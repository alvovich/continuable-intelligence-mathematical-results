import CyclicSignPPT.Statement

/-! # Separable matrices and the twirl of a product vector -/

set_option autoImplicit false

namespace CyclicSignPPT

open Matrix

/-- The matrices on the tensor product of two spaces. -/
abbrev BMat := Matrix (ZMod 4 × ZMod 4) (ZMod 4 × ZMod 4) ℂ

/-- The projection on a product vector. -/
def prodMat (v w : ZMod 4 → ℂ) : BMat :=
  Matrix.of fun x y => v x.1 * w x.2 * star (v y.1 * w y.2)

/-- Separable matrices. -/
def Sep (M : BMat) : Prop :=
  ∃ (n : ℕ) (v w : Fin n → ZMod 4 → ℂ), M = ∑ r, prodMat (v r) (w r)

theorem Sep.breaking {Φ : Mat →ₗ[ℂ] Mat} (h : Sep (choi Φ)) : EntanglementBreaking Φ := by
  obtain ⟨n, v, w, h⟩ := h
  refine ⟨n, v, w, fun i k j l => ?_⟩
  rw [h, Matrix.sum_apply]
  rfl

theorem sep_prod (v w : ZMod 4 → ℂ) : Sep (prodMat v w) :=
  ⟨1, fun _ => v, fun _ => w, by simp⟩

theorem sep_zero : Sep 0 := ⟨0, fun _ => 0, fun _ => 0, by simp⟩

theorem Sep.add {M N : BMat} (hM : Sep M) (hN : Sep N) : Sep (M + N) := by
  obtain ⟨m, v, w, rfl⟩ := hM
  obtain ⟨n, v', w', rfl⟩ := hN
  refine ⟨m + n, Fin.append v v', Fin.append w w', ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem sep_sum {ι : Type*} (s : Finset ι) (M : ι → BMat) (h : ∀ i, Sep (M i)) :
    Sep (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact sep_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem Sep.smul {M : BMat} (hM : Sep M) {t : ℝ} (ht : 0 ≤ t) : Sep ((t : ℂ) • M) := by
  obtain ⟨n, v, w, rfl⟩ := hM
  refine ⟨n, fun r i => (Real.sqrt t : ℂ) * v r i, w, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ext x y
  have h : ((Real.sqrt t : ℝ) : ℂ) * (Real.sqrt t : ℝ) = (t : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  simp only [prodMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  rw [← h]
  ring

/-- The matrix with the entries of a triple of vectors. -/
def tri (a b c : ZMod 4 → ℂ) : BMat :=
  Matrix.of fun x y =>
    if x.1 = y.1 ∧ x.2 = y.2 then a (x.2 - x.1)
    else if x.1 = x.2 ∧ y.1 = y.2 then b (x.1 - y.1)
    else if x.1 = y.2 ∧ x.2 = y.1 then c (x.1 - y.1) else 0

/-- The sum of the products of four signs over all signs. -/
theorem sum_signs : ∀ i k j l : ZMod 4,
    ∑ ε : ZMod 4 → ℤˣ, ((ε i * ε k * (ε j * ε l) : ℤˣ) : ℤ) =
      if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ k = j) then 16 else 0 := by
  decide +kernel

/-- The sums of the squared moduli. -/
def twA (v w : ZMod 4 → ℂ) (m : ZMod 4) : ℂ :=
  ∑ s, v s * star (v s) * (w (s + m) * star (w (s + m)))

/-- The correlation of a vector. -/
def corr (f : ZMod 4 → ℂ) (m : ZMod 4) : ℂ := ∑ s, f (s + m) * star (f s)

/-- The product vector after a sign change and a shift. -/
def moved (ε : ZMod 4 → ℤˣ) (s : ZMod 4) (v : ZMod 4 → ℂ) (i : ZMod 4) : ℂ :=
  ((ε i : ℤ) : ℂ) * v (i - s)

theorem twirl (v w : ZMod 4 → ℂ) :
    ∑ ε : ZMod 4 → ℤˣ, ∑ s, prodMat (moved ε s v) (moved ε s w) =
      (16 : ℂ) • tri (twA v w) (corr fun i => v i * w i) (corr fun i => v i * star (w i)) := by
  ext x y
  obtain ⟨i, k⟩ := x
  obtain ⟨j, l⟩ := y
  have h1 : (∑ ε : ZMod 4 → ℤˣ, ∑ s, prodMat (moved ε s v) (moved ε s w)) (i, k) (j, l) =
      (∑ ε : ZMod 4 → ℤˣ, (((ε i * ε k * (ε j * ε l) : ℤˣ) : ℤ) : ℂ)) *
        ∑ s, v (i - s) * w (k - s) * star (v (j - s) * w (l - s)) := by
    rw [Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [prodMat, moved, Matrix.of_apply, star_mul', Complex.star_def, map_intCast,
      Units.val_mul, Int.cast_mul]
    ring
  rw [h1, ← Int.cast_sum, sum_signs, Matrix.smul_apply, smul_eq_mul, tri, Matrix.of_apply]
  have hsub : ∀ (g : ZMod 4 → ℂ) (t : ZMod 4), ∑ s, g s = ∑ s, g (t - s) := fun g t =>
    (Equiv.sum_comp (Equiv.subLeft t) g).symm
  by_cases h2 : i = j ∧ k = l
  · obtain ⟨rfl, rfl⟩ := h2
    rw [if_pos (Or.inl ⟨rfl, rfl⟩), if_pos ⟨rfl, rfl⟩, twA, hsub _ i]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sub_sub_cancel, show k - (i - s) = s + (k - i) by ring, star_mul']
    ring
  · rw [if_neg (by simpa using h2 : ¬ ((i, k).1 = (j, l).1 ∧ (i, k).2 = (j, l).2))]
    by_cases h3 : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h3
      rw [if_pos (Or.inr (Or.inl ⟨rfl, rfl⟩)), if_pos ⟨rfl, rfl⟩, corr, hsub _ j]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [sub_sub_cancel, show i - (j - s) = s + (i - j) by ring]
    · rw [if_neg (by simpa using h3 : ¬ ((i, k).1 = (i, k).2 ∧ (j, l).1 = (j, l).2))]
      by_cases h4 : i = l ∧ k = j
      · obtain ⟨rfl, rfl⟩ := h4
        rw [if_pos (Or.inr (Or.inr ⟨rfl, rfl⟩)), if_pos ⟨rfl, rfl⟩, corr, hsub _ k]
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [sub_sub_cancel, show i - (k - s) = s + (i - k) by ring]
        simp only [star_mul', star_star]
        ring
      · rw [if_neg (by tauto), if_neg (by simpa using h4 :
          ¬ ((i, k).1 = (j, l).2 ∧ (i, k).2 = (j, l).1))]
        simp

/-- **The twirl of a product vector is separable.** -/
theorem sep_twirl (v w : ZMod 4 → ℂ) :
    Sep (tri (twA v w) (corr fun i => v i * w i) (corr fun i => v i * star (w i))) := by
  have h1 : Sep ((16 : ℂ) • tri (twA v w) (corr fun i => v i * w i)
      (corr fun i => v i * star (w i))) := by
    rw [← twirl]
    exact sep_sum _ _ fun ε => sep_sum _ _ fun s => sep_prod _ _
  have h2 := h1.smul (t := 1 / 16) (by norm_num)
  rw [smul_smul] at h2
  norm_num at h2
  exact h2

/-! ### Four coordinates -/

theorem sum_four (f : ZMod 4 → ℂ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

theorem forall_four {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ m, P m := by
  intro m
  fin_cases m <;> assumption

/-- A vector from its four coordinates. -/
def four (x0 x1 x2 x3 : ℂ) : ZMod 4 → ℂ := (![x0, x1, x2, x3] : Fin 4 → ℂ)

@[simp] theorem four_zero (x0 x1 x2 x3 : ℂ) : four x0 x1 x2 x3 0 = x0 := rfl

@[simp] theorem four_one (x0 x1 x2 x3 : ℂ) : four x0 x1 x2 x3 1 = x1 := rfl

@[simp] theorem four_two (x0 x1 x2 x3 : ℂ) : four x0 x1 x2 x3 2 = x2 := rfl

@[simp] theorem four_three (x0 x1 x2 x3 : ℂ) : four x0 x1 x2 x3 3 = x3 := rfl

theorem twA_zero (v w : ZMod 4 → ℂ) : twA v w 0 = v 0 * star (v 0) * (w 0 * star (w 0)) +
    v 1 * star (v 1) * (w 1 * star (w 1)) + v 2 * star (v 2) * (w 2 * star (w 2)) +
    v 3 * star (v 3) * (w 3 * star (w 3)) := by
  rw [twA, sum_four]
  rfl

theorem twA_one (v w : ZMod 4 → ℂ) : twA v w 1 = v 0 * star (v 0) * (w 1 * star (w 1)) +
    v 1 * star (v 1) * (w 2 * star (w 2)) + v 2 * star (v 2) * (w 3 * star (w 3)) +
    v 3 * star (v 3) * (w 0 * star (w 0)) := by
  rw [twA, sum_four]
  rfl

theorem twA_two (v w : ZMod 4 → ℂ) : twA v w 2 = v 0 * star (v 0) * (w 2 * star (w 2)) +
    v 1 * star (v 1) * (w 3 * star (w 3)) + v 2 * star (v 2) * (w 0 * star (w 0)) +
    v 3 * star (v 3) * (w 1 * star (w 1)) := by
  rw [twA, sum_four]
  rfl

theorem twA_three (v w : ZMod 4 → ℂ) : twA v w 3 = v 0 * star (v 0) * (w 3 * star (w 3)) +
    v 1 * star (v 1) * (w 0 * star (w 0)) + v 2 * star (v 2) * (w 1 * star (w 1)) +
    v 3 * star (v 3) * (w 2 * star (w 2)) := by
  rw [twA, sum_four]
  rfl

theorem corr_one (f : ZMod 4 → ℂ) : corr f 1 = f 1 * star (f 0) + f 2 * star (f 1) +
    f 3 * star (f 2) + f 0 * star (f 3) := by
  rw [corr, sum_four]
  rfl

theorem corr_two (f : ZMod 4 → ℂ) : corr f 2 = f 2 * star (f 0) + f 3 * star (f 1) +
    f 0 * star (f 2) + f 1 * star (f 3) := by
  rw [corr, sum_four]
  rfl

theorem corr_three (f : ZMod 4 → ℂ) : corr f 3 = star (corr f 1) := by
  rw [corr_one, corr, sum_four]
  change f 3 * star (f 0) + f 0 * star (f 1) + f 1 * star (f 2) + f 2 * star (f 3) = _
  simp only [star_add, star_mul', star_star]
  ring

/-- The coordinates at zero of the second and the third vector play no role. -/
theorem tri_congr {a b c a' b' c' : ZMod 4 → ℂ} (ha : ∀ m, a m = a' m)
    (hb : ∀ m, m ≠ 0 → b m = b' m) (hc : ∀ m, m ≠ 0 → c m = c' m) :
    tri a b c = tri a' b' c' := by
  ext x y
  simp only [tri, Matrix.of_apply, ha]
  split_ifs with h1 h2 h3
  · rfl
  · exact hb _ fun h => h1 ⟨sub_eq_zero.1 h, by rw [← h2.1, ← h2.2, sub_eq_zero.1 h]⟩
  · exact hc _ fun h => h1 ⟨sub_eq_zero.1 h, by rw [h3.2, ← h3.1, sub_eq_zero.1 h]⟩
  · rfl

end CyclicSignPPT

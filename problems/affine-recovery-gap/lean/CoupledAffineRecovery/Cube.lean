import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace CoupledAffineRecovery

abbrev Sign (n : ℕ) := Fin n → Bool
abbrev Cube (n : ℕ) := Sign n → ℝ
abbrev Target (n : ℕ) := Fin n → ℝ

noncomputable def l1 {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, |x i|

def B {ι : Type*} (x : ι → ℝ) : Prop := ∀ s, |x s| ≤ 1

noncomputable def phase (x : ℝ) : Bool := decide (x < 0)

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem sign_xor (b c : Bool) : sign (b ^^ c) = sign b * sign c := by
  cases b <;> cases c <;> norm_num [sign]

theorem sign_phase_mul (x : ℝ) : sign (phase x) * x = |x| := by
  by_cases h : x < 0
  · simp [sign, phase, h, abs_of_neg h]
  · simp [sign, phase, h, abs_of_nonneg (le_of_not_gt h)]

noncomputable def dot {n : ℕ} (s : Sign n) (x : Target n) : ℝ :=
  ∑ i, sign (s i) * x i

theorem dot_le_l1 {n : ℕ} (s : Sign n) (x : Target n) : |dot s x| ≤ l1 x := by
  simpa only [dot, l1, abs_mul, abs_sign, one_mul] using
    Finset.abs_sum_le_sum_abs (fun i ↦ sign (s i) * x i) Finset.univ

theorem dot_phase {n : ℕ} (x : Target n) : dot (fun i ↦ phase (x i)) x = l1 x := by
  simp [dot, l1, sign_phase_mul]

noncomputable def embed (n : ℕ) : Target n →ₗ[ℝ] Cube n where
  toFun x s := dot s x
  map_add' x y := by ext s; simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    ext s
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

noncomputable def mean {n : ℕ} (f : Sign n → ℝ) : ℝ :=
  (Fintype.card (Sign n) : ℝ)⁻¹ * ∑ s, f s

theorem signCard_pos (n : ℕ) : 0 < (Fintype.card (Sign n) : ℝ) := by
  exact_mod_cast Fintype.card_pos

@[simp] theorem mean_const (n : ℕ) (c : ℝ) : mean (fun _ : Sign n ↦ c) = c := by
  simp [mean, nsmul_eq_mul]

theorem mean_add {n : ℕ} (f g : Sign n → ℝ) :
    mean (fun s ↦ f s + g s) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, mul_add]

theorem mean_mul {n : ℕ} (c : ℝ) (f : Sign n → ℝ) :
    mean (fun s ↦ c * f s) = c * mean f := by
  simp [mean, Finset.mul_sum, mul_left_comm]

theorem mean_le {n : ℕ} {f g : Sign n → ℝ} (h : ∀ s, f s ≤ g s) : mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ h s) (by positivity)

theorem mean_sum {n : ℕ} {ι : Type*} [Fintype ι] (f : ι → Sign n → ℝ) :
    mean (fun s ↦ ∑ i, f i s) = ∑ i, mean (f i) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mean_perm {n : ℕ} (e : Sign n ≃ Sign n) (f : Sign n → ℝ) :
    mean (fun s ↦ f (e s)) = mean f := by
  simp only [mean, e.sum_comp]

def shift {n : ℕ} (t : Sign n) : Sign n ≃ Sign n where
  toFun s i := s i ^^ t i
  invFun s i := s i ^^ t i
  left_inv s := by
    funext i
    simp
  right_inv s := by
    funext i
    simp

theorem shift_symm {n : ℕ} (t s : Sign n) : shift t s = shift s t := by
  funext i
  exact Bool.xor_comm _ _

def flip {n : ℕ} (i : Fin n) : Sign n := fun j ↦ decide (j = i)

theorem mean_character {n : ℕ} (i j : Fin n) :
    mean (fun s ↦ sign (s i) * sign (s j)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [← sq, sign_sq]
  · simp only [h, if_false]
    have he := mean_perm (shift (flip i)) (fun s ↦ sign (s i) * sign (s j))
    have hji := Ne.symm h
    have hneg : ∀ s : Sign n, sign ((shift (flip i) s) i) *
        sign ((shift (flip i) s) j) = (-1) * (sign (s i) * sign (s j)) := by
      intro s
      have hflip : ∀ b : Bool, sign (!b) = -sign b := by
        intro b
        cases b <;> norm_num [sign]
      simp [shift, flip, hji, hflip]
    simp only [hneg, mean_mul] at he
    linarith

noncomputable def walsh (n : ℕ) : Cube n →ₗ[ℝ] Target n where
  toFun z i := mean (fun s ↦ sign (s i) * z s)
  map_add' z w := by ext i; simp [Pi.add_apply, mul_add, mean_add]
  map_smul' a z := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simpa only [mul_left_comm] using mean_mul a (fun s ↦ sign (s i) * z s)

@[simp] theorem walsh_embed {n : ℕ} (x : Target n) : walsh n (embed n x) = x := by
  ext i
  change mean (fun s ↦ sign (s i) * ∑ j, sign (s j) * x j) = x i
  simp_rw [Finset.mul_sum, ← mul_assoc, mul_comm _ (x _), mean_sum, mean_mul, mean_character]
  simp [mul_ite]

noncomputable def quotient (n : ℕ) : Cube n →ₗ[ℝ] Cube n :=
  LinearMap.id - (embed n).comp (walsh n)

theorem quotient_apply {n : ℕ} (z : Cube n) : quotient n z = z - embed n (walsh n z) := rfl

@[simp] theorem quotient_embed {n : ℕ} (x : Target n) : quotient n (embed n x) = 0 := by
  simp [quotient_apply]

theorem sub_eq_embed_of_equal {n : ℕ} {z w : Cube n} (h : quotient n z = quotient n w) :
    z - w = embed n (walsh n z - walsh n w) := by
  rw [quotient_apply, quotient_apply] at h
  rw [map_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mp h

noncomputable def total {n : ℕ} (s : Sign n) : ℝ := ∑ i, sign (s i)

noncomputable def constantValue (n : ℕ) : ℝ := mean (fun s : Sign n ↦ |total s|)

theorem total_shift {n : ℕ} (t s : Sign n) : total (shift t s) = dot t (fun i ↦ sign (s i)) := by
  simp [total, shift, sign_xor, dot, mul_comm]

theorem walsh_bound {n : ℕ} {z : Cube n} (hz : B z) : l1 (walsh n z) ≤ constantValue n := by
  let t : Sign n := fun i ↦ phase (walsh n z i)
  have hd : dot t (walsh n z) = l1 (walsh n z) := dot_phase _
  rw [← hd]
  have he : dot t (walsh n z) = mean (fun s ↦ total (shift t s) * z s) := by
    simp only [dot, walsh, LinearMap.coe_mk, AddHom.coe_mk, ← mean_mul, ← mean_sum,
      total_shift, Finset.sum_mul, mul_assoc]
  rw [he, constantValue, ← mean_perm (shift t) (fun s ↦ |total s|)]
  apply mean_le
  intro s
  calc
    total (shift t s) * z s ≤ |total (shift t s) * z s| := le_abs_self _
    _ ≤ |total (shift t s)| := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hz s)
        (abs_nonneg (total (shift t s)))

end CoupledAffineRecovery

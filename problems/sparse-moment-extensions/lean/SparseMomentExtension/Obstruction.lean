import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The Robinson obstruction

This file works with all finite-integral sparse moments of an arbitrary
positive measure on real three-space. The ten evaluations define the datum.
-/

open scoped BigOperators
open MeasureTheory

namespace SparseMomentExtension

abbrev Point := Fin 3 → ℝ

/-- Representatives of the ten projective zeros of the Robinson sextic. -/
def zeros : Fin 10 → Point :=
  ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1],
    ![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1],
    ![0, 1, 1], ![0, 1, -1]]

/-- A monomial with three exponents. -/
def monomial (a b c : ℕ) (p : Point) : ℝ :=
  p 0 ^ a * p 1 ^ b * p 2 ^ c

/-- Degree-six coefficients of the sparse datum after the common factor x². -/
noncomputable def datum (a b c : ℕ) : ℝ :=
  ∑ i, monomial a b c (zeros i)

def robinson (a b c : ℝ) : ℝ :=
  a ^ 3 + b ^ 3 + c ^ 3 - (a ^ 2 * b + a ^ 2 * c + b ^ 2 * a +
    b ^ 2 * c + c ^ 2 * a + c ^ 2 * b) + 3 * a * b * c

theorem robinson_swap₁ (a b c : ℝ) : robinson a b c = robinson b a c := by
  unfold robinson
  ring

theorem robinson_swap₂ (a b c : ℝ) : robinson a b c = robinson a c b := by
  unfold robinson
  ring

theorem robinson_sorted (a b c : ℝ) :
    robinson a b c = (a - b) ^ 2 * (a + b - c) + c * (a - c) * (b - c) := by
  unfold robinson
  ring

theorem robinson_sorted_nonneg {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    0 ≤ robinson a b c := by
  rw [robinson_sorted]
  apply add_nonneg
  · exact mul_nonneg (sq_nonneg _) (by linarith)
  · exact mul_nonneg (mul_nonneg hc (sub_nonneg.mpr (hcb.trans hba))) (sub_nonneg.mpr hcb)

theorem robinson_sorted_zero {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : robinson a b c = 0) : a = b ∧ (c = 0 ∨ b = c) := by
  have h₂ : 0 ≤ c * (a - c) * (b - c) :=
    mul_nonneg (mul_nonneg hc (sub_nonneg.mpr (hcb.trans hba))) (sub_nonneg.mpr hcb)
  have hab : a = b := by
    by_contra hne
    have hpos : 0 < (a - b) ^ 2 * (a + b - c) :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by
        have := lt_of_le_of_ne hba (Ne.symm hne)
        linarith)
    rw [robinson_sorted] at h
    linarith
  refine ⟨hab, ?_⟩
  rw [robinson_sorted, hab, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact (mul_eq_zero.mp h').imp id sub_eq_zero.mp
  · exact Or.inr (sub_eq_zero.mp h')

theorem robinson_symm (P : ℝ → ℝ → ℝ → Prop)
    (hs₁ : ∀ a b c, P a b c → P b a c)
    (hs₂ : ∀ a b c, P a b c → P a c b)
    (h : ∀ a b c, 0 ≤ c → c ≤ b → b ≤ a → P a b c)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : P a b c := by
  rcases le_total b a with hba | hab
  · rcases le_total c b with hcb | hbc
    · exact h a b c hc hcb hba
    · rcases le_total c a with hca | hac
      · exact hs₂ a c b (h a c b hb hbc hca)
      · exact hs₂ a c b (hs₁ c a b (h c a b hb hba hac))
  · rcases le_total c a with hca | hac
    · exact hs₁ b a c (h b a c hc hca hab)
    · rcases le_total c b with hcb | hbc
      · exact hs₁ b a c (hs₂ b c a (h b c a ha hac hcb))
      · exact hs₁ b a c (hs₂ b c a (hs₁ c b a (h c b a ha hab hbc)))

theorem robinson_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ robinson a b c := by
  apply robinson_symm (fun a b c ↦ 0 ≤ robinson a b c) _ _ _ ha hb hc
  · intro a b c h
    rwa [← robinson_swap₁]
  · intro a b c h
    rwa [← robinson_swap₂]
  · intro a b c hc hcb hba
    exact robinson_sorted_nonneg hc hcb hba

theorem robinson_zero {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : robinson a b c = 0) :
    (a = b ∧ b = c) ∨ (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨ (c = 0 ∧ a = b) := by
  let P := fun a b c ↦ robinson a b c = 0 →
    (a = b ∧ b = c) ∨ (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨ (c = 0 ∧ a = b)
  apply robinson_symm P _ _ _ ha hb hc h
  · intro a b c h h0
    rw [← robinson_swap₁] at h0
    rcases h h0 with h | h | h | h
    · exact Or.inl ⟨h.1.symm, h.1.trans h.2⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.symm⟩))
  · intro a b c h h0
    rw [← robinson_swap₂] at h0
    rcases h h0 with h | h | h | h
    · exact Or.inl ⟨h.1.trans h.2, h.2.symm⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2.symm⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  · intro a b c hc hcb hba h
    obtain ⟨hab, hzero | hbc⟩ := robinson_sorted_zero hc hcb hba h
    · exact Or.inr (Or.inr (Or.inr ⟨hzero, hab⟩))
    · exact Or.inl ⟨hab, hbc⟩

/-- The nonnegative degree-eight form that exposes the relevant zero set. -/
def exposingForm (p : Point) : ℝ :=
  p 0 ^ 2 * robinson (p 0 ^ 2) (p 1 ^ 2) (p 2 ^ 2)

/-- A second sparse form, vanishing on all exposed points with x ≠ 0. -/
def testingForm (p : Point) : ℝ :=
  p 0 ^ 2 * (p 1 * (p 1 ^ 2 - p 0 ^ 2)) ^ 2

theorem exposingForm_nonneg (p : Point) : 0 ≤ exposingForm p :=
  mul_nonneg (sq_nonneg _) (robinson_nonneg (sq_nonneg _) (sq_nonneg _) (sq_nonneg _))

theorem testingForm_zero {p : Point} (h : exposingForm p = 0) : testingForm p = 0 := by
  unfold exposingForm at h
  rcases mul_eq_zero.mp h with hx | hR
  · simp [testingForm, hx]
  · rcases robinson_zero (sq_nonneg (p 0)) (sq_nonneg (p 1)) (sq_nonneg (p 2)) hR with
      h | h | h | h
    · simp [testingForm, h.1]
    · simp [testingForm, h.1]
    · have hy : p 1 = 0 := by
        simpa using h.1
      simp [testingForm, hy]
    · simp [testingForm, h.2]

/-- Sparse representability requires only the retained homogeneous monomials. -/
def Represents (μ : Measure Point) : Prop :=
  ∀ a b c : ℕ, a + b + c = 6 →
    Integrable (monomial (a + 2) b c) μ ∧
      (∫ p, monomial (a + 2) b c p ∂μ) = datum a b c

theorem exposing_integral {μ : Measure Point} (h : Represents μ) :
    Integrable exposingForm μ ∧ (∫ p, exposingForm p ∂μ) = 0 := by
  obtain ⟨h600, v600⟩ := h 6 0 0 (by decide)
  simp only [Nat.reduceAdd] at h600 v600
  obtain ⟨h060, v060⟩ := h 0 6 0 (by decide)
  simp only [Nat.reduceAdd] at h060 v060
  obtain ⟨h006, v006⟩ := h 0 0 6 (by decide)
  simp only [Nat.reduceAdd] at h006 v006
  obtain ⟨h420, v420⟩ := h 4 2 0 (by decide)
  simp only [Nat.reduceAdd] at h420 v420
  obtain ⟨h402, v402⟩ := h 4 0 2 (by decide)
  simp only [Nat.reduceAdd] at h402 v402
  obtain ⟨h240, v240⟩ := h 2 4 0 (by decide)
  simp only [Nat.reduceAdd] at h240 v240
  obtain ⟨h042, v042⟩ := h 0 4 2 (by decide)
  simp only [Nat.reduceAdd] at h042 v042
  obtain ⟨h204, v204⟩ := h 2 0 4 (by decide)
  simp only [Nat.reduceAdd] at h204 v204
  obtain ⟨h024, v024⟩ := h 0 2 4 (by decide)
  simp only [Nat.reduceAdd] at h024 v024
  obtain ⟨h222, v222⟩ := h 2 2 2 (by decide)
  simp only [Nat.reduceAdd] at h222 v222
  let f : Point → ℝ := monomial 8 0 0 + monomial 2 6 0 + monomial 2 0 6 -
    monomial 6 2 0 - monomial 6 0 2 - monomial 4 4 0 -
    monomial 2 4 2 - monomial 4 0 4 - monomial 2 2 4 + fun p ↦ 3 * monomial 4 2 2 p
  have hf : f = exposingForm := by
    ext p
    dsimp [f, exposingForm, robinson, monomial]
    ring
  have g₁ := (h600.add h060).add h006
  have g₂ := (((((g₁.sub h420).sub h402).sub h240).sub h042).sub h204).sub h024
  have g₃ := h222.const_mul 3
  have hi : Integrable f μ := g₂.add g₃
  refine ⟨hf ▸ hi, ?_⟩
  rw [← hf]
  have e₁ := integral_add h600 h060
  have e₂ := integral_add (h600.add h060) h006
  have e₃ := integral_sub g₁ h420
  have e₄ := integral_sub (g₁.sub h420) h402
  have e₅ := integral_sub ((g₁.sub h420).sub h402) h240
  have e₆ := integral_sub (((g₁.sub h420).sub h402).sub h240) h042
  have e₇ := integral_sub ((((g₁.sub h420).sub h402).sub h240).sub h042) h204
  have e₈ := integral_sub (((((g₁.sub h420).sub h402).sub h240).sub h042).sub h204) h024
  have e₉ := integral_add g₂ g₃
  simp only [Pi.add_apply, Pi.sub_apply] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
  simp only [f, Pi.add_apply, Pi.sub_apply, e₉, e₈, e₇, e₆, e₅, e₄, e₃, e₂, e₁,
    integral_const_mul]
  rw [v600, v060, v006, v420, v402, v240, v042, v204, v024, v222]
  norm_num [datum, monomial, zeros, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem testing_integral {μ : Measure Point} (h : Represents μ) :
    (∫ p, testingForm p ∂μ) = 2 := by
  obtain ⟨h060, v060⟩ := h 0 6 0 (by decide)
  simp only [Nat.reduceAdd] at h060 v060
  obtain ⟨h240, v240⟩ := h 2 4 0 (by decide)
  simp only [Nat.reduceAdd] at h240 v240
  obtain ⟨h420, v420⟩ := h 4 2 0 (by decide)
  simp only [Nat.reduceAdd] at h420 v420
  let f : Point → ℝ := monomial 2 6 0 - (fun p ↦ 2 * monomial 4 4 0 p) + monomial 6 2 0
  have hf : f = testingForm := by
    ext p
    dsimp [f, testingForm, monomial]
    ring
  rw [← hf]
  have e₁ := integral_sub h060 (h240.const_mul 2)
  have e₂ := integral_add (h060.sub (h240.const_mul 2)) h420
  simp only [Pi.sub_apply] at e₁ e₂
  simp only [f, Pi.add_apply, Pi.sub_apply, e₂, e₁, integral_const_mul, v060, v240, v420]
  norm_num [datum, monomial, zeros, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem no_sparse_measure (μ : Measure Point) : ¬ Represents μ := by
  intro h
  obtain ⟨hi, hv⟩ := exposing_integral h
  have hzero := (integral_eq_zero_iff_of_nonneg (fun p ↦ exposingForm_nonneg p) hi).mp hv
  have ht : testingForm =ᵐ[μ] 0 := hzero.mono fun _ hp ↦ testingForm_zero hp
  have he := integral_congr_ae ht
  rw [testing_integral h] at he
  norm_num at he

end SparseMomentExtension

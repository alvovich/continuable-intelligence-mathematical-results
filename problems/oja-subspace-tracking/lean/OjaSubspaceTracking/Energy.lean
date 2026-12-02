import OjaSubspaceTracking.Coordinates
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.RealDeriv

open Matrix Set
open scoped Matrix.Norms.Frobenius

namespace OjaSubspaceTracking

variable {r s : Type*} [Fintype r] [Fintype s]

/-- The real pairing giving the derivative of squared Frobenius norm. -/
def pairing (X Y : Matrix s r ℂ) : ℝ :=
  ∑ i, ∑ j, ((X i j).re * (Y i j).re + (X i j).im * (Y i j).im)

theorem norm_sq (X : Matrix s r ℂ) : ‖X‖ ^ 2 = pairing X X := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [pairing, Complex.sq_norm, Complex.normSq_apply]

theorem pairing_le (X Y : Matrix s r ℂ) : pairing X Y ≤ ‖X‖ * ‖Y‖ := by
  let f : (s × r) × Bool → ℝ := fun ijb ↦
    if ijb.2 then (X ijb.1.1 ijb.1.2).re else (X ijb.1.1 ijb.1.2).im
  let g : (s × r) × Bool → ℝ := fun ijb ↦
    if ijb.2 then (Y ijb.1.1 ijb.1.2).re else (Y ijb.1.1 ijb.1.2).im
  have hf : ∑ k, f k ^ 2 = ‖X‖ ^ 2 := by
    rw [norm_sq]
    simp [f, Fintype.sum_prod_type, Fintype.univ_bool, pairing, pow_two]
  have hg : ∑ k, g k ^ 2 = ‖Y‖ ^ 2 := by
    rw [norm_sq]
    simp [g, Fintype.sum_prod_type, Fintype.univ_bool, pairing, pow_two]
  have hfg : ∑ k, f k * g k = pairing X Y := by
    simp [f, g, Fintype.sum_prod_type, Fintype.univ_bool, pairing]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g
  simpa only [hf, hg, hfg, Real.sqrt_sq (norm_nonneg X), Real.sqrt_sq (norm_nonneg Y)] using h

/-- The squared norm is differentiable, including at the zero matrix. -/
theorem norm_sq_derivative {Z : ℝ → Matrix s r ℂ} {V : Matrix s r ℂ} {t : ℝ}
    (hZ : EntryDerivative Z V t) :
    HasDerivAt (fun u ↦ ‖Z u‖ ^ 2) (2 * pairing (Z t) V) t := by
  simp only [norm_sq, pairing, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hZ i j)
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hZ i j)
  change HasDerivAt (fun u ↦ (Z u i j).re) (V i j).re t at hr
  change HasDerivAt (fun u ↦ (Z u i j).im) (V i j).im t at hi
  convert (hr.mul hr).add (hi.mul hi) using 1
  · funext u
    change (Z u i j).re * (Z u i j).re + (Z u i j).im * (Z u i j).im =
      (Z u i j).re * (Z u i j).re + (Z u i j).im * (Z u i j).im
    rfl
  · ring

/-- The real-part eigenvalue gap yields a signed energy estimate. -/
theorem gap_pairing [DecidableEq r] [DecidableEq s] (top : r → ℂ) (bot : s → ℂ)
    (d : ℝ) (hgap : ∀ i j, (bot i).re - (top j).re ≤ -d) (Z : Matrix s r ℂ) :
    pairing Z (Matrix.diagonal bot * Z - Z * Matrix.diagonal top) ≤ -d * ‖Z‖ ^ 2 := by
  rw [norm_sq]
  simp only [pairing, Finset.mul_sum, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  have h := mul_le_mul_of_nonneg_right (hgap i j)
    (show 0 ≤ (Z i j).re * (Z i j).re + (Z i j).im * (Z i j).im by
      rw [← pow_two, ← pow_two]
      positivity)
  nlinarith only [h]

theorem pairing_add (X Y Z : Matrix s r ℂ) :
    pairing X (Y + Z) = pairing X Y + pairing X Z := by
  simp only [pairing, Matrix.add_apply, Complex.add_re, Complex.add_im, mul_add,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Frobenius estimate for the four connection terms of the graph equation. -/
theorem connection_bound {K11 : Matrix r r ℂ} {K12 : Matrix r s ℂ}
    {K21 : Matrix s r ℂ} {K22 : Matrix s s ℂ} (Z : Matrix s r ℂ)
    {k b : ℝ} (h11 : ‖K11‖ ≤ k) (h12 : ‖K12‖ ≤ k) (h21 : ‖K21‖ ≤ b) (h22 : ‖K22‖ ≤ k) :
    ‖-K21 - K22 * Z + Z * K11 + Z * K12 * Z‖ ≤ b + 2 * k * ‖Z‖ + k * ‖Z‖ ^ 2 := by
  have a := Matrix.frobenius_norm_mul K22 Z
  have c := Matrix.frobenius_norm_mul Z K11
  have e := Matrix.frobenius_norm_mul (Z * K12) Z
  have f := Matrix.frobenius_norm_mul Z K12
  have hquad : ‖Z * K12 * Z‖ ≤ (‖Z‖ * k) * ‖Z‖ :=
    e.trans (mul_le_mul_of_nonneg_right
      (f.trans (mul_le_mul_of_nonneg_left h12 (norm_nonneg Z))) (norm_nonneg Z))
  have hleft : ‖K22 * Z‖ ≤ k * ‖Z‖ :=
    a.trans (mul_le_mul_of_nonneg_right h22 (norm_nonneg Z))
  have hright : ‖Z * K11‖ ≤ ‖Z‖ * k :=
    c.trans (mul_le_mul_of_nonneg_left h11 (norm_nonneg Z))
  have h₁ := norm_sub_le (-K21) (K22 * Z)
  have h₂ := norm_add_le (-K21 - K22 * Z) (Z * K11)
  have h₃ := norm_add_le (-K21 - K22 * Z + Z * K11) (Z * K12 * Z)
  rw [norm_neg] at h₁
  nlinarith only [hquad, hleft, hright, h21, h₁, h₂, h₃]

/-- The exact gap and connection bounds combine at the squared energy derivative. -/
theorem graph_energy_bound [DecidableEq r] [DecidableEq s]
    (top : r → ℂ) (bot : s → ℂ) (Z : Matrix s r ℂ)
    {K11 : Matrix r r ℂ} {K12 : Matrix r s ℂ}
    {K21 : Matrix s r ℂ} {K22 : Matrix s s ℂ}
    {d k b : ℝ} (hgap : ∀ i j, (bot i).re - (top j).re ≤ -d)
    (h11 : ‖K11‖ ≤ k) (h12 : ‖K12‖ ≤ k) (h21 : ‖K21‖ ≤ b) (h22 : ‖K22‖ ≤ k) :
    2 * pairing Z
      (graphField (Matrix.diagonal top - K11) (-K12) (-K21)
        (Matrix.diagonal bot - K22) Z) ≤
      2 * ‖Z‖ * (-(d * ‖Z‖) + b + 2 * k * ‖Z‖ + k * ‖Z‖ ^ 2) := by
  let F := Matrix.diagonal bot * Z - Z * Matrix.diagonal top
  let G := -K21 - K22 * Z + Z * K11 + Z * K12 * Z
  have hfield : graphField (Matrix.diagonal top - K11) (-K12) (-K21)
      (Matrix.diagonal bot - K22) Z = F + G := by
    simp only [graphField, F, G, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg,
      Matrix.neg_mul, sub_neg_eq_add]
    abel
  have hF := gap_pairing top bot d hgap Z
  have hG := pairing_le Z G
  have hG' := mul_le_mul_of_nonneg_left (connection_bound Z h11 h12 h21 h22) (norm_nonneg Z)
  rw [hfield, pairing_add]
  change pairing Z F ≤ -d * ‖Z‖ ^ 2 at hF
  change ‖Z‖ * ‖G‖ ≤ ‖Z‖ * (b + 2 * k * ‖Z‖ + k * ‖Z‖ ^ 2) at hG'
  nlinarith only [hF, hG, hG']

end OjaSubspaceTracking

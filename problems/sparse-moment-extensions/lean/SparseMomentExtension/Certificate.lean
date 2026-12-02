import SparseMomentExtension.Obstruction
import ToricDualSextics.Gram
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# A rational Gram certificate at the ternary-octic level

The prefix has ten entries, one for each cubic multiplied by x. The
other five coordinates correspond to binary quartics.
-/

open scoped BigOperators Topology
open Filter Set

namespace SparseMomentExtension

abbrev Index := Fin 10 ⊕ Fin 5
abbrev Exponents := ℕ × ℕ × ℕ

def addExponents (e f : Exponents) : Exponents := (e.1 + f.1, e.2.1 + f.2.1, e.2.2 + f.2.2)

/-- Convert the shared cubic ordering to the tuple exponent carrier. -/
def exponents (p : Fin 3 →₀ ℕ) : Exponents := (p 0, p 1, p 2)

noncomputable def cubicExponent (i : Fin 10) : Exponents :=
  exponents (ToricDualSextics.cubicExponent i)

/-- The shared cubic indices, in the tuple display used for the rational certificate. -/
theorem cubicExponent_coordinates (i : Fin 10) :
    cubicExponent i =
      ![((3, 0, 0) : Exponents), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 1, 1),
        (1, 0, 2), (0, 3, 0), (0, 2, 1), (0, 1, 2), (0, 0, 3)] i := by
  fin_cases i <;> simp [cubicExponent, exponents, ToricDualSextics.cubicExponent,
    ToricDualSextics.exponent]

def binaryExponent (j : Fin 5) : Exponents := (0, 4 - j.val, j.val)

noncomputable def quarticExponent : Index → Exponents :=
  Sum.elim (fun i ↦ ((cubicExponent i).1 + 1, (cubicExponent i).2)) binaryExponent

def atPoint (e : Exponents) (p : Point) : ℝ := monomial e.1 e.2.1 e.2.2 p

noncomputable def quartic (p : Point) (i : Index) : ℝ := atPoint (quarticExponent i) p

noncomputable def cubic (p : Point) (i : Fin 10) : ℝ := atPoint (cubicExponent i) p

theorem prefix_factor (p : Point) (i : Fin 10) :
    quartic p (.inl i) = p 0 * cubic p i := by
  simp only [quartic, quarticExponent, Sum.elim_inl, atPoint, monomial, cubic, pow_succ]
  ring

/-- Cone of representatives of the projective set before taking closure. -/
noncomputable def rawPrefix : Set (Index → ℝ) :=
  {v | ∃ p : Point, ∃ s : ℝ, s ≠ 0 ∧ ∀ i : Fin 10, v (.inl i) = s * quartic p (.inl i)}

noncomputable def joined (p : Point) (t : Fin 5 → ℝ) : Index → ℝ := Sum.elim (cubic p) t

theorem cubic_continuous (i : Fin 10) : Continuous (fun p : Point ↦ cubic p i) := by
  unfold cubic atPoint monomial
  fun_prop

theorem joined_mem_closure (p : Point) (t : Fin 5 → ℝ) :
    joined p t ∈ closure rawPrefix := by
  let q (n : ℕ) : Point := if p 0 = 0 then
    ![1 / ((n : ℝ) + 1), p 1, p 2] else p
  have hn (n : ℕ) : q n 0 ≠ 0 := by
    by_cases hp : p 0 = 0
    · have h₁ : 0 < (n : ℝ) + 1 := by positivity
      simp [q, hp, h₁.ne']
    · simp [q, hp]
  have hq : Tendsto q atTop (𝓝 p) := by
    by_cases hp : p 0 = 0
    · apply tendsto_pi_nhds.mpr
      intro i
      fin_cases i
      · simpa [q, hp] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · simp [q, hp]
      · simp [q, hp]
    · simp [q, hp]
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun n ↦ joined (q n) t, ?_, ?_⟩
  · intro n
    refine ⟨q n, (q n 0)⁻¹, inv_ne_zero (hn n), fun i ↦ ?_⟩
    simp only [joined, Sum.elim_inl, prefix_factor]
    rw [← mul_assoc, inv_mul_cancel₀ (hn n), one_mul]
  · apply tendsto_pi_nhds.mpr
    intro i
    cases i with
    | inl i => exact ((cubic_continuous i).tendsto p).comp hq
    | inr i => exact tendsto_const_nhds

def tailOnly (t : Fin 5 → ℝ) : Index → ℝ := Sum.elim 0 t

theorem tailOnly_mem_closure (t : Fin 5 → ℝ) :
    tailOnly t ∈ closure rawPrefix := by
  apply subset_closure
  refine ⟨0, 1, one_ne_zero, fun i ↦ ?_⟩
  simp [tailOnly, prefix_factor]

noncomputable def liftTail : Fin 10 → Fin 5 → ℝ :=
  ![![2, 3/2, 2, 3/2, 2], ![2, -3/2, 2, -3/2, 2],
    ![2, -3/2, 2, -3/2, 2], ![2, 3/2, 2, 3/2, 2],
    ![0, 0, -1, 0, -1], ![0, 0, -1, 0, -1],
    ![-1, 0, -1, 0, 0], ![-1, 0, -1, 0, 0], 0, 0]

/-- The jth evaluation node of the binary quartics. -/
def node (j : Fin 5) : ℝ := (j.val : ℝ) - 2

noncomputable def fullMoment (e : Exponents) : ℝ :=
  if e.1 ≥ 2 then datum (e.1 - 2) e.2.1 e.2.2
  else if e.1 = 1 then 0 else 18 * ∑ j : Fin 5, node j ^ e.2.2

noncomputable def triangular : Fin 5 → Fin 5 → ℝ :=
  ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![9/4, 0, 1, 0, 0],
    ![0, 67/19, 0, 1, 0], ![149/18, 0, 1962/455, 0, 1]]

noncomputable def pivot : Fin 5 → ℝ := ![72, 171, 455/2, 3888/19, 287822/4095]

noncomputable def mixedAtom (j : Fin 10) : Index → ℝ := joined (zeros j) (liftTail j)

noncomputable def tailAtom (j : Fin 5) : Index → ℝ := tailOnly (fun i ↦ triangular i j)

theorem pivot_positive (j : Fin 5) : 0 < pivot j := by
  fin_cases j <;> norm_num [pivot, Matrix.cons_val_succ]

noncomputable def certificateMatrix (i j : Index) : ℝ :=
  (∑ k, mixedAtom k i * mixedAtom k j) + ∑ k, pivot k * (tailAtom k i * tailAtom k j)

theorem atPoint_add (e f : Exponents) (p : Point) :
    atPoint (addExponents e f) p = atPoint e p * atPoint f p := by
  simp only [atPoint, addExponents, monomial, pow_add]
  ring

theorem prefix_entry (i j : Fin 10) :
    certificateMatrix (.inl i) (.inl j) =
      fullMoment (addExponents (quarticExponent (.inl i)) (quarticExponent (.inl j))) := by
  have hx : 2 ≤ (cubicExponent i).1 + 1 + ((cubicExponent j).1 + 1) := by omega
  have hxx : (cubicExponent i).1 + 1 + ((cubicExponent j).1 + 1) - 2 =
      (cubicExponent i).1 + (cubicExponent j).1 := by omega
  simp only [certificateMatrix, mixedAtom, joined, Sum.elim_inl, tailAtom, tailOnly, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero, fullMoment, addExponents, quarticExponent,
    hx, hxx, if_true, datum]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [cubic, atPoint, addExponents] using
    (atPoint_add (cubicExponent i) (cubicExponent j) (zeros k)).symm

/-- Equality of the cross block and the prescribed degree-eight moments. -/
theorem cross_entry (i : Fin 10) (j : Fin 5) :
    certificateMatrix (.inl i) (.inr j) =
      fullMoment (addExponents (quarticExponent (.inl i)) (quarticExponent (.inr j))) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [certificateMatrix, mixedAtom, tailAtom, joined, tailOnly, cubic, atPoint, monomial,
      liftTail, fullMoment, addExponents, quarticExponent, cubicExponent_coordinates,
      binaryExponent, datum,
      zeros, Fin.sum_univ_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]

/-- The fixed LDL identity completes the tail block. -/
theorem tail_entry (i j : Fin 5) :
    certificateMatrix (.inr i) (.inr j) =
      fullMoment (addExponents (quarticExponent (.inr i)) (quarticExponent (.inr j))) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [certificateMatrix, mixedAtom, tailAtom, joined, tailOnly, triangular, pivot, node,
      liftTail, fullMoment, addExponents, quarticExponent, binaryExponent, Fin.sum_univ_succ,
      Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue]

theorem certificateMatrix_symm (i j : Index) : certificateMatrix i j = certificateMatrix j i := by
  simp only [certificateMatrix, mul_comm (mixedAtom _ i) (mixedAtom _ j),
    mul_comm (tailAtom _ i) (tailAtom _ j)]

theorem certificate_entry (i j : Index) :
    certificateMatrix i j = fullMoment (addExponents (quarticExponent i) (quarticExponent j)) := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact prefix_entry i j
    | inr j => exact cross_entry i j
  | inr i =>
    cases j with
    | inl j =>
      rw [certificateMatrix_symm]
      simpa [addExponents, add_comm] using cross_entry j i
    | inr j => exact tail_entry i j

end SparseMomentExtension

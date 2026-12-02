import Isoholonomic.Frames.ExactMinimum.IsoholonomicHomogeneousFrame
import Isoholonomic.Frames.ExactMinimum.IsoholonomicInverseInterlacing
import Isoholonomic.Frames.ExactMinimum.IsoholonomicCodimensionOneSpeed
import Isoholonomic.Frames.ExactMinimum.SpectralChain

/-! # A codimension-one isoholonomic loop at the optimal lattice spacing -/

namespace Isoholonomic.Frames.IsoholonomicHomogeneous

open Matrix Set IsoholonomicBridge IsoholonomicWitness
open scoped BigOperators Matrix

noncomputable section

variable {n : ℕ}

/-- Integer lattice spectrum for the ambient generator. -/
def latticeNode (i : Fin (n + 1)) : ℝ := 2 * Real.pi * (i.val : ℝ)

/-- Compression spectrum at the target phases. -/
def latticeTarget (q : Fin n → ℝ) (j : Fin n) : ℝ := 2 * Real.pi * ((j.val : ℝ) + q j)

private theorem E_nat_mul_two_pi_one (m : ℕ) : E (2 * Real.pi * (m : ℝ)) 1 = 1 := by
  induction m with
  | zero => simp only [Nat.cast_zero, mul_zero, E_zero_left]
  | succ m ih =>
    rw [Nat.cast_succ, mul_add, E_add, ih, mul_one, E_two_pi_one, one_mul]

private theorem latticeTarget_phase (q : Fin n → ℝ) (j : Fin n) :
    E (-(latticeTarget q j)) 1 = E (-(2 * Real.pi * q j)) 1 := by
  have hfirst : E (-(2 * Real.pi * (j.val : ℝ))) 1 = 1 := by
    rw [← conj_E, E_nat_mul_two_pi_one, map_one]
  unfold latticeTarget
  rw [mul_add, neg_add, E_add, hfirst, one_mul]

/-- The strict lattice compression gives a closed horizontal loop with the prescribed diagonal
gate and its exact squared length in spectral trace form. -/
theorem exists_codimension_one_lattice_loop_with_speed (q : Fin n → ℝ)
    (hq : ∀ j, 0 < q j ∧ q j < 1) :
    let cost :=
      ((∑ r : Fin (n + 1), latticeNode r ^ 2) - ∑ j, latticeTarget q j ^ 2 -
        ((∑ r : Fin (n + 1), latticeNode r) - ∑ j, latticeTarget q j) ^ 2) / 2
    ∃ (P P' : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
      (F F' : ℝ → Matrix (Fin (n + 1)) (Fin n) ℂ),
      HorizontalLoop P P' F F' ∧
      holonomy F = diagonal (fun j => E (-(2 * Real.pi * q j)) 1) ∧
      length P' ^ 2 = cost ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) * (P' t * P' t).trace.re = cost := by
  intro cost
  have hinterlace : ∀ j : Fin n, latticeNode j.castSucc < latticeTarget q j ∧
      latticeTarget q j < latticeNode j.succ := by
    intro j
    simp only [latticeNode, latticeTarget, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
      Nat.cast_one]
    constructor <;> apply mul_lt_mul_of_pos_left _ (by positivity) <;> linarith [(hq j).1, (hq j).2]
  obtain ⟨A, hA, hH⟩ := Isoholonomic.Foundation.exists_isometry_of_strict_interlacing
    latticeNode (latticeTarget q) hinterlace
  have hx : ∀ r : Fin (n + 1), E (latticeNode r) 1 = 1 := fun r =>
    E_nat_mul_two_pi_one r.val
  have hL := homogeneous_loop hA hH hx
  refine ⟨_, _, _, _, hL, ?_, ?_, ?_⟩
  · rw [homFrame_holonomy hA hx, show (fun j => E (-(latticeTarget q j)) 1) =
      (fun j => E (-(2 * Real.pi * q j)) 1) from funext (latticeTarget_phase q)]
  · have hnonneg : 0 ≤ ∑ j : Fin n, ∑ r : Fin (n + 1),
        (latticeNode r - latticeTarget q j) ^ 2 * Complex.normSq (A r j) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
    rw [homogeneous_length hL, Real.sq_sqrt hnonneg]
    exact codimension_one_speed (by simp) A latticeNode (latticeTarget q) hA hH
  · intro t ht
    rw [hL.speed_eq ht, homFrameDeriv_trace]
    exact codimension_one_speed (by simp) A latticeNode (latticeTarget q) hA hH

/-- The exact squared length of the lattice construction. -/
theorem exists_codimension_one_lattice_loop (q : Fin n → ℝ)
    (hq : ∀ j, 0 < q j ∧ q j < 1) :
    ∃ (P P' : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
      (F F' : ℝ → Matrix (Fin (n + 1)) (Fin n) ℂ),
      HorizontalLoop P P' F F' ∧
      holonomy F = diagonal (fun j => E (-(2 * Real.pi * q j)) 1) ∧
      length P' ^ 2 =
        ((∑ r : Fin (n + 1), latticeNode r ^ 2) - ∑ j, latticeTarget q j ^ 2 -
          ((∑ r : Fin (n + 1), latticeNode r) - ∑ j, latticeTarget q j) ^ 2) / 2 := by
  obtain ⟨P, P', F, F', hL, hΓ, hlen, _⟩ := exists_codimension_one_lattice_loop_with_speed q hq
  exact ⟨P, P', F, F', hL, hΓ, hlen⟩

open Isoholonomic.SpectralChain

private theorem fullEigenvalues_lattice (c s : ℝ) (q : Fin n → ℝ) :
    fullEigenvalues s (List.ofFn fun j => (c * q j, c * (1 - q j))) =
      List.ofFn (fun i : Fin (n + 1) => s + c * (i.val : ℝ)) := by
  induction n generalizing s with
  | zero => simp [fullEigenvalues, List.ofFn_succ]
  | succ n ih =>
    rw [List.ofFn_succ, fullEigenvalues,
      show s + c * q 0 + c * (1 - q 0) = s + c by ring, ih]
    conv_rhs => rw [List.ofFn_succ]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
    congr 1
    apply congrArg List.ofFn
    funext i
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring

private theorem compressionEigenvalues_lattice (c s : ℝ) (q : Fin n → ℝ) :
    compressionEigenvalues s (List.ofFn fun j => (c * q j, c * (1 - q j))) =
      List.ofFn (fun j : Fin n => s + c * ((j.val : ℝ) + q j)) := by
  induction n generalizing s with
  | zero => simp [compressionEigenvalues]
  | succ n ih =>
    rw [List.ofFn_succ, compressionEigenvalues,
      show s + c * q 0 + c * (1 - q 0) = s + c by ring, ih]
    conv_rhs => rw [List.ofFn_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add]
    congr 1
    apply congrArg List.ofFn
    funext i
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring

private theorem chainCost_scale (c : ℝ) (gaps : List (ℝ × ℝ)) :
    chainCost (gaps.map fun p => (c * p.1, c * p.2)) = c ^ 2 * chainCost gaps := by
  induction gaps with
  | nil => simp [chainCost]
  | cons gap gaps ih =>
    rcases gap with ⟨u, v⟩
    have hscale : Prod.snd ∘ (fun p : ℝ × ℝ => (c * p.1, c * p.2)) =
        fun p => c * p.2 := rfl
    simp only [List.map_cons, chainCost, ih, rightGapSum, List.map_map, hscale,
      List.sum_map_mul_left]
    ring

/-- Sorted strict lattice phases realize the symmetric pair-kernel cost. -/
theorem lattice_trace_eq_symmetric_cost (q : Fin n → ℝ) (hq : ∀ j, 0 < q j)
    (horder : Monotone q) :
    ((∑ r : Fin (n + 1), latticeNode r ^ 2) - ∑ j, latticeTarget q j ^ 2 -
      ((∑ r : Fin (n + 1), latticeNode r) - ∑ j, latticeTarget q j) ^ 2) / 2 =
      (2 * Real.pi) ^ 2 * symmetricPhaseCost (List.ofFn q) := by
  let c : ℝ := 2 * Real.pi
  let gaps := List.ofFn fun j => (c * q j, c * (1 - q j))
  have hfull : fullEigenvalues 0 gaps = List.ofFn (@latticeNode n) := by
    change fullEigenvalues 0 gaps = List.ofFn (fun i : Fin (n + 1) => c * (i.val : ℝ))
    simpa only [gaps, zero_add] using fullEigenvalues_lattice c 0 q
  have hcomp : compressionEigenvalues 0 gaps = List.ofFn (latticeTarget q) := by
    change compressionEigenvalues 0 gaps = List.ofFn (fun j : Fin n => c * ((j.val : ℝ) + q j))
    simpa only [gaps, zero_add] using compressionEigenvalues_lattice c 0 q
  have hscale : gaps = ((List.ofFn q).map phaseGap).map (fun p => (c * p.1, c * p.2)) := by
    simp only [gaps, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    simp [phaseGap, (hq j).ne']
  have htrace := squareTrace_eq 0 gaps
  rw [hfull, hcomp] at htrace
  simp only [List.map_ofFn, Function.comp_apply, List.sum_ofFn] at htrace
  have hsort : (List.ofFn q).Pairwise (· ≤ ·) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact horder hij.le
  have hcost := symmetricPhaseCost_eq_of_sorted (List.ofFn q)
    (List.forall_mem_ofFn_iff.mpr fun j => (hq j).le) hsort
  rw [hscale, chainCost_scale, ← hcost] at htrace
  dsimp only [c] at htrace
  linarith only [htrace]

/-- The one-normal construction is constant-speed at the prescribed pair-kernel cost. -/
theorem exists_codimension_one_phase_loop_with_speed (q : Fin n → ℝ)
    (hq : ∀ j, 0 < q j ∧ q j < 1) (horder : Monotone q) :
    let cost := (2 * Real.pi) ^ 2 * symmetricPhaseCost (List.ofFn q)
    ∃ (P P' : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
      (F F' : ℝ → Matrix (Fin (n + 1)) (Fin n) ℂ),
      HorizontalLoop P P' F F' ∧
      holonomy F = diagonal (fun j => E (-(2 * Real.pi * q j)) 1) ∧
      length P' ^ 2 = cost ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) * (P' t * P' t).trace.re = cost := by
  intro cost
  obtain ⟨P, P', F, F', hL, hΓ, hlen, hspeed⟩ :=
    exists_codimension_one_lattice_loop_with_speed q hq
  have hcost := lattice_trace_eq_symmetric_cost q (fun j => (hq j).1) horder
  exact ⟨P, P', F, F', hL, hΓ, hlen.trans hcost, fun t ht => (hspeed t ht).trans hcost⟩

/-- A smooth homogeneous-frame construction attains the exact one-normal spectral cost for
a diagonal gate with all phases strictly between zero and one, listed in ascending order. -/
theorem exists_codimension_one_phase_loop (q : Fin n → ℝ)
    (hq : ∀ j, 0 < q j ∧ q j < 1) (horder : Monotone q) :
    ∃ (P P' : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
      (F F' : ℝ → Matrix (Fin (n + 1)) (Fin n) ℂ),
      HorizontalLoop P P' F F' ∧
      holonomy F = diagonal (fun j => E (-(2 * Real.pi * q j)) 1) ∧
      length P' ^ 2 = (2 * Real.pi) ^ 2 * symmetricPhaseCost (List.ofFn q) := by
  obtain ⟨P, P', F, F', hL, hΓ, hlen, _⟩ := exists_codimension_one_phase_loop_with_speed q hq horder
  exact ⟨P, P', F, F', hL, hΓ, hlen⟩

#print axioms exists_codimension_one_lattice_loop
#print axioms exists_codimension_one_phase_loop

end

end Isoholonomic.Frames.IsoholonomicHomogeneous

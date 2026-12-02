import Isoholonomic.Frames.IsoholonomicSourceClass
import Mathlib.Data.Multiset.Sort
import Isoholonomic.Frames.ExactMinimum.SpectralPhaseGrouping

/-! The exact minimum statement in the supplied-horizontal-lift class. -/

namespace Isoholonomic.ExactLength

open Isoholonomic.Frames
open Matrix
open scoped BigOperators

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- The unit-interval logarithm parameter of a unitary eigenvalue. -/
noncomputable def phaseParameter (z : ℂ) : ℝ :=
  Int.fract (-(Complex.arg z) / (2 * Real.pi))

/-- Sorted nonunit logarithmic phases, with their multiplicities. -/
noncomputable def nonunitPhases (Γ : Matrix κ κ ℂ) : List ℝ :=
  ((Γ.charpoly.roots.map phaseParameter).filter
    fun q => q ≠ 0).sort (· ≤ ·)

/-- The dimension-dependent formula, with zero-based list indices. -/
noncomputable def candidateSq (d : ℕ) (q : List ℝ) : ℝ :=
  4 * Real.pi ^ 2 * ((∑ i : Fin q.length, q[i] * (1 - q[i])) +
    ∑ i : Fin q.length, ∑ j : Fin q.length,
      if i < j ∧ i.val % d = j.val % d then q[i] * (1 - q[j]) else 0)

/-- Squared lengths at a fixed initial frame and exact unitary gate. -/
def lengthSqSet (E : Matrix ι κ ℂ) (Γ : Matrix κ κ ℂ) : Set ℝ :=
  {x | ∃ (P P' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ),
    IsoholonomicSourceClass.HorizontalLoopOn 1 P P' F F' ∧ F 0 = E ∧
    IsoholonomicBridge.holonomy F = Γ ∧ IsoholonomicBridge.length P' ^ 2 = x}

/-- Intended endpoint: the formula is attained and is a lower bound for every
loop with the same initial frame and exact holonomy. -/
def ExactMinimumStatement : Prop :=
  ∀ (E : Matrix ι κ ℂ) (Γ : Matrix κ κ ℂ),
    Eᴴ * E = 1 → Γ ∈ unitary (Matrix κ κ ℂ) →
    Fintype.card κ < Fintype.card ι →
    IsLeast (lengthSqSet E Γ)
      (candidateSq (Fintype.card ι - Fintype.card κ) (nonunitPhases Γ))



/-- A phase in the half-open logarithm interval is recovered from its unitary eigenvalue. -/
theorem phaseParameter_neg_phase {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    phaseParameter (Isoholonomic.SpectralPhaseGrouping.phase (-q)) = q := by
  let z := Isoholonomic.SpectralPhaseGrouping.phase (-q)
  let p := phaseParameter z
  have hp0 : 0 ≤ p := Int.fract_nonneg _
  have hp1 : p < 1 := Int.fract_lt_one _
  have hz : ‖z‖ = 1 := by
    simp [z, Isoholonomic.SpectralPhaseGrouping.phase, Complex.norm_exp, Complex.mul_re]
  have hzp : Isoholonomic.SpectralPhaseGrouping.phase (-p) = z := by
    rw [← IsoholonomicSpectrum.exp_spectralAngle hz]
    unfold Isoholonomic.SpectralPhaseGrouping.phase
    congr 1
    push_cast
    change -(p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      -(2 * (Real.pi : ℂ) * Complex.I) * (p : ℂ)
    ring
  obtain ⟨k, hk⟩ :=
    (Isoholonomic.SpectralPhaseGrouping.phase_eq_iff_exists_int (-p) (-q)).mp hzp
  have hk0 : (-1 : ℤ) < k := by
    have h : (-1 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast h
  have hk1 : k < (1 : ℤ) := by
    have h : (k : ℝ) < 1 := by linarith
    exact_mod_cast h
  have hkz : k = 0 := by omega
  change p = q
  simp only [hkz, Int.cast_zero, add_zero] at hk
  exact neg_injective hk

/-- The sorted active phases of a verified spectral presentation are the canonical list. -/
theorem nonunitPhases_of_roots (Γ : Matrix κ κ ℂ) {m : ℕ} (q : Fin m → ℝ)
    (horder : Monotone q) (hq : ∀ i, 0 < q i ∧ q i < 1)
    (hroots : Γ.charpoly.roots = Multiset.replicate (Fintype.card κ - m) (1 : ℂ) +
      Finset.univ.val.map (fun j : Fin m => IsoholonomicWitness.E (-(2 * Real.pi * q j)) 1)) :
    nonunitPhases Γ = List.ofFn q := by
  have hmap (j : Fin m) :
      phaseParameter (IsoholonomicWitness.E (-(2 * Real.pi * q j)) 1) = q j := by
    rw [show IsoholonomicWitness.E (-(2 * Real.pi * q j)) 1 =
        Isoholonomic.SpectralPhaseGrouping.phase (-q j) by
      rw [IsoholonomicWitness.E_eq, Isoholonomic.SpectralPhaseGrouping.phase]
      push_cast
      congr 1
      ring]
    exact phaseParameter_neg_phase (hq j).1.le (hq j).2
  have hOne : phaseParameter (1 : ℂ) = 0 := by simp [phaseParameter]
  have hMulti : ((Γ.charpoly.roots.map phaseParameter).filter fun x => x ≠ 0) =
      (↑(List.ofFn q) : Multiset ℝ) := by
    have hzeros :
        ((Multiset.replicate (Fintype.card κ - m) (0 : ℝ)).filter fun x => x ≠ 0) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro x hx
      obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hx
      simp
    rw [hroots, Multiset.map_add, Multiset.map_replicate, hOne, Multiset.filter_add,
      hzeros, zero_add, Multiset.map_map]
    rw [show phaseParameter ∘ (fun j : Fin m =>
      IsoholonomicWitness.E (-(2 * Real.pi * q j)) 1) = q from funext hmap]
    rw [Multiset.filter_eq_self.mpr]
    · exact Fin.univ_val_map q
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
      exact ne_of_gt (hq i).1
  have hperm : (nonunitPhases Γ).Perm (List.ofFn q) := by
    apply Multiset.coe_eq_coe.mp
    rw [nonunitPhases, Multiset.sort_eq, hMulti]
  exact hperm.eq_of_pairwise'
    (Multiset.pairwise_sort _ _) (List.pairwise_ofFn.mpr fun i j hij => horder hij.le)

end Isoholonomic.ExactLength

#print axioms Isoholonomic.ExactLength.nonunitPhases_of_roots

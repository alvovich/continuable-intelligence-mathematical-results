import Isoholonomic.Frames.IsoholonomicBridge
import Isoholonomic.Frames.IsoholonomicArguments
import Mathlib.Analysis.Calculus.MeanValue

/-! # Independence of the frame and of the lift

The dimension-gap theorem reads the gate as the matrix
`holonomy F = (F 0)ᴴ F 1` in the initial frame of one chosen horizontal lift. This module shows
that every quantity of the gap theorem depends on the curve of projections alone:

* `sigma_congr`, `isoBoundSq_congr`, `unitCount_congr`, `absArgs_congr`: the margin, the source's
  bound and the count of 1s depend on the characteristic polynomial of the gate only;
* `charpoly_conj`: conjugation by a unitary keeps the characteristic polynomial;
* `horizontalLoop_frame_change`, `holonomy_frame_change`: a constant unitary change of frame
  conjugates the gate;
* `lifts_differ_by_unitary`: two horizontal lifts of one curve of projections
  differ by a constant unitary, so their gates are unitarily conjugate
  (`charpoly_holonomy_eq`);
* `transport_intertwines`: the operator `F 1 (F 0)ᴴ` (the source's `Π_τ = F_τ F†`)
  acts on the initial frame through the matrix `holonomy F`;
* `holonomy_eq_one_of_card_eq`: when `N = n` every loop has holonomy `1`. -/

namespace Isoholonomic.Frames.IsoholonomicInvariance

open Matrix Set IsoholonomicSpectrum IsoholonomicBridge IsoholonomicArguments
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-! ### Dependence on the characteristic polynomial only -/

theorem absArgs_congr {Γ Γ' : Matrix κ κ ℂ} (h : Γ.charpoly = Γ'.charpoly) :
    absArgs Γ = absArgs Γ' := by
  rw [absArgs, absArgs, h]

theorem unitCount_congr {Γ Γ' : Matrix κ κ ℂ} (h : Γ.charpoly = Γ'.charpoly) :
    unitCount Γ = unitCount Γ' := by
  rw [unitCount, unitCount, h]

theorem isoBoundSq_congr {Γ Γ' : Matrix κ κ ℂ} (h : Γ.charpoly = Γ'.charpoly) :
    isoBoundSq Γ = isoBoundSq Γ' := by
  rw [isoBoundSq_eq_absArgs, isoBoundSq_eq_absArgs, absArgs_congr h]

theorem sigma_congr {Γ Γ' : Matrix κ κ ℂ} (hΓ : Γ ∈ unitary (Matrix κ κ ℂ))
    (hΓ' : Γ' ∈ unitary (Matrix κ κ ℂ)) (h : Γ.charpoly = Γ'.charpoly) (N : ℕ) :
    sigma Γ N = sigma Γ' N := by
  rw [sigma_eq_sorted Γ hΓ, sigma_eq_sorted Γ' hΓ', absArgs_congr h]

theorem charpoly_conj (Γ : Matrix κ κ ℂ) {U : Matrix κ κ ℂ} (hU : U ∈ unitary (Matrix κ κ ℂ)) :
    (Uᴴ * Γ * U).charpoly = Γ.charpoly := by
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one]

/-! ### Change of frame -/

section Loop

variable {Q Q' : ℝ → Matrix ι ι ℂ} {F F' G G' : ℝ → Matrix ι κ ℂ}

theorem horizontalLoop_frame_change (hL : HorizontalLoop Q Q' F F') {U : Matrix κ κ ℂ}
    (hU : U ∈ unitary (Matrix κ κ ℂ)) :
    HorizontalLoop Q Q' (fun t => F t * U) (fun t => F' t * U) := by
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hUU' : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  refine ⟨hL.hasDeriv_Q, hL.continuous_Q', ?_, ?_, ?_, ?_, hL.closed⟩
  · intro t ht r i
    have h := hasDerivWithinAt_mul (B := fun _ => U) (B' := 0) (hL.hasDeriv_F t ht)
      (fun i k => hasDerivWithinAt_const _ _ _) r i
    exact h.congr_deriv (by rw [Matrix.mul_zero, add_zero])
  · intro t ht
    show Q t = F t * U * (F t * U)ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul]
    exact hL.lift t ht
  · intro t ht
    show (F t * U)ᴴ * (F t * U) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F t)ᴴ, hL.frame t ht,
      Matrix.one_mul, hUU']
  · intro t ht
    show (F t * U)ᴴ * (F' t * U) = 0
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F t)ᴴ,
      hL.horizontal t ht, Matrix.zero_mul, Matrix.mul_zero]

omit [DecidableEq κ] in
theorem holonomy_frame_change (F : ℝ → Matrix ι κ ℂ) (U : Matrix κ κ ℂ) :
    holonomy (fun t => F t * U) = Uᴴ * holonomy F * U := by
  change (F 0 * U)ᴴ * (F 1 * U) = Uᴴ * ((F 0)ᴴ * F 1) * U
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The source's `Π_τ = F_τ F†` acts on the initial frame through the matrix `holonomy F`. -/
theorem transport_intertwines (hL : HorizontalLoop Q Q' F F') :
    F 1 * (F 0)ᴴ * F 0 = F 0 * holonomy F := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [Matrix.mul_assoc, hL.frame 0 h0, Matrix.mul_one]
  exact hL.final_eq

theorem const_of_deriv_zero {f : ℝ → ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Icc 0 1) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = f 0 :=
  constant_of_has_deriv_right_zero (fun t ht => (h t ht).continuousWithinAt) fun x hx =>
    ((h x ⟨hx.1, hx.2.le⟩).mono (Icc_subset_Icc_left hx.1)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE hx.2)

/-- Two horizontal lifts of the same curve of projections differ by a constant unitary. -/
theorem lifts_differ_by_unitary (hF : HorizontalLoop Q Q' F F')
    (hG : HorizontalLoop Q Q' G G') :
    ∃ U ∈ unitary (Matrix κ κ ℂ), (∀ t ∈ Icc (0 : ℝ) 1, G t = F t * U) ∧
      holonomy G = Uᴴ * holonomy F * U := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hGF : ∀ t ∈ Icc (0 : ℝ) 1, F t * ((F t)ᴴ * G t) = G t := fun t ht => by
    rw [← Matrix.mul_assoc, ← hF.lift t ht, hG.lift t ht, Matrix.mul_assoc, hG.frame t ht,
      Matrix.mul_one]
  have hFG : ∀ t ∈ Icc (0 : ℝ) 1, (F t)ᴴ * G t * (G t)ᴴ = (F t)ᴴ := fun t ht => by
    rw [Matrix.mul_assoc, ← hG.lift t ht, hF.lift t ht, ← Matrix.mul_assoc, hF.frame t ht,
      Matrix.one_mul]
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, (F' t)ᴴ * G t + (F t)ᴴ * G' t = 0 := fun t ht => by
    have e1 : (F' t)ᴴ * G t = 0 := by
      rw [← hGF t ht, ← Matrix.mul_assoc, conjTranspose_eq_zero_of (hF.horizontal t ht),
        Matrix.zero_mul]
    have e2 : (F t)ᴴ * G' t = 0 := by
      rw [← hFG t ht, Matrix.mul_assoc, hG.horizontal t ht, Matrix.mul_zero]
    rw [e1, e2, add_zero]
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, (F t)ᴴ * G t = (F 0)ᴴ * G 0 := by
    intro t ht
    ext r k
    refine const_of_deriv_zero (f := fun u => ((F u)ᴴ * G u) r k) (fun x hx => ?_) t ht
    have h := hasDerivWithinAt_mul (hasDerivWithinAt_conjTranspose (hF.hasDeriv_F x hx))
      (hG.hasDeriv_F x hx) r k
    rw [hzero x hx] at h
    exact h
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix κ κ ℂ, (F 0)ᴴ * G 0 = U := ⟨_, rfl⟩
  have hGt : ∀ t ∈ Icc (0 : ℝ) 1, G t = F t * U := fun t ht => by
    rw [← hUdef, ← hconst t ht, hGF t ht]
  refine ⟨U, ?_, hGt, ?_⟩
  · rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, ← hUdef, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F 0), ← hF.lift 0 h0, hG.lift 0 h0,
        Matrix.mul_assoc, hG.frame 0 h0, Matrix.mul_one, hG.frame 0 h0]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (G 0), ← hG.lift 0 h0, hF.lift 0 h0,
        Matrix.mul_assoc, hF.frame 0 h0, Matrix.mul_one, hF.frame 0 h0]
  · rw [holonomy, holonomy, hGt 0 h0, hGt 1 h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- The gates of two horizontal lifts of one curve have the same characteristic polynomial. -/
theorem charpoly_holonomy_eq (hF : HorizontalLoop Q Q' F F')
    (hG : HorizontalLoop Q Q' G G') : (holonomy G).charpoly = (holonomy F).charpoly := by
  obtain ⟨U, hU, -, hhol⟩ := lifts_differ_by_unitary hF hG
  rw [hhol, charpoly_conj _ hU]

/-- When the ambient dimension equals the rank, every loop has trivial holonomy. -/
theorem holonomy_eq_one_of_card_eq (hL : HorizontalLoop Q Q' F F')
    (hcard : Fintype.card ι = Fintype.card κ) : holonomy F = 1 := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, F' t = 0 := fun t ht => by
    have hFF : F t * (F t)ᴴ = 1 :=
      (Matrix.mul_eq_one_comm_of_card_eq (A := F t) (B := (F t)ᴴ) (eq := hcard)).mpr
        (hL.frame t ht)
    rw [← Matrix.one_mul (F' t), ← hFF, Matrix.mul_assoc, hL.horizontal t ht, Matrix.mul_zero]
  have hconst : F 1 = F 0 := by
    ext r i
    refine const_of_deriv_zero (f := fun u => F u r i) (fun x hx => ?_) 1 h1
    have h := hL.hasDeriv_F x hx r i
    rw [hzero x hx] at h
    exact h
  rw [holonomy, hconst, hL.frame 0 h0]

end Loop

end

end Isoholonomic.Frames.IsoholonomicInvariance

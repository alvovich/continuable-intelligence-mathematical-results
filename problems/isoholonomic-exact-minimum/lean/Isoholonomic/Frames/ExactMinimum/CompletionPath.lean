import Isoholonomic.Frames.ExactMinimum.Completion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Pathwise ambient completion of a horizontal loop
-/

noncomputable section

namespace Isoholonomic.CompletionPath

open Matrix Set
open Isoholonomic.Frames.IsoholonomicBridge

variable {ι : Type*} [Fintype ι]

/-- Entrywise form of the left ambient differential equation. -/
def LeftEquation {ρ : Type*} (K : ℝ → Matrix ι ι ℂ) (G : ℝ → Matrix ι ρ ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
    HasDerivWithinAt (fun s => G s i j) ((K t * G t) i j) (Icc 0 1) t

private theorem eq_of_entry_deriv_zero {f : ℝ → ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Icc 0 1) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t = f 0 := by
  have hbound := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun _ => (0 : ℝ →L[ℝ] ℂ)) (C := 0)
    (fun s hs => by simpa using (h s hs).hasFDerivWithinAt)
    (fun _ _ => by simp) (left_mem_Icc.mpr zero_le_one) ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hbound

/-- Two solutions to the same skew left equation have constant mixed Gram matrix. -/
theorem mixed_gram_constant {ρ σ : Type*}
    (K : ℝ → Matrix ι ι ℂ) (U : ℝ → Matrix ι ρ ℂ) (G : ℝ → Matrix ι σ ℂ)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (K t)ᴴ = -K t)
    (hU : LeftEquation K U) (hG : LeftEquation K G) (t : ℝ) (ht : t ∈ Icc 0 1) :
    (U t)ᴴ * G t = (U 0)ᴴ * G 0 := by
  ext i j
  apply eq_of_entry_deriv_zero _ t ht
  intro s hs
  have hd := hasDerivWithinAt_mul (A := fun x => (U x)ᴴ) (B := G)
    (hasDerivWithinAt_conjTranspose (hU s hs)) (hG s hs) i j
  refine hd.congr_deriv ?_
  have hz : (K s * U s)ᴴ * G s + (U s)ᴴ * (K s * G s) = 0 := by
    rw [conjTranspose_mul, hK s hs, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      neg_add_cancel]
  rw [hz]
  rfl

/-- A first-column restriction commutes with left matrix evolution. -/
theorem leftEquation_toCols₁ {ρ σ : Type*}
    (K : ℝ → Matrix ι ι ℂ) (U : ℝ → Matrix ι (ρ ⊕ σ) ℂ)
    (hU : LeftEquation K U) : LeftEquation K (fun s => (U s).toCols₁) := by
  intro t ht i j
  exact hU t ht i (Sum.inl j)

/-- A right-unitary ambient solution reproduces the first columns of any smaller
solution with matching initial data. -/
theorem toCols₁_eq_of_left_equation {ρ σ : Type*}
    [Fintype ρ] [Fintype σ] [DecidableEq ι]
    (K : ℝ → Matrix ι ι ℂ) (U : ℝ → Matrix ι (ρ ⊕ σ) ℂ)
    (F : ℝ → Matrix ι ρ ℂ)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (K t)ᴴ = -K t)
    (hU : LeftEquation K U) (hF : LeftEquation K F)
    (hUright : ∀ t ∈ Icc (0 : ℝ) 1, U t * (U t)ᴴ = 1)
    (h0 : (U 0).toCols₁ = F 0) (t : ℝ) (ht : t ∈ Icc 0 1) :
    (U t).toCols₁ = F t := by
  have hcols := mixed_gram_constant K U (fun s => (U s).toCols₁) hK hU
    (leftEquation_toCols₁ K U hU) t ht
  have hframe := mixed_gram_constant K U F hK hU hF t ht
  have heq : (U t)ᴴ * (U t).toCols₁ = (U t)ᴴ * F t := by
    rw [hcols, hframe, h0]
  have h := congrArg (fun X : Matrix (ρ ⊕ σ) ρ ℂ => U t * X) heq
  simpa only [← Matrix.mul_assoc, hUright t ht, Matrix.one_mul] using h

/-- The ambient skew generator associated with a horizontal frame velocity. -/
def ambientGenerator {ρ : Type*} [Fintype ρ]
    (F D : ℝ → Matrix ι ρ ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  D t * (F t)ᴴ - F t * (D t)ᴴ

/-- A left trajectory with an isometric initial value stays isometric. -/
theorem leftEquation_isometry {ρ : Type*} [DecidableEq ρ]
    (K : ℝ → Matrix ι ι ℂ) (U : ℝ → Matrix ι ρ ℂ)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (K t)ᴴ = -K t)
    (hU : LeftEquation K U) (h0 : (U 0)ᴴ * U 0 = 1) (t : ℝ) (ht : t ∈ Icc 0 1) :
    (U t)ᴴ * U t = 1 :=
  (mixed_gram_constant K U U hK hU hU t ht).trans h0

/-- Conjugating the generator by the current frame gives the equivalent body equation. -/
theorem right_equation_of_left {ρ : Type*} [Fintype ρ] [DecidableEq ι]
    (K : ℝ → Matrix ι ι ℂ) (U : ℝ → Matrix ι ρ ℂ)
    (hU : LeftEquation K U) (hUright : ∀ t ∈ Icc (0 : ℝ) 1, U t * (U t)ᴴ = 1)
    (t : ℝ) (ht : t ∈ Icc 0 1) (i : ι) (j : ρ) :
    HasDerivWithinAt (fun s => U s i j)
      ((U t * ((U t)ᴴ * K t * U t)) i j) (Icc 0 1) t := by
  have h : U t * ((U t)ᴴ * K t * U t) = K t * U t := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUright t ht, Matrix.one_mul]
  rw [h]
  exact hU t ht i j

section HorizontalLoop

variable {κ δ : Type*} [Fintype κ] [Fintype δ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq δ]
variable {P P' : ℝ → Matrix ι ι ℂ} {F D : ℝ → Matrix ι κ ℂ}

omit [Fintype δ] [DecidableEq ι] [DecidableEq δ] in
/-- The prescribed generator is skew and evolves the original horizontal lift. -/
theorem horizontal_generator_path (hL : HorizontalLoop P P' F D) :
    (∀ t ∈ Icc (0 : ℝ) 1, (ambientGenerator F D t)ᴴ = -ambientGenerator F D t) ∧
      LeftEquation (ambientGenerator F D) F := by
  have hgen (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    Completion.horizontal_generator (F t) (D t) (hL.frame t ht) (hL.horizontal t ht)
  constructor
  · intro t ht
    obtain ⟨hK, hskew, _, _⟩ := hgen t ht
    rw [hK] at hskew
    exact hskew
  · intro t ht i j
    obtain ⟨hK, _, _, hKF⟩ := hgen t ht
    rw [hK] at hKF
    rw [show ambientGenerator F D t * F t = D t from hKF]
    exact hL.hasDeriv_F t ht i j

/-- An initially completed left trajectory keeps the original horizontal frame as its
first columns and has zero diagonal body blocks. -/
theorem horizontal_completion_body_blocks (hL : HorizontalLoop P P' F D)
    (U : ℝ → Matrix ι (κ ⊕ δ) ℂ)
    (hU : LeftEquation (ambientGenerator F D) U)
    (hUright : ∀ t ∈ Icc (0 : ℝ) 1, U t * (U t)ᴴ = 1)
    (hUleft : ∀ t ∈ Icc (0 : ℝ) 1, (U t)ᴴ * U t = 1)
    (h0 : (U 0).toCols₁ = F 0) (t : ℝ) (ht : t ∈ Icc 0 1) :
    (U t).toCols₁ = F t ∧
      ((U t)ᴴ * ambientGenerator F D t * U t).toBlocks₁₁ = 0 ∧
      ((U t)ᴴ * ambientGenerator F D t * U t).toBlocks₂₂ = 0 := by
  obtain ⟨hskew, hF⟩ := horizontal_generator_path hL
  have hcol := toCols₁_eq_of_left_equation (ambientGenerator F D) U F hskew hU hF
    hUright h0 t ht
  let C := (U t).toCols₂
  have hsplit : U t = Matrix.fromCols (F t) C := by
    rw [← hcol]
    exact (Matrix.fromCols_toCols (U t)).symm
  have horth := hUleft t ht
  rw [hsplit, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    ← Matrix.fromBlocks_one] at horth
  obtain ⟨_, hFC, hCF, _⟩ := Matrix.fromBlocks_inj.mp horth
  let K := ambientGenerator F D t
  have hblocks :
      (U t)ᴴ * K * U t =
        fromBlocks ((F t)ᴴ * (K * F t)) ((F t)ᴴ * (K * C))
          (Cᴴ * (K * F t)) (Cᴴ * (K * C)) := by
    rw [hsplit, Matrix.mul_assoc, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.mul_fromCols, fromRows_mul_fromCols]
  obtain ⟨hK, _, _, hKF⟩ :=
    Completion.horizontal_generator (F t) (D t) (hL.frame t ht) (hL.horizontal t ht)
  rw [hK] at hKF
  have hKF' : K * F t = D t := hKF
  have hKC : K * C = -(F t * ((D t)ᴴ * C)) := by
    dsimp only [K, ambientGenerator]
    rw [Matrix.sub_mul, Matrix.mul_assoc (D t), hFC, Matrix.mul_zero, zero_sub,
      Matrix.mul_assoc]
  have hbot : Cᴴ * (K * C) = 0 := by
    rw [hKC, Matrix.mul_neg, ← Matrix.mul_assoc, hCF, Matrix.zero_mul, neg_zero]
  have htop : (F t)ᴴ * (K * F t) = 0 := by
    rw [hKF']
    exact hL.horizontal t ht
  refine ⟨hcol, ?_, ?_⟩
  · change ((U t)ᴴ * K * U t).toBlocks₁₁ = 0
    rw [hblocks]
    exact htop
  · change ((U t)ᴴ * K * U t).toBlocks₂₂ = 0
    rw [hblocks]
    exact hbot

omit [DecidableEq ι] in
/-- Matching initial columns and unitary initial completion suffice for the block conclusion. -/
theorem horizontal_completion_body_blocks_from_initial (hL : HorizontalLoop P P' F D)
    (U : ℝ → Matrix ι (κ ⊕ δ) ℂ)
    (hU : LeftEquation (ambientGenerator F D) U)
    (hcard : Fintype.card ι = Fintype.card (κ ⊕ δ))
    (hU₀ : (U 0)ᴴ * U 0 = 1)
    (h0 : (U 0).toCols₁ = F 0) (t : ℝ) (ht : t ∈ Icc 0 1) :
    (U t).toCols₁ = F t ∧
      ((U t)ᴴ * ambientGenerator F D t * U t).toBlocks₁₁ = 0 ∧
      ((U t)ᴴ * ambientGenerator F D t * U t).toBlocks₂₂ = 0 := by
  classical
  have hleft := leftEquation_isometry (ambientGenerator F D) U
    (horizontal_generator_path hL).1 hU hU₀
  have hright (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : U s * (U s)ᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq ι (κ ⊕ δ) ℂ hcard).mpr (hleft s hs)
  exact horizontal_completion_body_blocks hL U hU hright hleft h0 t ht

omit [Fintype δ] [DecidableEq ι] in
/-- A closed subspace path makes the completed endpoint block diagonal, with
the original gate as its first block. -/
theorem horizontal_completion_endpoint_blocks (hL : HorizontalLoop P P' F D)
    (U₀ U₁ : Matrix ι (κ ⊕ δ) ℂ)
    (h0 : U₀.toCols₁ = F 0) (h1 : U₁.toCols₁ = F 1)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) :
    (U₀ᴴ * U₁).toBlocks₁₁ = holonomy F ∧
      (U₀ᴴ * U₁).toBlocks₁₂ = 0 ∧ (U₀ᴴ * U₁).toBlocks₂₁ = 0 := by
  let C₀ := U₀.toCols₂
  let C₁ := U₁.toCols₂
  have hsplit₀ : U₀ = fromCols (F 0) C₀ := by rw [← h0]; exact (fromCols_toCols U₀).symm
  have hsplit₁ : U₁ = fromCols (F 1) C₁ := by rw [← h1]; exact (fromCols_toCols U₁).symm
  have hU₀' := hU₀
  have hU₁' := hU₁
  rw [hsplit₀, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    ← Matrix.fromBlocks_one] at hU₀'
  rw [hsplit₁, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    ← Matrix.fromBlocks_one] at hU₁'
  obtain ⟨_, _, hCF₀, _⟩ := fromBlocks_inj.mp hU₀'
  obtain ⟨_, hFC₁, _, _⟩ := fromBlocks_inj.mp hU₁'
  have hp₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hp₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hproj : F 0 * (F 0)ᴴ = F 1 * (F 1)ᴴ := by
    rw [← hL.lift 0 hp₀, ← hL.lift 1 hp₁, hL.closed]
  have hFC : (F 0)ᴴ * C₁ = 0 := by
    calc
      (F 0)ᴴ * C₁ = (F 0)ᴴ * (F 0 * (F 0)ᴴ) * C₁ := by
        rw [← Matrix.mul_assoc (F 0)ᴴ, hL.frame 0 hp₀, Matrix.one_mul]
      _ = 0 := by rw [hproj, Matrix.mul_assoc, Matrix.mul_assoc (F 1), hFC₁,
        Matrix.mul_zero, Matrix.mul_zero]
  have hCF : C₀ᴴ * F 1 = 0 := by
    rw [hL.final_eq, ← Matrix.mul_assoc, hCF₀, Matrix.zero_mul]
  rw [hsplit₀, hsplit₁, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols]
  exact ⟨rfl, hFC, hCF⟩

end HorizontalLoop

#print axioms mixed_gram_constant
#print axioms toCols₁_eq_of_left_equation
#print axioms horizontal_generator_path
#print axioms horizontal_completion_body_blocks
#print axioms horizontal_completion_body_blocks_from_initial
#print axioms horizontal_completion_endpoint_blocks

end Isoholonomic.CompletionPath

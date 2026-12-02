import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.RealDeriv

open Matrix

namespace OjaSubspaceTracking

variable {d r s : Type*} [Fintype d] [Fintype r] [Fintype s]

/-- The derivative is specified entry by entry, using real time. -/
def EntryDerivative {m n : Type*} (f : ℝ → Matrix m n ℂ) (v : Matrix m n ℂ)
    (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun u ↦ f u i j) (v i j) t

theorem EntryDerivative.add {m n : Type*} {f g : ℝ → Matrix m n ℂ}
    {v w : Matrix m n ℂ} {t : ℝ} (hf : EntryDerivative f v t)
    (hg : EntryDerivative g w t) :
    EntryDerivative (fun u ↦ f u + g u) (v + w) t :=
  fun i j ↦ (hf i j).add (hg i j)

theorem EntryDerivative.mul {m n p : Type*} [Fintype n]
    {f : ℝ → Matrix m n ℂ} {g : ℝ → Matrix n p ℂ}
    {v : Matrix m n ℂ} {w : Matrix n p ℂ} {t : ℝ}
    (hf : EntryDerivative f v t) (hg : EntryDerivative g w t) :
    EntryDerivative (fun u ↦ f u * g u) (v * g t + f t * w) t := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun k _ ↦ (hf i k).mul (hg k j))

theorem EntryDerivative.conjTranspose {m n : Type*} {f : ℝ → Matrix m n ℂ}
    {v : Matrix m n ℂ} {t : ℝ} (hf : EntryDerivative f v t) :
    EntryDerivative (fun u ↦ (f u)ᴴ) vᴴ t :=
  fun i j ↦ Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hf j i)

theorem EntryDerivative.sub {m n : Type*} {f g : ℝ → Matrix m n ℂ}
    {v w : Matrix m n ℂ} {t : ℝ} (hf : EntryDerivative f v t)
    (hg : EntryDerivative g w t) :
    EntryDerivative (fun u ↦ f u - g u) (v - w) t :=
  fun i j ↦ (hf i j).sub (hg i j)

theorem EntryDerivative.unique {m n : Type*} {f : ℝ → Matrix m n ℂ}
    {v w : Matrix m n ℂ} {t : ℝ} (hv : EntryDerivative f v t)
    (hw : EntryDerivative f w t) : v = w := by
  ext i j
  exact (hv i j).unique (hw i j)

theorem entryDerivative_zero_imp_constant {m n : Type*}
    {f : ℝ → Matrix m n ℂ} {a b : ℝ}
    (h : ∀ t ∈ Set.Icc a b, EntryDerivative f 0 t) {t : ℝ}
    (ht : t ∈ Set.Icc a b) : f t = f a := by
  ext i j
  have hle := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ f u i j) (f' := fun _ ↦ (0 : ℂ)) (C := 0)
    (fun u hu ↦ (h u hu i j).hasDerivWithinAt) (fun _ _ ↦ norm_zero.le)
    ⟨le_rfl, ht.1.trans ht.2⟩ ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hle))

section Square

/-- Right change of frame removes the vertical term in the Oja equation. -/
theorem oja_linear_lift [DecidableEq d] {A : Matrix d d ℂ} {U : ℝ → Matrix d r ℂ}
    {S : ℝ → Matrix r r ℂ} {t : ℝ}
    (hU : EntryDerivative U ((1 - U t * (U t)ᴴ) * A * U t) t)
    (hS : EntryDerivative S ((U t)ᴴ * A * U t * S t) t) :
    EntryDerivative (fun u ↦ U u * S u) (A * (U t * S t)) t := by
  convert hU.mul hS using 1
  simp only [Matrix.sub_mul, Matrix.mul_assoc, one_mul]
  abel

/-- The Stiefel defect evolves by a homogeneous linear equation. -/
theorem oja_gram_defect [DecidableEq d] [DecidableEq r] {A : Matrix d d ℂ}
    {U : ℝ → Matrix d r ℂ} {t : ℝ}
    (hU : EntryDerivative U ((1 - U t * (U t)ᴴ) * A * U t) t) :
    let G := (U t)ᴴ * U t - 1
    let H := (U t)ᴴ * A * U t
    EntryDerivative (fun u ↦ (U u)ᴴ * U u - 1) (-G * H - Hᴴ * G) t := by
  dsimp only
  have hI : EntryDerivative (fun _ ↦ (1 : Matrix r r ℂ)) 0 t :=
    fun i j ↦ hasDerivAt_const t _
  convert (hU.conjTranspose.mul hU).sub hI using 1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul,
    Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, sub_zero]
  abel

omit [Fintype d] in
/-- An invertible right factor preserves the column space. -/
theorem columnSpace_mul_of_right_inverse [DecidableEq r] {Y : Matrix d r ℂ} {S Q : Matrix r r ℂ}
    (hSQ : S * Q = 1) : Set.range (Y * S).mulVec = Set.range Y.mulVec := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨S.mulVec x, Matrix.mulVec_mulVec x Y S⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Q.mulVec x, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hSQ, Matrix.mul_one]

omit [Fintype r] in
/-- Differentiating the exact moving-frame identity gives its connection term. -/
theorem moving_frame_equation [DecidableEq d] {Y W : ℝ → Matrix d r ℂ}
    {P : ℝ → Matrix d d ℂ} {A D J P' : Matrix d d ℂ} {W' : Matrix d r ℂ} {t : ℝ}
    (hP : EntryDerivative P P' t)
    (hW : EntryDerivative W W' t)
    (hY : EntryDerivative Y (A * Y t) t)
    (hYW : Y = fun u ↦ P u * W u)
    (hJP : J * P t = 1) (hAP : A * P t = P t * D) :
    W' = (D - J * P') * W t := by
  have h := (hP.mul hW).unique (hYW ▸ hY)
  have h' := congrArg (fun X ↦ J * X) h
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, hJP, Matrix.one_mul] at h'
  have hAP' : J * A * P t = D := by rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hJP, one_mul]
  rw [hAP'] at h'
  rw [Matrix.sub_mul]
  exact eq_sub_of_add_eq' h'

end Square

section Graph

/-- Exact graph dynamics for a linear system in two blocks. -/
def graphField (A : Matrix r r ℂ) (B : Matrix r s ℂ)
    (C : Matrix s r ℂ) (D : Matrix s s ℂ) (Z : Matrix s r ℂ) :
    Matrix s r ℂ :=
  C + D * Z - Z * A - Z * B * Z

/-- Product reconstruction from a graph solution and its leading linear factor. -/
theorem graph_reconstruct {T : ℝ → Matrix r r ℂ} {Z : ℝ → Matrix s r ℂ}
    {A : Matrix r r ℂ} {B : Matrix r s ℂ} {C : Matrix s r ℂ}
    {D : Matrix s s ℂ} {t : ℝ}
    (hT : EntryDerivative T ((A + B * Z t) * T t) t)
    (hZ : EntryDerivative Z (graphField A B C D (Z t)) t) :
    EntryDerivative (fun u ↦ Z u * T u) (C * T t + D * (Z t * T t)) t := by
  convert hZ.mul hT using 1
  simp only [graphField, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- The block equations give the graph equation wherever the leading block is invertible. -/
theorem graph_equation [DecidableEq r] {T : ℝ → Matrix r r ℂ} {Z V : ℝ → Matrix s r ℂ}
    {A : Matrix r r ℂ} {B : Matrix r s ℂ} {C : Matrix s r ℂ}
    {D : Matrix s s ℂ} {Z' : Matrix s r ℂ} {Q : Matrix r r ℂ} {t : ℝ}
    (hT : EntryDerivative T (A * T t + B * V t) t)
    (hV : EntryDerivative V (C * T t + D * V t) t)
    (hZ : EntryDerivative Z Z' t)
    (hVZT : V = fun u ↦ Z u * T u) (hTQ : T t * Q = 1) :
    Z' = graphField A B C D (Z t) := by
  have hT' : EntryDerivative T ((A + B * Z t) * T t) t := by
    simpa only [hVZT, Matrix.add_mul, Matrix.mul_assoc] using hT
  have h := (hZ.mul hT').unique (hVZT ▸ hV)
  have hh := congrArg (fun X ↦ X * Q) h
  simp only [Matrix.add_mul, Matrix.mul_assoc, hTQ, Matrix.mul_one] at hh
  rw [eq_sub_of_add_eq hh]
  simp only [graphField, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- The left-inverse product has zero derivative when evolved by the inverse equation. -/
theorem inverse_product_derivative {T H : ℝ → Matrix r r ℂ}
    {M : Matrix r r ℂ} {t : ℝ}
    (hT : EntryDerivative T (M * T t) t)
    (hH : EntryDerivative H (-(H t * M)) t) :
    EntryDerivative (fun u ↦ H u * T u) 0 t := by
  convert hH.mul hT using 1
  noncomm_ring

/-- The inverse equation preserves the leading block's initial left inverse on an interval. -/
theorem leading_left_inverse [DecidableEq r] {T H : ℝ → Matrix r r ℂ} (M : ℝ → Matrix r r ℂ)
    {a b : ℝ} (h0 : H a * T a = 1)
    (hT : ∀ t ∈ Set.Icc a b, EntryDerivative T (M t * T t) t)
    (hH : ∀ t ∈ Set.Icc a b, EntryDerivative H (-(H t * M t)) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : H t * T t = 1 := by
  rw [← h0]
  exact entryDerivative_zero_imp_constant (fun u hu ↦
    inverse_product_derivative (hT u hu) (hH u hu)) ht

/-- The leading block stays invertible if its initial inverse is evolved by the inverse equation. -/
theorem leading_two_sided_inverse [DecidableEq r] {T H : ℝ → Matrix r r ℂ}
    (M : ℝ → Matrix r r ℂ) {a b : ℝ} (h0 : H a * T a = 1)
    (hT : ∀ t ∈ Set.Icc a b, EntryDerivative T (M t * T t) t)
    (hH : ∀ t ∈ Set.Icc a b, EntryDerivative H (-(H t * M t)) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : H t * T t = 1 ∧ T t * H t = 1 :=
  ⟨leading_left_inverse M h0 hT hH ht,
    mul_eq_one_comm.mp (leading_left_inverse M h0 hT hH ht)⟩

end Graph

end OjaSubspaceTracking

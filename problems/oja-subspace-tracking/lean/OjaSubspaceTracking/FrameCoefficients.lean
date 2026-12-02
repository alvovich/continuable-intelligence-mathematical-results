import OjaSubspaceTracking.ChartAssembly

namespace OjaSubspaceTracking

open Matrix Set
open scoped Matrix.Norms.Frobenius

noncomputable section

variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

private theorem continuousOn_inverse {P : ℝ → Matrix (r ⊕ s) (r ⊕ s) ℂ} {a : ℝ}
    (hP : ContinuousOn P (Ici a)) (hI : ∀ t ≥ a, IsUnit (P t).det) :
    ContinuousOn (fun t ↦ (P t)⁻¹) (Ici a) := by
  intro t ht
  have h : ContinuousAt (Ring.inverse : ℂ → ℂ) (P t).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hI t ht).ne_zero
  exact (continuousAt_matrix_inv (P t) h).comp_continuousWithinAt (hP t ht)

private theorem ContinuousOn.matrixSubmatrix {X m n p q : Type*} [TopologicalSpace X]
    {S : Set X} {f : X → Matrix m n ℂ} (h : ContinuousOn f S) (i : p → m) (j : q → n) :
    ContinuousOn (fun x ↦ (f x).submatrix i j) S :=
  (continuous_id.matrix_submatrix i j).comp_continuousOn h

/-- The moving frame connection is exactly the inverse frame times its derivative. -/
def frameConnection (P P' : ℝ → Matrix (r ⊕ s) (r ⊕ s) ℂ) (t : ℝ) :=
  (P t)⁻¹ * P' t

/-- The initial leading block is the top part of the pulled-back initial frame. -/
def initialLeading (P : ℝ → Matrix (r ⊕ s) (r ⊕ s) ℂ)
    (a : ℝ) (U₀ : Matrix (r ⊕ s) r ℂ) : Matrix r r ℂ :=
  ((P a)⁻¹ * U₀).submatrix Sum.inl id

/-- The initial graph consists of the bottom block times the inverse leading block. -/
def initialGraph (P : ℝ → Matrix (r ⊕ s) (r ⊕ s) ℂ)
    (a : ℝ) (U₀ : Matrix (r ⊕ s) r ℂ) : Matrix s r ℂ :=
  ((P a)⁻¹ * U₀).submatrix Sum.inr id * (initialLeading P a U₀)⁻¹

/-- Actual global Oja trajectory and chart, with the original moving-frame data and sharp
Frobenius estimates. The block indices represent the given leading and trailing coordinates. -/
theorem global_moving_oja_chart
    (A P P' : ℝ → Matrix (r ⊕ s) (r ⊕ s) ℂ)
    (top : ℝ → r → ℂ) (bot : ℝ → s → ℂ)
    {a ε g k b R : ℝ} (hε : 0 < ε) (_hg : 0 < g) (hk : 0 ≤ k) (hb : 0 ≤ b) (hR : 0 < R)
    (hμ : 0 < g / ε - k * (2 + R)) (hin : b < (g / ε - k * (2 + R)) * R)
    (hcA : ContinuousOn A (Ici a)) (hcP' : ContinuousOn P' (Ici a))
    (hP : ∀ t ≥ a, EntryDerivative P (P' t) t)
    (hInv : ∀ t ≥ a, IsUnit (P t).det)
    (hDiag : ∀ t ≥ a, (P t)⁻¹ * A t * P t =
      fromBlocks (diagonal (top t)) 0 0 (diagonal (bot t)))
    (hgap : ∀ t ≥ a, ∀ i j, g ≤ (top t j - bot t i).re)
    (h11 : ∀ t ≥ a, ‖(frameConnection P P' t).toBlocks₁₁‖ ≤ k)
    (h12 : ∀ t ≥ a, ‖(frameConnection P P' t).toBlocks₁₂‖ ≤ k)
    (h21 : ∀ t ≥ a, ‖(frameConnection P P' t).toBlocks₂₁‖ ≤ b)
    (h22 : ∀ t ≥ a, ‖(frameConnection P P' t).toBlocks₂₂‖ ≤ k)
    (U₀ : Matrix (r ⊕ s) r ℂ) (hU₀ : U₀ᴴ * U₀ = 1)
    (hT₀ : IsUnit (initialLeading P a U₀).det) (hZ₀ : ‖initialGraph P a U₀‖ ≤ R) :
    ∃ U : ℝ → Matrix (r ⊕ s) r ℂ, ∃ Z : ℝ → Matrix s r ℂ,
      U a = U₀ ∧ Z a = initialGraph P a U₀ ∧
      ∀ t ≥ a,
        EntryDerivative U (ε⁻¹ • ((1 - U t * (U t)ᴴ) * A t * U t)) t ∧
        (U t)ᴴ * U t = 1 ∧ Set.range (U t).mulVec = Set.range (P t * stack 1 (Z t)).mulVec ∧
        ‖Z t‖ ≤ R ∧ ‖Z t‖ ≤
          Real.exp (-(g / ε - k * (2 + R)) * (t - a)) * ‖initialGraph P a U₀‖ +
          b / (g / ε - k * (2 + R)) * (1 - Real.exp (-(g / ε - k * (2 + R)) * (t - a))) := by
  let A' (t : ℝ) := ε⁻¹ • A t
  let T (t : ℝ) := ε⁻¹ • top t
  let V (t : ℝ) := ε⁻¹ • bot t
  let K := frameConnection P P'
  let K11 (t : ℝ) := (K t).toBlocks₁₁
  let K12 (t : ℝ) := (K t).toBlocks₁₂
  let K21 (t : ℝ) := (K t).toBlocks₂₁
  let K22 (t : ℝ) := (K t).toBlocks₂₂
  have hcP : ContinuousOn P (Ici a) := fun t ht ↦
    (hP t ht).hasDerivAt_frobenius.continuousAt.continuousWithinAt
  have hcJ := continuousOn_inverse hcP hInv
  have hcK : ContinuousOn K (Ici a) := ContinuousOn.matrixProduct hcJ hcP'
  have hc11 : ContinuousOn K11 (Ici a) := ContinuousOn.matrixSubmatrix hcK _ _
  have hc12 : ContinuousOn K12 (Ici a) := ContinuousOn.matrixSubmatrix hcK _ _
  have hc21 : ContinuousOn K21 (Ici a) := ContinuousOn.matrixSubmatrix hcK _ _
  have hc22 : ContinuousOn K22 (Ici a) := ContinuousOn.matrixSubmatrix hcK _ _
  have hcDiag : ContinuousOn (fun t ↦ (P t)⁻¹ * A t * P t) (Ici a) :=
    ContinuousOn.matrixProduct (ContinuousOn.matrixProduct hcJ hcA) hcP
  have hcTop : ContinuousOn top (Ici a) := by
    apply continuousOn_pi.mpr
    intro j
    have he := (continuous_id.matrix_elem (Sum.inl j) (Sum.inl j)).comp_continuousOn hcDiag
    refine he.congr fun t ht ↦ ?_
    simp [hDiag t ht]
  have hcBot : ContinuousOn bot (Ici a) := by
    apply continuousOn_pi.mpr
    intro j
    have he := (continuous_id.matrix_elem (Sum.inr j) (Sum.inr j)).comp_continuousOn hcDiag
    refine he.congr fun t ht ↦ ?_
    simp [hDiag t ht]
  have hGap (t : ℝ) (ht : a ≤ t) (i : s) (j : r) :
      (V t i).re - (T t j).re ≤ -(g / ε) := by
    have h := mul_le_mul_of_nonneg_left (hgap t ht i j) (inv_nonneg.mpr hε.le)
    simp only [Complex.sub_re, T, V, Pi.smul_apply, Complex.smul_re, smul_eq_mul] at h ⊢
    rw [div_eq_inv_mul]
    linarith
  obtain ⟨U, hU₀', hU⟩ := exists_global_oja (hcA.const_smul ε⁻¹) U₀ hU₀
  obtain ⟨Z, hZa, hZ⟩ := exists_global_graph (hcTop.const_smul ε⁻¹) (hcBot.const_smul ε⁻¹)
    hc11 hc12 hc21 hc22 hR hk hb hμ hin hGap h11 h12 h21 h22 (initialGraph P a U₀) hZ₀
  let L (t : ℝ) := diagonal (T t) - K11 t
  let B (t : ℝ) := -K12 t
  let C (t : ℝ) := -K21 t
  let D (t : ℝ) := diagonal (V t) - K22 t
  have hFrame (t : ℝ) (ht : a ≤ t) :
      P' t + P t * fromBlocks (L t) (B t) (C t) (D t) = A' t * P t := by
    have hM : fromBlocks (L t) (B t) (C t) (D t) =
        ε⁻¹ • (fromBlocks (diagonal (top t)) 0 0 (diagonal (bot t))) - K t := by
      rw [Matrix.fromBlocks_smul, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [L, B, C, D, T, V, K11, K12, K21, K22,
          Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    have hPJ : P t * (P t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (hInv t ht)
    have hAP : A t * P t = P t * fromBlocks (diagonal (top t)) 0 0 (diagonal (bot t)) := by
      rw [← hDiag t ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPJ, Matrix.one_mul]
    have hKP : P t * K t = P' t := by
      rw [show K t = (P t)⁻¹ * P' t by rfl, ← Matrix.mul_assoc, hPJ, Matrix.one_mul]
    rw [hM, Matrix.mul_sub, Matrix.mul_smul, hKP, show A' t = ε⁻¹ • A t by rfl,
      Matrix.smul_mul, hAP]
    abel
  let T₀ := initialLeading P a U₀
  let B₀ := ((P a)⁻¹ * U₀).submatrix Sum.inr id
  have hStack : stack T₀ B₀ = (P a)⁻¹ * U₀ := by
    ext i j
    rcases i with i | i <;> rfl
  have hTinv : T₀⁻¹ * T₀ = 1 := Matrix.nonsing_inv_mul _ hT₀
  have hZchart : Z a * T₀ = B₀ := by
    rw [hZa, show initialGraph P a U₀ = B₀ * T₀⁻¹ by rfl, Matrix.mul_assoc, hTinv,
      Matrix.mul_one]
  have hInit : U a = P a * stack T₀ (Z a * T₀) := by
    rw [hU₀', hZchart, hStack, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hInv a le_rfl),
      Matrix.one_mul]
  have hcL : ContinuousOn L (Ici a) :=
    (ContinuousOn.matrixDiagonal (hcTop.const_smul ε⁻¹)).sub hc11
  have hColumns := global_graph_columns (hcA.const_smul ε⁻¹) hcL hc12.neg hP hFrame
    (fun t ht ↦ (hU t ht).1) (fun t ht ↦ (hZ t ht).1) hTinv hInit
  refine ⟨U, Z, hU₀', hZa, fun t ht ↦ ⟨?_, (hU t ht).2, hColumns t ht, (hZ t ht).2⟩⟩
  simpa only [ojaField, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul] using (hU t ht).1

end

end OjaSubspaceTracking

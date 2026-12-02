import OjaSubspaceTracking.FrameCoefficients
import OjaSubspaceTracking.PlaneAngle

namespace OjaSubspaceTracking

open Matrix Set
open scoped Matrix.Norms.Frobenius

noncomputable section

variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

/-- One-sided on the endpoint; entrywise differentiation on the given half-line. -/
def EntryDerivativeOnHalfLine {m n : Type*}
    (f : ℝ → Matrix m n ℂ) (v : Matrix m n ℂ) (a t : ℝ) : Prop :=
  ∀ i j, HasDerivWithinAt (fun u ↦ f u i j) (v i j) (Ici a) t

private theorem exists_frame_extension {m n : Type*} (P P' : ℝ → Matrix m n ℂ) {a : ℝ}
    (hP : ∀ t ≥ a, EntryDerivativeOnHalfLine P (P' t) a t) :
    ∃ Q : ℝ → Matrix m n ℂ, (∀ t ≥ a, Q t = P t) ∧
      ∀ t ≥ a, EntryDerivative Q (P' t) t := by
  let Q (t : ℝ) := if a ≤ t then P t else P a + (t - a) • P' a
  have hQ (t : ℝ) (ht : a ≤ t) : Q t = P t := if_pos ht
  refine ⟨Q, hQ, fun t ht i j ↦ ?_⟩
  obtain hlt | heq := ht.lt_or_eq
  · apply ((hP t ht i j).hasDerivAt (Ici_mem_nhds hlt)).congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds hlt] with u hu
    rw [hQ u hu]
  · subst t
    have hright : HasDerivWithinAt (fun u ↦ Q u i j) (P' a i j) (Ici a) a :=
      (hP a le_rfl i j).congr_of_mem
        (fun u hu ↦ congr_fun (congr_fun (hQ u hu) i) j) (Set.mem_Ici.mpr le_rfl)
    have haffine : HasDerivAt (fun u : ℝ ↦ P a i j + (u - a) • P' a i j) (P' a i j) a := by
      simpa using ((((hasDerivAt_id a).sub_const a).smul_const (P' a i j)).const_add (P a i j))
    have hleft : HasDerivWithinAt (fun u ↦ Q u i j) (P' a i j) (Iic a) a :=
      haffine.hasDerivWithinAt.congr_of_mem (fun u hu ↦ by
        obtain hul | hue := (Set.mem_Iic.mp hu).lt_or_eq
        · simp only [Q, if_neg (not_le_of_gt hul), Matrix.add_apply, Matrix.smul_apply]
        · subst u
          rw [hQ a le_rfl, sub_self, zero_smul, add_zero]) (Set.mem_Iic.mpr le_rfl)
    have h := hleft.union hright
    rw [Iic_union_Ici] at h
    exact h.hasDerivAt Filter.univ_mem

set_option backward.isDefEq.respectTransparency false in
/-- Theorem 1 of the note: uniform tracking of a moving dominant subspace on the given half-line. -/
theorem uniform_tracking_of_moving_dominant_subspace_of_connection_bounds
    (A P P' : ℝ → Matrix (r ⊕ s) (r ⊕ s) ℂ)
    (top : ℝ → r → ℂ) (bot : ℝ → s → ℂ)
    {a ε g k b R : ℝ} (hε : 0 < ε) (hg : 0 < g) (hk : 0 ≤ k) (hb : 0 ≤ b) (hR : 0 < R)
    (hμ : 0 < g / ε - k * (2 + R)) (hin : b < (g / ε - k * (2 + R)) * R)
    (hcA : ContinuousOn A (Ici a)) (hcP' : ContinuousOn P' (Ici a))
    (hP : ∀ t ≥ a, EntryDerivativeOnHalfLine P (P' t) a t)
    (hInv : ∀ t ≥ a, IsUnit (P t).det)
    (hBP : ∃ M, ∀ t ≥ a, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P t)‖ ≤ M)
    (hBI : ∃ M, ∀ t ≥ a, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P t)⁻¹‖ ≤ M)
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
        EntryDerivativeOnHalfLine U (ε⁻¹ • ((1 - U t * (U t)ᴴ) * A t * U t)) a t ∧
        (U t)ᴴ * U t = 1 ∧ Set.range (U t).mulVec = Set.range (P t * stack 1 (Z t)).mulVec ∧
        ‖Z t‖ ≤ R ∧ ‖Z t‖ ≤
          Real.exp (-(g / ε - k * (2 + R)) * (t - a)) * ‖initialGraph P a U₀‖ +
          b / (g / ε - k * (2 + R)) * (1 - Real.exp (-(g / ε - k * (2 + R)) * (t - a))) ∧
        directedPlaneSine (euclideanColumnSpace (U t)) (leadingPlane (P t)) ≤
          sSup ((frameConditionNumber ∘ P) '' Ici a) * ‖Z t‖ := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_frame_extension P P' hP
  have hQInv : ∀ t ≥ a, IsUnit (Q t).det := fun t ht ↦ by simpa only [hQ t ht] using hInv t ht
  have hQD (t : ℝ) (ht : t ≥ a) : (Q t)⁻¹ * A t * Q t =
      fromBlocks (diagonal (top t)) 0 0 (diagonal (bot t)) := by
    simpa only [hQ t ht] using hDiag t ht
  have hQK (t : ℝ) (ht : t ≥ a) : frameConnection Q P' t = frameConnection P P' t := by
    unfold frameConnection
    rw [hQ t ht]
  have hQL : initialLeading Q a U₀ = initialLeading P a U₀ := by
    unfold initialLeading
    rw [hQ a le_rfl]
  have hQG : initialGraph Q a U₀ = initialGraph P a U₀ := by
    unfold initialGraph
    rw [hQL, hQ a le_rfl]
  obtain ⟨U, Z, hua, hza, hUZ⟩ := global_moving_oja_chart A Q P' top bot
    hε hg hk hb hR hμ hin hcA hcP' hQ' hQInv hQD hgap
    (fun t ht ↦ by simpa only [hQK t ht] using h11 t ht)
    (fun t ht ↦ by simpa only [hQK t ht] using h12 t ht)
    (fun t ht ↦ by simpa only [hQK t ht] using h21 t ht)
    (fun t ht ↦ by simpa only [hQK t ht] using h22 t ht)
    U₀ hU₀ (hQL ▸ hT₀) (hQG ▸ hZ₀)
  refine ⟨U, Z, hua, hza.trans hQG, fun t ht ↦ ?_⟩
  obtain ⟨hu, huU, hc, hZB, he⟩ := hUZ t ht
  rw [hQ t ht] at hc
  refine ⟨fun i j ↦ (hu i j).hasDerivWithinAt, huU, hc, hZB, ?_, ?_⟩
  · simpa only [hQG] using he
  · exact (directed_sine_le_frameConditionNumber (P t) (hInv t ht) (U t) (Z t) hc).trans
      (mul_le_mul_of_nonneg_right (frameConditionNumber_le_sup P hBP hBI ht) (norm_nonneg _))

/-- The original physical hypotheses specialize the stronger theorem. -/
theorem uniform_tracking_of_moving_dominant_subspace
    [Nonempty r] [Nonempty s]
    (A P P' : ℝ → Matrix (r ⊕ s) (r ⊕ s) ℂ)
    (top : ℝ → r → ℂ) (bot : ℝ → s → ℂ)
    {a ε g k b R : ℝ} (hε : 0 < ε) (hg : 0 < g) (hk : 0 ≤ k) (hb : 0 ≤ b) (hR : 0 < R)
    (hμ : 0 < g / ε - k * (2 + R)) (hin : b < (g / ε - k * (2 + R)) * R)
    (hcA : ContinuousOn A (Ici a)) (hcP' : ContinuousOn P' (Ici a))
    (hP : ∀ t ≥ a, EntryDerivativeOnHalfLine P (P' t) a t)
    (hInv : ∀ t ≥ a, IsUnit (P t).det)
    (hBP : ∃ M, ∀ t ≥ a, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P t)‖ ≤ M)
    (hBI : ∃ M, ∀ t ≥ a, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P t)⁻¹‖ ≤ M)
    (_hBP' : ∃ M, ∀ t ≥ a, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P' t)‖ ≤ M)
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
        EntryDerivativeOnHalfLine U (ε⁻¹ • ((1 - U t * (U t)ᴴ) * A t * U t)) a t ∧
        (U t)ᴴ * U t = 1 ∧ Set.range (U t).mulVec = Set.range (P t * stack 1 (Z t)).mulVec ∧
        ‖Z t‖ ≤ R ∧ ‖Z t‖ ≤
          Real.exp (-(g / ε - k * (2 + R)) * (t - a)) * ‖initialGraph P a U₀‖ +
          b / (g / ε - k * (2 + R)) * (1 - Real.exp (-(g / ε - k * (2 + R)) * (t - a))) ∧
        directedPlaneSine (euclideanColumnSpace (U t)) (leadingPlane (P t)) ≤
          sSup ((frameConditionNumber ∘ P) '' Ici a) * ‖Z t‖ :=
  uniform_tracking_of_moving_dominant_subspace_of_connection_bounds
    A P P' top bot hε hg hk hb hR hμ hin hcA hcP' hP hInv hBP hBI
    hDiag hgap h11 h12 h21 h22 U₀ hU₀ hT₀ hZ₀

end

end OjaSubspaceTracking

import OjaSubspaceTracking.MatrixField

namespace OjaSubspaceTracking

open Matrix Set Metric
open scoped Matrix.Norms.Frobenius NNReal

noncomputable section

theorem ContinuousOn.matrixProduct {X i j k : Type*} [TopologicalSpace X] [Fintype j]
    {s : Set X} {A : X → Matrix i j ℂ} {B : X → Matrix j k ℂ}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) :
    ContinuousOn (fun x ↦ A x * B x) s :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hA.prodMk hB)

theorem ContinuousOn.matrixConjTranspose {X i j : Type*} [TopologicalSpace X]
    {s : Set X} {A : X → Matrix i j ℂ} (hA : ContinuousOn A s) :
    ContinuousOn (fun x ↦ (A x)ᴴ) s :=
  (continuous_id.matrix_conjTranspose).comp_continuousOn hA

theorem ContinuousOn.matrixDiagonal {X i : Type*} [TopologicalSpace X] [DecidableEq i]
    {s : Set X} {a : X → i → ℂ} (ha : ContinuousOn a s) :
    ContinuousOn (fun x ↦ Matrix.diagonal (a x)) s :=
  (continuous_id.matrix_diagonal).comp_continuousOn ha

variable {m r s : Type*} [Fintype m] [Fintype r] [Fintype s]

/-- The actual Oja solution from each Stiefel frame exists on the entire half-line. -/
theorem exists_global_oja [DecidableEq m] [DecidableEq r] {A : ℝ → Matrix m m ℂ} {a : ℝ}
    (hA : ContinuousOn A (Ici a)) (U₀ : Matrix m r ℂ) (hU₀ : U₀ᴴ * U₀ = 1) :
    ∃ U : ℝ → Matrix m r ℂ, U a = U₀ ∧
      ∀ t ≥ a, EntryDerivative U (ojaField (A t) (U t)) t ∧ (U t)ᴴ * U t = 1 := by
  let R := Real.sqrt (Fintype.card r)
  have h0 : ‖U₀‖ ≤ R := (norm_of_stiefel U₀ hU₀).le
  have hjoint : ContinuousOn (fun p : ℝ × Matrix m r ℂ ↦ ojaField (A p.1) p.2)
      (Ici a ×ˢ univ) := by
    let J := Ici a ×ˢ (univ : Set (Matrix m r ℂ))
    have h₁ : ContinuousOn (fun p : ℝ × Matrix m r ℂ ↦ A p.1) J :=
      hA.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
    have h₂ : ContinuousOn (Prod.snd : ℝ × Matrix m r ℂ → Matrix m r ℂ) J :=
      continuous_snd.continuousOn
    have hproj : ContinuousOn (fun p : ℝ × Matrix m r ℂ ↦ 1 - p.2 * p.2ᴴ) J :=
      continuousOn_const.sub
        (ContinuousOn.matrixProduct h₂ (ContinuousOn.matrixConjTranspose h₂))
    exact ContinuousOn.matrixProduct (ContinuousOn.matrixProduct hproj h₁) h₂
  have hLip (b : ℝ) (_ : a ≤ b) : ∃ K : ℝ≥0,
      ∀ t ∈ Icc a b, LipschitzOnWith K (ojaField (r := r) (A t)) (closedBall 0 (R + 1)) := by
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hA.mono (fun t ht ↦ ht.1) : ContinuousOn A (Icc a b))
    let K : ℝ≥0 := (L * (1 + 3 * (R + 1) ^ 2)).toNNReal
    refine ⟨K, fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun X hX Y hY ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hX' : ‖X‖ ≤ R + 1 := by simpa [mem_closedBall] using hX
    have hY' : ‖Y‖ ≤ R + 1 := by simpa [mem_closedBall] using hY
    have hR : 0 ≤ R + 1 := by dsimp [R]; positivity
    refine (ojaField_diff_le hR hX' hY').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right (hL t ht) (by positivity)).trans
      (Real.le_coe_toNNReal _)
  have hstay (U : ℝ → Matrix m r ℂ) (b : ℝ) (_ : a ≤ b) (hU₀' : U a = U₀)
      (hU : ∀ t ∈ Icc a b, HasDerivAt U (ojaField (A t) (U t)) t) :
      ∀ t ∈ Icc a b, (U t)ᴴ * U t = 1 := by
    have hcU : ContinuousOn U (Icc a b) :=
      fun t ht ↦ (hU t ht).continuousAt.continuousWithinAt
    have hA' : ContinuousOn A (Icc a b) := hA.mono fun _ ht ↦ ht.1
    have hH : ContinuousOn (fun t ↦ (U t)ᴴ * A t * U t) (Icc a b) :=
      ContinuousOn.matrixProduct
        (ContinuousOn.matrixProduct (ContinuousOn.matrixConjTranspose hcU) hA') hcU
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
    have hbound (t : ℝ) (ht : t ∈ Icc a b) :
        ‖((U t)ᴴ * A t * U t)ᴴ‖ + ‖(U t)ᴴ * A t * U t‖ ≤ 2 * M := by
      rw [Matrix.frobenius_norm_conjTranspose]
      linarith [hM t ht]
    have hi : (U a)ᴴ * U a = 1 := by rwa [hU₀']
    exact oja_stiefel hi hbound (fun t ht ↦ EntryDerivative.of_hasDerivAt (hU t ht))
  obtain ⟨U, hU₀', hU⟩ := exists_global_flow_of_invariant_ball h0 hjoint hLip
    (fun U b hb hU₀' hU ↦ (norm_of_stiefel (U b) (hstay U b hb hU₀' hU b ⟨hb, le_rfl⟩)).le)
  exact ⟨U, hU₀', fun t ht ↦ ⟨EntryDerivative.of_hasDerivAt (hU t ht).1,
    hstay U t ht hU₀' (fun u hu ↦ (hU u hu.1).1) t ⟨ht, le_rfl⟩⟩⟩

/-- The round graph Riccati equation has a global solution with its sharp tracking estimate. -/
theorem exists_global_graph [DecidableEq r] [DecidableEq s] {a R d k b : ℝ}
    {top : ℝ → r → ℂ} {bot : ℝ → s → ℂ}
    {K11 : ℝ → Matrix r r ℂ} {K12 : ℝ → Matrix r s ℂ}
    {K21 : ℝ → Matrix s r ℂ} {K22 : ℝ → Matrix s s ℂ}
    (hcTop : ContinuousOn top (Ici a)) (hcBot : ContinuousOn bot (Ici a))
    (hc11 : ContinuousOn K11 (Ici a)) (hc12 : ContinuousOn K12 (Ici a))
    (hc21 : ContinuousOn K21 (Ici a)) (hc22 : ContinuousOn K22 (Ici a))
    (hR : 0 < R) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (hμ : 0 < d - k * (2 + R)) (hin : b < (d - k * (2 + R)) * R)
    (hgap : ∀ u ≥ a, ∀ i j, (bot u i).re - (top u j).re ≤ -d)
    (h11 : ∀ u ≥ a, ‖K11 u‖ ≤ k) (h12 : ∀ u ≥ a, ‖K12 u‖ ≤ k)
    (h21 : ∀ u ≥ a, ‖K21 u‖ ≤ b) (h22 : ∀ u ≥ a, ‖K22 u‖ ≤ k)
    (Z₀ : Matrix s r ℂ) (h0 : ‖Z₀‖ ≤ R) :
    ∃ Z : ℝ → Matrix s r ℂ, Z a = Z₀ ∧
      ∀ u ≥ a, EntryDerivative Z
        (graphField (diagonal (top u) - K11 u) (-K12 u) (-K21 u)
          (diagonal (bot u) - K22 u) (Z u)) u ∧
        ‖Z u‖ ≤ R ∧ ‖Z u‖ ≤
          Real.exp (-(d - k * (2 + R)) * (u - a)) * ‖Z₀‖ +
          b / (d - k * (2 + R)) * (1 - Real.exp (-(d - k * (2 + R)) * (u - a))) := by
  let A (u : ℝ) := diagonal (top u) - K11 u
  let B (u : ℝ) := -K12 u
  let C (u : ℝ) := -K21 u
  let D (u : ℝ) := diagonal (bot u) - K22 u
  let F (u : ℝ) (Z : Matrix s r ℂ) := graphField (A u) (B u) (C u) (D u) Z
  have hcA : ContinuousOn A (Ici a) := (ContinuousOn.matrixDiagonal hcTop).sub hc11
  have hcB : ContinuousOn B (Ici a) := hc12.neg
  have hcC : ContinuousOn C (Ici a) := hc21.neg
  have hcD : ContinuousOn D (Ici a) := (ContinuousOn.matrixDiagonal hcBot).sub hc22
  have hJoint : ContinuousOn (fun p : ℝ × Matrix s r ℂ ↦ F p.1 p.2) (Ici a ×ˢ univ) := by
    let J := Ici a ×ˢ (univ : Set (Matrix s r ℂ))
    have h₁ : ContinuousOn (fun p : ℝ × Matrix s r ℂ ↦ A p.1) J :=
      hcA.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
    have h₂ : ContinuousOn (fun p : ℝ × Matrix s r ℂ ↦ B p.1) J :=
      hcB.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
    have h₃ : ContinuousOn (fun p : ℝ × Matrix s r ℂ ↦ C p.1) J :=
      hcC.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
    have h₄ : ContinuousOn (fun p : ℝ × Matrix s r ℂ ↦ D p.1) J :=
      hcD.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
    have hz : ContinuousOn (Prod.snd : ℝ × Matrix s r ℂ → Matrix s r ℂ) J :=
      continuous_snd.continuousOn
    exact ((h₃.add (ContinuousOn.matrixProduct h₄ hz)).sub
      (ContinuousOn.matrixProduct hz h₁)).sub
      (ContinuousOn.matrixProduct (ContinuousOn.matrixProduct hz h₂) hz)
  have hLip (t : ℝ) (_ : a ≤ t) : ∃ K : ℝ≥0,
      ∀ u ∈ Icc a t, LipschitzOnWith K (F u) (closedBall 0 (R + 1)) := by
    let L (u : ℝ) := ‖D u‖ + ‖A u‖ + 2 * ‖B u‖ * (R + 1)
    have hL : ContinuousOn L (Ici a) :=
      (hcD.norm.add hcA.norm).add ((hcB.norm.const_mul 2).mul_const (R + 1))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hL.mono (fun _ ht ↦ ht.1))
    refine ⟨M.toNNReal, fun u hu ↦ LipschitzOnWith.of_dist_le_mul fun X hX Y hY ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hX' : ‖X‖ ≤ R + 1 := by simpa [mem_closedBall] using hX
    have hY' : ‖Y‖ ≤ R + 1 := by simpa [mem_closedBall] using hY
    have hLu : L u ≤ (M.toNNReal : ℝ) := ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hM u hu)).trans (Real.le_coe_toNNReal M)
    exact (graphField_diff_le (A := A u) (B := B u) (C := C u) (D := D u) hX' hY').trans
      (mul_le_mul_of_nonneg_right hLu (norm_nonneg _))
  have hTrack (Z : ℝ → Matrix s r ℂ) (t : ℝ) (hZ₀ : Z a = Z₀)
      (hZ : ∀ u ∈ Icc a t, HasDerivAt Z (F u (Z u)) u) :
      ∀ u ∈ Icc a t, ‖Z u‖ ≤ R ∧
        ‖Z u‖ ≤ Real.exp (-(d - k * (2 + R)) * (u - a)) * ‖Z₀‖ +
          b / (d - k * (2 + R)) * (1 - Real.exp (-(d - k * (2 + R)) * (u - a))) := by
    rw [← hZ₀]
    exact graph_tracking hR hk hb hμ hin (by rwa [hZ₀])
      (fun u hu ↦ hgap u hu.1) (fun u hu ↦ h11 u hu.1) (fun u hu ↦ h12 u hu.1)
      (fun u hu ↦ h21 u hu.1) (fun u hu ↦ h22 u hu.1)
      (fun u hu ↦ EntryDerivative.of_hasDerivAt (hZ u hu))
  obtain ⟨Z, hZ₀, hZ⟩ := exists_global_flow_of_invariant_ball h0 hJoint hLip
    (fun Z t ht hZ₀ hZ ↦ (hTrack Z t hZ₀ hZ t ⟨ht, le_rfl⟩).1)
  exact ⟨Z, hZ₀, fun t ht ↦ ⟨EntryDerivative.of_hasDerivAt (hZ t ht).1,
    hTrack Z t hZ₀ (fun u hu ↦ (hZ u hu.1).1) t ⟨ht, le_rfl⟩⟩⟩

end

end OjaSubspaceTracking

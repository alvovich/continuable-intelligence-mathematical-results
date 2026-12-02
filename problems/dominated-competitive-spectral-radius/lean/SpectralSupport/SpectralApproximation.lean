import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# Ky Fan projector-tail minimum

For a positive operator D and a subspace U of dimension at most k, the trace of (1 - P_U) D is at
least the sum of the eigenvalues of D beyond the first k.
The minimizing subspace consists of leading eigenvectors. Eigenvalues are indexed from zero.
-/

open scoped BigOperators
namespace SpectralSupport

/-- The finite weighted Ky Fan inequality, including empty and full budgets. -/
theorem weighted_ky_fan {n : ℕ} (k : ℕ) (lam p : Fin n → ℝ)
    (hlam : Antitone lam) (hlam0 : ∀ i, 0 ≤ lam i)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hbudget : ∑ i, p i ≤ (k : ℝ)) :
    ∑ i, lam i * p i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), lam i := by
  classical
  by_cases hkn : k < n
  · let j : Fin n := ⟨k, hkn⟩
    let s : Finset (Fin n) := Finset.univ.filter (fun i => i.val < k)
    have hs : s = Finset.Iio j := by
      ext i
      simp [s, j, Fin.lt_def]
    have hcard : s.card = k := by
      rw [hs, Fin.card_Iio]
    have hsum :
        (∑ i, (lam i - lam j) * p i) ≤ ∑ i ∈ s, (lam i - lam j) := by
      change (∑ i, (lam i - lam j) * p i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (lam i - lam j)
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i.val < k
      · rw [if_pos hi]
        have hle : lam j ≤ lam i := hlam (show i ≤ j from Nat.le_of_lt hi)
        exact mul_le_of_le_one_right (sub_nonneg.mpr hle) (hp1 i)
      · rw [if_neg hi]
        have hle : lam i ≤ lam j := hlam (show j ≤ i from Nat.le_of_not_gt hi)
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (hp0 i)
    have hleft :
        (∑ i, (lam i - lam j) * p i) =
          (∑ i, lam i * p i) - lam j * ∑ i, p i := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hright :
        (∑ i ∈ s, (lam i - lam j)) = (∑ i ∈ s, lam i) - (k : ℝ) * lam j := by
      rw [Finset.sum_sub_distrib]
      simp [hcard]
    rw [hleft, hright] at hsum
    have hmass := mul_le_mul_of_nonneg_left hbudget (hlam0 j)
    change (∑ i, lam i * p i) ≤ ∑ i ∈ s, lam i
    nlinarith
  · have hnk : n ≤ k := Nat.le_of_not_gt hkn
    have hs : Finset.univ.filter (fun i : Fin n => i.val < k) = Finset.univ := by
      ext i
      simp [Nat.lt_of_lt_of_le i.isLt hnk]
    rw [hs]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_of_le_one_right (hlam0 i) (hp1 i)

noncomputable section
variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [Fintype ι]

open ContinuousLinearMap in
/-- The trace of an orthogonal projection is its range dimension. -/
lemma trace_starProjection (U : Submodule 𝕜 E) :
    LinearMap.trace 𝕜 E U.starProjection.toLinearMap = (Module.finrank 𝕜 U : 𝕜) := by
  have h := (LinearMap.IsIdempotentElem.isProj_range _
    U.isIdempotentElem_starProjection.toLinearMap).trace
  have hr : U.starProjection.toLinearMap.range = U := Submodule.range_starProjection U
  rw [hr] at h
  exact h

/-- The diagonal projection weights sum to the projection rank. -/
lemma sum_projection_weights (U : Submodule 𝕜 E) (b : OrthonormalBasis ι 𝕜 E) :
    (∑ i, ‖U.orthogonalProjectionOnto (b i)‖ ^ 2) = (Module.finrank 𝕜 U : ℝ) := by
  have ht := congrArg RCLike.re (trace_starProjection U)
  rw [LinearMap.trace_eq_sum_inner _ b, map_sum, RCLike.natCast_re] at ht
  calc
    (∑ i, ‖U.orthogonalProjectionOnto (b i)‖ ^ 2) =
        ∑ i, RCLike.re (inner 𝕜 (b i) (U.starProjection (b i))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_re_symm, U.re_inner_starProjection_eq_normSq]
    _ = (Module.finrank 𝕜 U : ℝ) := ht

/-- A projected trace is the eigenvalue-weighted sum of projection masses. -/
lemma trace_projected_eq_weighted_eigenvalues (D : E →ₗ[𝕜] E) (hD : D.IsSymmetric)
    (U : Submodule 𝕜 E) :
    RCLike.re (LinearMap.trace 𝕜 E (U.starProjection.toLinearMap.comp D)) =
      ∑ i : Fin (Module.finrank 𝕜 E),
        hD.eigenvalues rfl i *
          ‖U.orthogonalProjectionOnto (hD.eigenvectorBasis rfl i)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ (hD.eigenvectorBasis rfl), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [LinearMap.comp_apply, hD.apply_eigenvectorBasis, map_smul,
    inner_smul_real_right, RCLike.smul_re]
  rw [inner_re_symm]
  exact congrArg (fun x : ℝ => hD.eigenvalues rfl i * x)
    (U.re_inner_starProjection_eq_normSq (hD.eigenvectorBasis rfl i))

/-- The spectral tail bounds every admissible projector loss. -/
theorem operator_ky_fan_tail (D : E →ₗ[𝕜] E) (hD : D.IsPositive)
    (U : Submodule 𝕜 E) (k : ℕ) (hUk : Module.finrank 𝕜 U ≤ k) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank 𝕜 E) => k ≤ i.val),
      hD.isSymmetric.eigenvalues rfl i) ≤
      RCLike.re (LinearMap.trace 𝕜 E ((1 - U.starProjection.toLinearMap).comp D)) := by
  classical
  let b := hD.isSymmetric.eigenvectorBasis rfl
  let p := fun i : Fin (Module.finrank 𝕜 E) =>
    ‖U.orthogonalProjectionOnto (b i)‖ ^ 2
  have hp0 : ∀ i, 0 ≤ p i := fun i => sq_nonneg _
  have hp1 : ∀ i, p i ≤ 1 := by
    intro i
    have hn := U.norm_orthogonalProjectionOnto_apply_le (b i)
    rw [b.norm_eq_one] at hn
    change ‖U.orthogonalProjectionOnto (b i)‖ ^ 2 ≤ 1
    nlinarith [norm_nonneg (U.orthogonalProjectionOnto (b i))]
  have hpSum : ∑ i, p i ≤ (k : ℝ) := by
    change (∑ i, ‖U.orthogonalProjectionOnto (b i)‖ ^ 2) ≤ (k : ℝ)
    rw [sum_projection_weights]
    exact_mod_cast hUk
  have hweighted := weighted_ky_fan k (hD.isSymmetric.eigenvalues rfl) p
    (hD.isSymmetric.eigenvalues_antitone rfl) (hD.nonneg_eigenvalues rfl) hp0 hp1 hpSum
  have hprojected := trace_projected_eq_weighted_eigenvalues D hD.isSymmetric U
  change RCLike.re (LinearMap.trace 𝕜 E (U.starProjection.toLinearMap.comp D)) =
    ∑ i, hD.isSymmetric.eigenvalues rfl i * p i at hprojected
  rw [← hprojected] at hweighted
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (Module.finrank 𝕜 E) => i.val < k) (hD.isSymmetric.eigenvalues rfl)
  simp only [Nat.not_lt] at hsplit
  have htrace :
      RCLike.re (LinearMap.trace 𝕜 E ((1 - U.starProjection.toLinearMap).comp D)) =
      (∑ i : Fin (Module.finrank 𝕜 E), hD.isSymmetric.eigenvalues rfl i) -
        RCLike.re (LinearMap.trace 𝕜 E (U.starProjection.toLinearMap.comp D)) := by
    change RCLike.re (LinearMap.trace 𝕜 E
      ((LinearMap.id - U.starProjection.toLinearMap).comp D)) = _
    rw [LinearMap.sub_comp, LinearMap.id_comp, map_sub, map_sub,
      hD.isSymmetric.re_trace_eq_sum_eigenvalues rfl]
  rw [htrace]
  linarith

end
end SpectralSupport

namespace SpectralSupport
noncomputable section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- The span of the first min(k,n) basis vectors, including repeated eigenvalues. -/
def leadingSubspace {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E) (k : ℕ) :
    Submodule 𝕜 E :=
  Submodule.span 𝕜 (Set.range (b ∘ Fin.castLE (Nat.min_le_right k n)))

omit [FiniteDimensional 𝕜 E] in
/-- The leading subspace has exactly the allowed truncated dimension. -/
lemma finrank_leadingSubspace {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E) (k : ℕ) :
    Module.finrank 𝕜 (leadingSubspace b k) = min k n := by
  unfold leadingSubspace
  rw [finrank_span_eq_card (b.orthonormal.linearIndependent.comp
    (Fin.castLE (Nat.min_le_right k n)) (Fin.castLE_injective _))]
  simp

/-- The leading projector retains precisely the selected basis vectors. -/
lemma leadingSubspace_starProjection_basis {n : ℕ}
    (b : OrthonormalBasis (Fin n) 𝕜 E) (k : ℕ) (i : Fin n) :
    (leadingSubspace b k).starProjection (b i) = if i.val < k then b i else 0 := by
  classical
  by_cases hi : i.val < k
  · rw [if_pos hi]
    apply Submodule.starProjection_eq_self_iff.mpr
    apply Submodule.subset_span
    refine ⟨⟨i.val, lt_min hi i.isLt⟩, ?_⟩
    rfl
  · rw [if_neg hi]
    apply ((leadingSubspace b k).starProjection_apply_eq_zero_iff).mpr
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction
      (p := fun x _ => inner 𝕜 x (b i) = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      apply b.inner_eq_zero
      intro h
      have heq := congrArg Fin.val h
      have hj := j.isLt
      simp only [Fin.val_castLE] at heq
      omega
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro a x _ hx
      rw [inner_smul_left, hx, mul_zero]

/-- The diagonal weights of the leading projector are zero or one. -/
lemma leadingSubspace_projection_weight {n : ℕ}
    (b : OrthonormalBasis (Fin n) 𝕜 E) (k : ℕ) (i : Fin n) :
    ‖(leadingSubspace b k).orthogonalProjectionOnto (b i)‖ ^ 2 =
      if i.val < k then 1 else 0 := by
  change ‖(leadingSubspace b k).starProjection (b i)‖ ^ 2 = _
  rw [leadingSubspace_starProjection_basis]
  by_cases hi : i.val < k <;> simp [hi]

/-- The leading projector attains the sum of leading eigenvalues. -/
lemma trace_leadingSubspace_eq_prefix (D : E →ₗ[𝕜] E) (hD : D.IsSymmetric) (k : ℕ) :
    RCLike.re (LinearMap.trace 𝕜 E
      ((leadingSubspace (hD.eigenvectorBasis rfl) k).starProjection.toLinearMap.comp D)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank 𝕜 E) => i.val < k),
        hD.eigenvalues rfl i := by
  rw [trace_projected_eq_weighted_eigenvalues D hD, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [leadingSubspace_projection_weight]
  by_cases hi : i.val < k <;> simp [hi]

/-- The leading projector's residual trace is exactly the spectral tail. -/
lemma trace_leadingSubspace_residual_eq_tail (D : E →ₗ[𝕜] E)
    (hD : D.IsSymmetric) (k : ℕ) :
    RCLike.re (LinearMap.trace 𝕜 E
      ((1 - (leadingSubspace (hD.eigenvectorBasis rfl) k).starProjection.toLinearMap).comp D)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank 𝕜 E) => k ≤ i.val),
        hD.eigenvalues rfl i := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (Module.finrank 𝕜 E) => i.val < k) (hD.eigenvalues rfl)
  simp only [Nat.not_lt] at hsplit
  change RCLike.re (LinearMap.trace 𝕜 E
    ((LinearMap.id -
      (leadingSubspace (hD.eigenvectorBasis rfl) k).starProjection.toLinearMap).comp D)) = _
  rw [LinearMap.sub_comp, LinearMap.id_comp, map_sub, map_sub,
    hD.re_trace_eq_sum_eigenvalues rfl, trace_leadingSubspace_eq_prefix]
  linarith

end
end SpectralSupport

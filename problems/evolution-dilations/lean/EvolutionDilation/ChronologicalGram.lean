import EvolutionDilation.FiniteKernel
import EvolutionDilation.Evolution
import EvolutionDilation.KernelFeatures

/-!
# The positive Gram kernel of a contractive evolution family

Restrict scalars for the finite chronological positivity inequality, then apply the
vector quadratic form characterization of operator-valued positivity over the original field.
-/

namespace EvolutionDilation

open ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Hermitian reflection of the evolution family across the time diagonal. -/
noncomputable def chronologicalGram (b : ℝ) (T : ℝ → ℝ → H →L[𝕜] H) :
    Matrix (Set.Icc (0 : ℝ) b) (Set.Icc (0 : ℝ) b) (H →L[𝕜] H) :=
  .of fun t s => if s ≤ t then T t s else (T s t).adjoint

theorem chronologicalGram_apply_of_le {b : ℝ} {T : ℝ → ℝ → H →L[𝕜] H}
    {t s : Set.Icc (0 : ℝ) b} (h : s ≤ t) : chronologicalGram b T t s = T t s :=
  if_pos h

theorem chronologicalGram_apply_of_lt {b : ℝ} {T : ℝ → ℝ → H →L[𝕜] H}
    {t s : Set.Icc (0 : ℝ) b} (h : t < s) : chronologicalGram b T t s = (T s t).adjoint :=
  if_neg (not_le_of_gt h)

private theorem chronologicalGram_hermitian {b : ℝ} {T : ℝ → ℝ → H →L[𝕜] H}
    (hT : IsEvolutionFamily b T) (t s : Set.Icc (0 : ℝ) b) :
    star (chronologicalGram b T t s) = chronologicalGram b T s t := by
  rcases lt_trichotomy s t with h | rfl | h
  · rw [chronologicalGram_apply_of_le h.le, chronologicalGram_apply_of_lt h, star_eq_adjoint]
  · rw [chronologicalGram_apply_of_le le_rfl, hT.diag s s.2, star_one]
  · rw [chronologicalGram_apply_of_lt h, chronologicalGram_apply_of_le h.le, star_eq_adjoint,
      adjoint_adjoint]

/-- The reflected kernel of any contractive evolution family is positive semidefinite. -/
theorem chronologicalGram_posSemidef {b : ℝ} {T : ℝ → ℝ → H →L[𝕜] H}
    (hT : IsEvolutionFamily b T) (hC : IsContractiveOn b T) :
    (chronologicalGram b T).PosSemidef := by
  classical
  let I := Set.Icc (0 : ℝ) b
  rw [positiveKernel_iff_vector_quadratic]
  refine ⟨?_, fun a => ?_⟩
  · ext t s : 1
    exact chronologicalGram_hermitian hT s t
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  let _ := IsScalarTower.restrictScalars ℝ 𝕜 H
  let G : ℝ → ℝ → H →L[ℝ] H := fun t s =>
    if ht : t ∈ I then
      if hs : s ∈ I then (chronologicalGram b T ⟨t, ht⟩ ⟨s, hs⟩).restrictScalars ℝ else 0
    else 0
  have hG (t s : I) : G t s = (chronologicalGram b T t s).restrictScalars ℝ := by
    simp [G, t.2, s.2]
  have hAdj (A : H →L[𝕜] H) :
      (A.restrictScalars ℝ).adjoint = A.adjoint.restrictScalars ℝ := by
    ext x
    apply ext_inner_right ℝ
    intro y
    rw [adjoint_inner_left]
    change RCLike.re (inner 𝕜 x (A y)) = RCLike.re (inner 𝕜 (A.adjoint x) y)
    rw [adjoint_inner_left]
  have hdiag : ∀ t ∈ I, G t t = 1 := by
    intro t ht
    rw [hG ⟨t, ht⟩ ⟨t, ht⟩, chronologicalGram_apply_of_le le_rfl, hT.diag t ht]
    rfl
  have hherm : ∀ t ∈ I, ∀ s ∈ I, star (G t s) = G s t := by
    intro t ht s hs
    rw [hG ⟨t, ht⟩ ⟨s, hs⟩, hG ⟨s, hs⟩ ⟨t, ht⟩, star_eq_adjoint, hAdj,
      ← star_eq_adjoint, chronologicalGram_hermitian hT]
  have hfac : ∀ r ∈ I, ∀ s ∈ I, ∀ t ∈ I, r ≤ s → s ≤ t → G t r = G t s * G s r := by
    intro r hr s hs t ht hrs hst
    rw [hG ⟨t, ht⟩ ⟨r, hr⟩, hG ⟨t, ht⟩ ⟨s, hs⟩, hG ⟨s, hs⟩ ⟨r, hr⟩,
      chronologicalGram_apply_of_le (hrs.trans hst), chronologicalGram_apply_of_le hst,
      chronologicalGram_apply_of_le hrs, ← hT.comp t s r hr.1 hrs hst ht.2]
    rfl
  have hcontr : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ∀ w, ‖star (G t s) w‖ ≤ ‖w‖ := by
    intro s hs t ht hst w
    rw [hG ⟨t, ht⟩ ⟨s, hs⟩, chronologicalGram_apply_of_le hst, star_eq_adjoint, hAdj]
    change ‖(T t s).adjoint w‖ ≤ ‖w‖
    calc
      ‖(T t s).adjoint w‖ ≤ ‖(T t s).adjoint‖ * ‖w‖ := le_opNorm _ _
      _ = ‖T t s‖ * ‖w‖ := by rw [adjoint.norm_map]
      _ ≤ ‖w‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hC (t, s) ⟨hs.1, hst, ht.2⟩)
          (norm_nonneg w)
  let S : Finset ℝ := a.support.map (Function.Embedding.subtype (· ∈ I))
  have hS : ↑S ⊆ I := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ht
    exact i.2
  let w : ℝ → H := fun t => if ht : t ∈ I then a ⟨t, ht⟩ else 0
  have hw (i : I) : w i = a i := by simp [w, i.2]
  have hpos := ChronologicalKernel.kernelForm_nonneg G I hdiag hherm hfac hcontr S hS w
  simp only [ChronologicalKernel.kernelForm, S, Finset.sum_map, Function.Embedding.coe_subtype,
    hw, hG] at hpos
  simp only [Finsupp.sum, map_sum]
  rw [Finset.sum_comm]
  exact hpos

end EvolutionDilation

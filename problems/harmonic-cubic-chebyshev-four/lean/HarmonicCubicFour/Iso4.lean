import HarmonicCubicFour.Gauss4

set_option autoImplicit false

/-!
# Isometries given by the images of the basis vectors
-/

namespace HarmonicCubicFour

/-- The linear isometry given by the images of the basis vectors. -/
theorem exists_iso {n : ℕ} (M : Fin n → Fin n → ℝ)
    (h : ∀ i j, ∑ k, M i k * M j k = if i = j then 1 else 0) :
    ∃ A : Space n ≃ₗᵢ[ℝ] Space n, ∀ x k, A x k = ∑ i, x i * M i k := by
  let w : Fin n → Space n := fun i => WithLp.toLp 2 (M i)
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [PiLp.inner_apply, ← h i j]
    exact Finset.sum_congr rfl fun k _ => by simp [w, mul_comm]
  have hv : Orthonormal ℝ ((Set.univ : Set (Fin n)).domRestrict w) :=
    hw.comp (fun i : (Set.univ : Set (Fin n)) => (i : Fin n)) Subtype.val_injective
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hbw : ∀ i, b i = w i := fun i => hb i (Set.mem_univ i)
  refine ⟨b.repr.symm, fun x k => ?_⟩
  rw [← OrthonormalBasis.sum_repr_symm, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [hbw, w]

end HarmonicCubicFour

import CoupledAffineRecovery.Cube

open scoped BigOperators

namespace CoupledAffineRecovery

noncomputable def witness {n : ℕ} (t : Sign n) : Cube n :=
  fun s ↦ sign (phase (total (shift t s)))

theorem witness_mem {n : ℕ} (t : Sign n) : B (witness t) := by
  intro s
  simp [witness, abs_sign]

theorem linear_coordinates {n : ℕ} (H : Cube n →ₗ[ℝ] Target n) (z : Cube n) (i : Fin n) :
    H z i = ∑ s, z s * H (Pi.single s 1) i := by
  classical
  have hz : (∑ s, z s • Pi.single s (1 : ℝ)) = z := by
    ext t
    simp [Pi.single_apply, mul_ite]
  conv_lhs => rw [← hz]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem mean_witness {n : ℕ} (s : Sign n) (i : Fin n) :
    mean (fun t ↦ sign (t i) * witness t s) =
      sign (s i) * mean (fun t ↦ sign (t i) * sign (phase (total t))) := by
  rw [← mean_perm (shift s) (fun t ↦ sign (t i) * witness t s)]
  have hcancel : ∀ t : Sign n, shift (shift s t) s = t := by
    intro t
    funext j
    change (s j ^^ (t j ^^ s j)) = t j
    rw [Bool.xor_comm (t j) (s j), ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  simp only [witness, hcancel]
  simp only [show ∀ t : Sign n, sign (shift s t i) = sign (s i) * sign (t i) from by
    intro t
    rw [mul_comm]
    exact sign_xor _ _, mul_assoc, mean_mul]

theorem extension_test_mean {n : ℕ} (H : Cube n →ₗ[ℝ] Target n)
    (hH : ∀ x, H (embed n x) = x) :
    mean (fun t ↦ dot t (H (witness t))) = constantValue n := by
  classical
  let a : Fin n → ℝ := fun i ↦ mean (fun t ↦ sign (t i) * sign (phase (total t)))
  have hdiag (i : Fin n) : (∑ s, sign (s i) * H (Pi.single s 1) i) = 1 := by
    have hs (s : Sign n) : embed n (Pi.single i 1) s = sign (s i) := by
      change (∑ j, sign (s j) * (Pi.single i 1 : Target n) j) = _
      simp [Pi.single_apply, mul_ite]
    simpa only [hs, hH, Pi.single_eq_same] using
      (linear_coordinates H (embed n (Pi.single i 1)) i).symm
  calc
    mean (fun t ↦ dot t (H (witness t))) =
        ∑ i, ∑ s, H (Pi.single s 1) i * mean (fun t ↦ sign (t i) * witness t s) := by
      simp only [dot, linear_coordinates H (witness _) _, Finset.mul_sum, mean_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro s _
      rw [← mean_mul]
      congr 1
      funext t
      ring
    _ = ∑ i, a i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [mean_witness]
      change (∑ s, H (Pi.single s 1) i * (sign (s i) * a i)) = a i
      calc
        _ = a i * ∑ s, sign (s i) * H (Pi.single s 1) i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring
        _ = a i := by rw [hdiag i, mul_one]
    _ = constantValue n := by
      rw [← mean_sum]
      apply congrArg mean
      funext t
      rw [← Finset.sum_mul, ← sign_phase_mul (total t), mul_comm, total]

theorem affine_residual_lower {n : ℕ} (D : Cube n →ₗ[ℝ] Target n) (c : Target n) {r : ℝ}
    (hr : ∀ z, B z → l1 (walsh n z - (D (quotient n z) + c)) ≤ r) :
    constantValue n ≤ r := by
  let H := walsh n - D.comp (quotient n)
  have hH : ∀ x, H (embed n x) = x := by
    intro x
    simp [H]
  rw [← extension_test_mean H hH, ← mean_const n r]
  apply mean_le
  intro t
  let z := witness t
  have hz := witness_mem t
  have hneg : B (-z) := by
    intro s
    simpa only [Pi.neg_apply, abs_neg] using hz s
  have h1 : l1 (H z - c) ≤ r := by
    simpa only [H, LinearMap.sub_apply, LinearMap.comp_apply, sub_add_eq_sub_sub] using hr z hz
  have h2 : l1 (H z + c) ≤ r := by
    have he : walsh n (-z) - (D (quotient n (-z)) + c) = -(H z + c) := by
      simp only [map_neg, H, LinearMap.sub_apply, LinearMap.comp_apply]
      abel
    simpa only [he, l1, Pi.neg_apply, abs_neg] using hr (-z) hneg
  have hl : l1 (H z) ≤ r := by
    have hc (i : Fin n) : 2 * |H z i| ≤ |H z i - c i| + |H z i + c i| := by
      have he : H z i - c i + (H z i + c i) = 2 * H z i := by ring
      simpa only [he, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))] using
        abs_add_le (H z i - c i) (H z i + c i)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hc i)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
    simp only [l1, Pi.add_apply, Pi.sub_apply] at h1 h2
    unfold l1
    linarith
  exact (le_abs_self _).trans ((dot_le_l1 _ _).trans hl)

theorem affine_residual_attains {n : ℕ} (z : Cube n) (hz : B z) :
    l1 (walsh n z - ((0 : Cube n →ₗ[ℝ] Target n) (quotient n z) + 0)) ≤ constantValue n := by
  simpa using walsh_bound hz

end CoupledAffineRecovery

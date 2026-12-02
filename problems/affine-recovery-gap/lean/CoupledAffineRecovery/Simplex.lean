import CoupledAffineRecovery.Risk

open scoped BigOperators

namespace CoupledAffineRecovery

noncomputable def base (n : ℕ) : ℝ := (Fintype.card (Component n) : ℝ)⁻¹

noncomputable def scale (n : ℕ) : ℝ := base n / ((n : ℝ) + 2)

theorem base_pos (n : ℕ) : 0 < base n := by
  unfold base
  have hp : 0 < (Fintype.card (Component n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  positivity

theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  exact div_pos (base_pos n) (by positivity)

theorem walsh_coordinate_bound {n : ℕ} {z : Cube n} (hz : B z) (i : Fin n) :
    |walsh n z i| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · rw [← mean_const n (-1)]
    apply mean_le
    intro s
    apply (abs_le.mp ?_).1
    simpa only [abs_mul, abs_sign, one_mul] using hz s
  · rw [← mean_const n 1]
    apply mean_le
    intro s
    apply (abs_le.mp ?_).2
    simpa only [abs_mul, abs_sign, one_mul] using hz s

theorem quotient_bound {n : ℕ} {z : Cube n} (hz : B z) (s : Sign n) :
    |quotient n z s| ≤ (n : ℝ) + 1 := by
  change |z s - dot s (walsh n z)| ≤ _
  have hsum : l1 (walsh n z) ≤ (n : ℝ) := by
    unfold l1
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ walsh_coordinate_bound hz i
      _ = n := by simp
  have h := dot_le_l1 s (walsh n z)
  have ht := abs_sub_le (z s) 0 (dot s (walsh n z))
  simp only [sub_zero, zero_sub, abs_neg] at ht
  linarith [hz s]

theorem componentMap_bound {n : ℕ} {z : Cube (n + 1)} (hz : B z) (i : Component n)
    (p : Point n) : |componentMap n i z p| ≤ (n : ℝ) + 2 := by
  cases p with
  | target =>
    rw [componentMap_target, pair_apply, abs_mul, abs_div, abs_sign,
      abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    nlinarith only [walsh_coordinate_bound hz i.2, (show (0 : ℝ) ≤ n by positivity)]
  | sample s =>
    rw [componentMap_sample, sampleMap_apply]
    have hq : |quotient (n + 1) z s| ≤ (n : ℝ) + 2 := by
      have h := quotient_bound hz s
      rw [Nat.cast_succ] at h
      linarith
    split_ifs
    · exact hq
    · rwa [abs_neg]
    · rw [abs_zero]
      positivity
  | marker j s =>
    rw [componentMap_marker]
    have hq : |z s| ≤ (n : ℝ) + 2 := (hz s).trans (by linarith [show (0 : ℝ) ≤ n by positivity])
    split_ifs
    · exact hq
    · rwa [abs_neg]
    · rw [abs_zero]
      positivity

noncomputable def normalize {n : ℕ} (f : Family n) : Family n :=
  fun i p ↦ base n + scale n * f i p

noncomputable def unnormalize {n : ℕ} (f : Family n) : Family n :=
  fun i p ↦ (f i p - base n) / scale n

theorem normalize_unnormalize {n : ℕ} (f : Family n) : normalize (unnormalize f) = f := by
  ext i p
  simp only [normalize, unnormalize]
  field_simp [(scale_pos n).ne']
  ring

theorem normalize_injective (n : ℕ) : Function.Injective (normalize (n := n)) := by
  intro f g h
  ext i p
  have he := congrFun (congrFun h i) p
  change base n + scale n * f i p = base n + scale n * g i p at he
  apply mul_left_cancel₀ (scale_pos n).ne'
  linarith

noncomputable def simplexComponentModel (n : ℕ) (i : Component n) : Set (Point n → ℝ) :=
  (fun f : Point n → ℝ ↦ fun p ↦ base n + scale n * f p) '' componentModel n i

theorem convex_simplexComponentModel {n : ℕ} (i : Component n) :
    Convex ℝ (simplexComponentModel n i) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  refine ⟨a • x + b • y, convex_componentModel i hx hy ha hb hab, ?_⟩
  ext p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hbase := congrArg (fun c ↦ c * base n) hab
  nlinarith only [hbase]

theorem compact_simplexComponentModel {n : ℕ} (i : Component n) :
    IsCompact (simplexComponentModel n i) := by
  apply (compact_componentModel i).image
  exact continuous_pi fun p ↦ continuous_const.add (continuous_const.mul (continuous_apply p))

def SimplexModel {n : ℕ} (f : Family n) : Prop :=
  (∀ i, f i ∈ simplexComponentModel n i) ∧ ∀ p, ∑ i, f i p = 1

theorem normalize_sum {n : ℕ} (f : Family n) (p : Point n) :
    ∑ i, normalize f i p = 1 + scale n * ∑ i, f i p := by
  simp only [normalize, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Component n) : ℝ) * base n = 1 := by
    unfold base
    have hp : 0 < (Fintype.card (Component n) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    exact mul_inv_cancel₀ hp.ne'
  rw [hc]

theorem simplexModel_iff {n : ℕ} (g : Family n) :
    SimplexModel g ↔ ∃ f, Model f ∧ g = normalize f := by
  constructor
  · rintro ⟨hcomponent, hsum⟩
    let f := unnormalize g
    refine ⟨f, ⟨?_, ?_⟩, (normalize_unnormalize g).symm⟩
    · intro i
      obtain ⟨w, hw, he⟩ := hcomponent i
      have hwf : f i = w := by
        funext p
        have hep := congrFun he p
        change (g i p - base n) / scale n = w p
        rw [← hep, add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ (scale_pos n).ne']
      simpa only [hwf] using hw
    · intro p
      have he := normalize_sum f p
      change (∑ i, normalize (unnormalize g) i p) = _ at he
      rw [normalize_unnormalize, hsum p] at he
      have hz : scale n * (∑ i, f i p) = 0 := by linarith
      exact (mul_eq_zero.mp hz).resolve_left (scale_pos n).ne'
  · rintro ⟨f, ⟨hcomponent, hsum⟩, rfl⟩
    refine ⟨fun i ↦ ⟨f i, hcomponent i, rfl⟩, fun p ↦ ?_⟩
    rw [normalize_sum, hsum p, mul_zero, add_zero]

theorem simplex_nonneg {n : ℕ} {g : Family n} (hg : SimplexModel g) (i : Component n)
    (p : Point n) : 0 ≤ g i p := by
  obtain ⟨f, hf, rfl⟩ := (simplexModel_iff g).mp hg
  obtain ⟨z, hz, rfl⟩ := (model_iff f).mp hf
  have hb := (abs_le.mp (componentMap_bound hz i p)).1
  change 0 ≤ base n + scale n * componentMap n i z p
  have h := mul_le_mul_of_nonneg_left hb (scale_pos n).le
  have he : scale n * ((n : ℝ) + 2) = base n :=
    div_mul_cancel₀ _ (by positivity)
  rw [mul_neg, he] at h
  linarith

end CoupledAffineRecovery

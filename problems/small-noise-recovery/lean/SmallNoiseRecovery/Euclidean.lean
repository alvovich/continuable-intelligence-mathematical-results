import SmallNoiseRecovery.Basic

/-! # The Euclidean-noise weight program

In this instance the weight constraints of the Euclidean-noise program are `c ≥ 1` and
`c + d ≥ 3/2` with `c, d ≥ 0`. The optimizer `(1, 1/2)` gives the squared error
`1 + η²/2` and the decoder `Q(y₁/3, y₂/3, 0, 0)` for the Euclidean noise ball. The bound
applies to the contained `ℓ₁` noise ball, where the same zero-report witness is feasible.
-/
namespace SmallNoiseRecovery

noncomputable section

/-- Feasibility for the Euclidean-noise weight program:
`c ‖f‖² + d ‖Λf‖² ≥ ‖Qf‖²` for every state `f`, with `c, d ≥ 0`. -/
def EuclidFeasible (c d : ℝ) : Prop :=
  0 ≤ c ∧ 0 ≤ d ∧ ∀ f : State, targetSq f ≤ c * stateSq f + d * reportSq (observe f)

/-- The Euclidean-noise weight constraints are `c ≥ 1`, `d ≥ 0` and `c + d ≥ 3/2`. -/
theorem euclidFeasible_iff (c d : ℝ) :
    EuclidFeasible c d ↔ 1 ≤ c ∧ 0 ≤ d ∧ 3 / 2 ≤ c + d := by
  constructor
  · rintro ⟨_, hd, h⟩
    have hc := h (0, 0, 1, 0)
    have hs := h (1, 0, 0, 0)
    norm_num [stateSq, targetSq, reportSq, observe] at hc hs
    exact ⟨hc, hd, by linarith⟩
  · rintro ⟨hc, hd, hs⟩
    refine ⟨by linarith, hd, ?_⟩
    rintro ⟨x₁, x₂, z, w⟩
    have h₁ := mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg x₁)
    have h₂ := mul_nonneg (show (0 : ℝ) ≤ c + d - 5 / 4 by linarith) (sq_nonneg x₂)
    have hz := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg z)
    have hw := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg w)
    simp only [targetSq, stateSq, reportSq, observe]
    nlinarith only [h₁, h₂, hz, hw]

/-- The Euclidean-noise program has the same feasible weights as the zero-report program in
direction one. -/
theorem euclidFeasible_iff_lower (c d : ℝ) : EuclidFeasible c d ↔ LowerFeasible .first c d := by
  rw [euclidFeasible_iff, lowerFeasible_iff]
  norm_num [weight]

/-- The optimizer `(1, 1/2)` is the unique minimizer of `c + η²d`, with value `1 + η²/2`. -/
theorem euclid_weight_unique {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    EuclidFeasible 1 (1 / 2) ∧ objective η 1 (1 / 2) = 1 + η ^ 2 / 2 ∧
      ∀ c d, EuclidFeasible c d →
        objective η 1 (1 / 2) ≤ objective η c d ∧
          (objective η c d = objective η 1 (1 / 2) ↔ c = 1 ∧ d = 1 / 2) := by
  have hw : weight .first - 1 = 1 / 2 := by norm_num [weight]
  obtain ⟨hf, hb⟩ := lower_unique .first hη hη₁
  rw [hw] at hf hb
  refine ⟨(euclidFeasible_iff_lower 1 _).2 hf, by unfold objective; ring, fun c d h => ?_⟩
  exact hb c d ((euclidFeasible_iff_lower c d).1 h)

/-- The decoder of the Euclidean-noise result before the target map: `(y₁/3, y₂/3, 0, 0)`. -/
def euclidDecoder (y : Report) : State := (y.1 / 3, y.2 / 3, 0, 0)

theorem euclidDecoder_linear : ∃ T : Report →ₗ[ℝ] State, ∀ y, T y = euclidDecoder y := by
  refine ⟨{ toFun := euclidDecoder, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · rintro ⟨x, y⟩ ⟨u, v⟩
    simp [euclidDecoder, add_div]
  · rintro t ⟨x, y⟩
    simp [euclidDecoder, mul_div_assoc]

/-- The Euclidean noise ball `‖e‖₂ ≤ η`. -/
def EuclidNoise (η : ℝ) (e : Report) : Prop := reportSq e ≤ η ^ 2

/-- A uniform bound over the Euclidean noise ball. -/
def EuclidBounds (η : ℝ) (D : Report → State) (b : ℝ) : Prop :=
  ∀ f e, Model f → EuclidNoise η e → loss D f e ≤ b

theorem euclidDecoder_loss_bound (f : State) (e : Report) :
    loss euclidDecoder f e ≤ stateSq f + (1 / 2) * reportSq e := by
  rcases f with ⟨x₁, x₂, z, w⟩
  rcases e with ⟨e₁, e₂⟩
  have h₁ := shrinkage (3 / 2) x₁ e₁ (by norm_num)
  have h₂ := shrinkage (3 / 2) x₂ e₂ (by norm_num)
  norm_num at h₁ h₂
  have h₃ : (5 / 4 : ℝ) * (x₂ - (x₂ + e₂) / 3) ^ 2 ≤ (3 / 2) * (x₂ - (x₂ + e₂) / 3) ^ 2 :=
    mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  simp only [loss, targetSq, stateSq, reportSq, euclidDecoder, observe, Prod.fst_add,
    Prod.snd_add, Prod.mk_sub_mk, sub_zero]
  nlinarith only [h₁, h₂, h₃]

/-- The decoder has squared error at most `1 + η²/2` over the Euclidean noise ball. -/
theorem euclid_bound {η : ℝ} : EuclidBounds η euclidDecoder (1 + η ^ 2 / 2) := by
  intro f e hf he
  change stateSq f ≤ 1 at hf
  change reportSq e ≤ η ^ 2 at he
  nlinarith only [euclidDecoder_loss_bound f e, hf, he]

/-- The zero-report witness lies in the Euclidean noise ball and attains the bound. -/
theorem euclid_witness {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    Model (firstWitness η) ∧ EuclidNoise η (axis .first η) ∧
      loss euclidDecoder (firstWitness η) (axis .first η) = 1 + η ^ 2 / 2 := by
  obtain ⟨hm, _, _, _, hr, _, hw⟩ := optimal_fiber_witness hη hη₁
  refine ⟨hm, by simp [EuclidNoise, reportSq, axis], ?_⟩
  rw [loss, hr]
  have h : euclidDecoder 0 = 0 := by simp [euclidDecoder]
  rwa [h, sub_zero]

/-- The squared worst-case error of the decoder over the Euclidean noise ball is the attained
value `1 + η²/2`. -/
theorem euclid_worst_case {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    IsGreatest {b : ℝ | ∃ f e, Model f ∧ EuclidNoise η e ∧ loss euclidDecoder f e = b}
      (1 + η ^ 2 / 2) := by
  obtain ⟨hm, hn, hl⟩ := euclid_witness hη hη₁
  refine ⟨⟨firstWitness η, axis .first η, hm, hn, hl⟩, ?_⟩
  rintro b ⟨f, e, hf, he, rfl⟩
  exact euclid_bound f e hf he

/-- The `ℓ₁` noise ball is contained in the Euclidean noise ball. -/
theorem noise_subset_euclid {η : ℝ} {e : Report} (h : Noise η e) : EuclidNoise η e :=
  noise_sq_bound h

/-- On the Euclidean noise ball no decoder has a uniform bound below `1 + η²/2`, and the
decoder attains it. -/
theorem euclid_minimax_exact {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    IsLeast {b : ℝ | ∃ D, EuclidBounds η D b} (1 + η ^ 2 / 2) := by
  refine ⟨⟨euclidDecoder, euclid_bound⟩, ?_⟩
  rintro b ⟨D, hD⟩
  exact every_decoder_bound hη hη₁ D fun f e hf he => hD f e hf (noise_subset_euclid he)

/-- The Euclidean bound applies to the contained `ℓ₁` noise ball. -/
theorem euclid_bound_l1 {η : ℝ} : Bounds η euclidDecoder (1 + η ^ 2 / 2) :=
  fun f e hf he => euclid_bound f e hf (noise_subset_euclid he)

/-- The same zero-report witness is feasible for the `ℓ₁` noise ball, so the bound is the
attained worst case there. -/
theorem euclid_worst_case_l1 {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    Noise η (axis .first η) ∧
      IsGreatest {b : ℝ | ∃ f e, Model f ∧ Noise η e ∧ loss euclidDecoder f e = b}
        (1 + η ^ 2 / 2) := by
  obtain ⟨hm, _, hl⟩ := euclid_witness hη hη₁
  refine ⟨axis_noise .first hη, ⟨firstWitness η, axis .first η, hm, axis_noise .first hη, hl⟩,
    ?_⟩
  rintro b ⟨f, e, hf, he, rfl⟩
  exact euclid_bound_l1 f e hf he

end

end SmallNoiseRecovery

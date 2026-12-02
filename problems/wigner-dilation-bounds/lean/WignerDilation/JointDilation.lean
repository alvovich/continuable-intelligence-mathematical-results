import WignerDilation.Effects
import WignerDilation.Support.BinaryAttainment

/-! # Binary marginals and their simultaneous projection and frame realizations -/

namespace WignerDilation

open Matrix
open scoped BigOperators ComplexOrder

variable {n : Type*} [DecidableEq n] {d : ℕ}

omit [DecidableEq n] in
private theorem marginal_sign_identity (E : Signs (Fin d) → Matrix n n ℂ) (a : Fin d) :
    (∑ b, sign b a • E b) =
      (2 : ℝ) • (∑ b, if b a then E b else 0) - ∑ b, E b := by
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  cases hb : b a <;> simp [sign, hb, two_smul ℝ]

/-- For the same given positive family, the sign moments and binary marginals are equivalent. -/
theorem joint_iff_binary_marginals {Y : Fin d → Matrix n n ℂ}
    {E : Signs (Fin d) → Matrix n n ℂ} :
    Joint Y E ↔
      (∀ ε, (E ε).PosSemidef) ∧ (∑ ε, E ε) = 1 ∧
        ∀ i, (∑ ε, if ε i then E ε else 0) = (2 : ℝ)⁻¹ • (1 + Y i) := by
  constructor
  · intro h
    refine ⟨h.positive, h.total, fun i => ?_⟩
    have hm := marginal_sign_identity E i
    rw [h.total, h.moment i] at hm
    have hh : (2 : ℝ) • (∑ ε, if ε i then E ε else 0) = 1 + Y i := by
      rw [eq_sub_iff_add_eq] at hm
      simpa only [add_comm] using hm.symm
    rw [← hh, smul_smul]
    norm_num
  · rintro ⟨hp, ht, hm⟩
    refine ⟨hp, ht, fun i => ?_⟩
    rw [marginal_sign_identity, hm, ht, smul_smul]
    norm_num

variable [Fintype n]

open Support

/-- The same parent yields commuting projection compressions and an attained minimum among
smooth periodic frames in arbitrary finite external dimension. -/
theorem joint_attainment_dilation {Y : Fin d → Matrix n n ℂ}
    {E : Signs (Fin d) → Matrix n n ℂ}
    (hY : ∀ i, (Y i).IsHermitian) (hE : Joint Y E) :
    let P : Fin d → Matrix n n ℂ := fun i => (2 : ℝ)⁻¹ • (1 + Y i)
    IsLeast (BinaryAttainment.energyValues P) (BinaryAttainment.baseline P) ∧
      BinaryAttainment.HasCommutingDilation P := by
  let P : Fin d → Matrix n n ℂ := fun i => (2 : ℝ)⁻¹ • (1 + Y i)
  have hP (i : Fin d) : (P i).IsHermitian :=
    (Matrix.isHermitian_one.add (hY i)).smul (IsSelfAdjoint.all _)
  have h : PositiveDilation.Compatible P := ⟨E, joint_iff_binary_marginals.mp hE⟩
  refine ⟨⟨BinaryAttainment.compatible_attained P hP h, ?_⟩,
    PositiveDilation.compatible_has_dilation P h⟩
  rintro z ⟨r, X, G, hX, rfl⟩
  exact BinaryAttainment.energy_lower_bound P hP X G hX

/-- The explicit quadratic effects realize both conclusions under the operator square-sum bound. -/
theorem squareSumEffects_attainment_dilation {Y : Fin d → Matrix n n ℂ}
    (hY : ∀ i, (Y i).IsHermitian) (hR : (1 - ∑ i, Y i * Y i).PosSemidef) :
    let P : Fin d → Matrix n n ℂ := fun i => (2 : ℝ)⁻¹ • (1 + Y i)
    IsLeast (BinaryAttainment.energyValues P) (BinaryAttainment.baseline P) ∧
      BinaryAttainment.HasCommutingDilation P :=
  joint_attainment_dilation hY (squareSumEffects_joint hY hR)

end WignerDilation

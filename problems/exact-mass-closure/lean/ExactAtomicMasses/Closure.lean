import ExactAtomicMasses.Interval
import Mathlib.Topology.Order.DenselyOrdered

/-! # The closure of the exact mass set -/

open scoped ComplexOrder

namespace ExactAtomicMasses

open Set Matrix

private theorem continuous_a : Continuous a :=
  Complex.continuous_re.comp (continuous_id.matrix_elem 0 0)

private theorem continuous_d : Continuous d :=
  Complex.continuous_re.comp (continuous_id.matrix_elem 1 1)

/-- Positivity is closed in the usual finite matrix topology. -/
theorem isClosed_posSemidef : IsClosed {A : Mass | A.PosSemidef} := by
  have hquad (v : Fin 2 → ℂ) : Continuous fun A : Mass => star v ⬝ᵥ (A *ᵥ v) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have heq : {A : Mass | A.PosSemidef} =
      {A : Mass | Aᴴ = A} ∩ ⋂ v : Fin 2 → ℂ, {A : Mass | 0 ≤ star v ⬝ᵥ (A *ᵥ v)} := by
    ext A
    simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [heq]
  exact (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun v => isClosed_le continuous_const (hquad v))

private theorem exact_subset_slice : {A : Mass | ExactMass A} ⊆
    {A : Mass | A.PosSemidef ∧ a A + 2 * d A ≤ 1} := by
  intro A hA
  obtain ⟨hA, h | ⟨_, h⟩⟩ := (exactMass_iff A).mp hA
  · subst A
    exact ⟨hA, by simp⟩
  · exact ⟨hA, h⟩

/-- Every matrix in the closed slice is a limit of exact masses. -/
theorem closure_exactMass : closure {A : Mass | ExactMass A} =
    {A : Mass | A.PosSemidef ∧ a A + 2 * d A ≤ 1} := by
  apply Subset.antisymm
  · have hclosed : IsClosed {A : Mass | A.PosSemidef ∧ a A + 2 * d A ≤ 1} :=
      isClosed_posSemidef.inter <| isClosed_le
        (continuous_a.add (continuous_const.mul continuous_d)) continuous_const
    exact closure_minimal exact_subset_slice hclosed
  · intro A hA
    let f (t : ℝ) : Mass := (1 - t) • A + t • diag 0 (1 / 4)
    have hf : Continuous f := by
      exact ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hfzero : f 0 = A := by simp [f]
    have hzero : (0 : ℝ) ∈ closure (Ioc 0 1) := by
      rw [closure_Ioc zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    have hsub : f '' Ioc 0 1 ⊆ {A : Mass | ExactMass A} := by
      rintro _ ⟨t, ht, rfl⟩
      have hpos : 0 < t := ht.1
      have hle : t ≤ 1 := ht.2
      have hA' := hA.1
      have hP : (diag 0 (1 / 4)).PosSemidef := diag_posSemidef le_rfl (by norm_num)
      have hp : (f t).PosSemidef := (hA'.smul (sub_nonneg.mpr hle)).add (hP.smul hpos.le)
      have ha : a (f t) = (1 - t) * a A := by
        simp [f, a, diag]
      have hd : d (f t) = (1 - t) * d A + t * (1 / 4) := by
        simp [f, d, diag]
      refine (exactMass_iff _).mpr ⟨hp, Or.inr ⟨?_, ?_⟩⟩
      · rw [hd]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hle) (d_nonneg hA'))
          (mul_pos hpos (by norm_num))
      · have hb := mul_le_mul_of_nonneg_left hA.2 (sub_nonneg.mpr hle)
        rw [ha, hd]
        nlinarith
    rw [← hfzero]
    exact closure_mono hsub (mem_closure_image hf.continuousAt hzero)

/-- The missing limit masses form precisely the first-coordinate segment with its far endpoint
excluded. -/
theorem missing_masses : closure {A : Mass | ExactMass A} \ {A : Mass | ExactMass A} =
    (fun u : ℝ => diag u 0) '' Ico 0 1 := by
  ext A
  constructor
  · rintro ⟨h, hn⟩
    rw [closure_exactMass] at h
    have hp := h.1
    have he : d A = 0 := by
      by_contra hz
      exact hn ((exactMass_iff A).mpr ⟨hp, Or.inr
        ⟨lt_of_le_of_ne (d_nonneg hp) (Ne.symm hz), h.2⟩⟩)
    have hlt : a A < 1 := by
      by_contra hh
      have hb := h.2
      have h1 : a A = 1 := by linarith
      exact hn ((exactMass_iff A).mpr ⟨hp, Or.inl (by rw [eq_diag_of_d_eq_zero hp he, h1])⟩)
    exact ⟨a A, ⟨a_nonneg hp, hlt⟩, (eq_diag_of_d_eq_zero hp he).symm⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [closure_exactMass]
      exact ⟨diag_posSemidef hu.1 le_rfl, by simpa using hu.2.le⟩
    · intro h
      rcases ((exactMass_iff _).mp h).2 with he | he
      · have he' := congrArg a he
        simp only [a_diag] at he'
        exact hu.2.ne he'
      · simpa using he.1

/-- Exact masses can fail to be closed on a compact interval with continuous tests. -/
theorem not_isClosed_exactMass : ¬ IsClosed {A : Mass | ExactMass A} := by
  intro hc
  have hm : diag 0 0 ∈ (fun u : ℝ => diag u 0) '' Ico 0 1 :=
    ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
  rw [← missing_masses, hc.closure_eq] at hm
  exact hm.2 hm.1


/-- In this interval model the downward closure is exactly the topological closure. -/
theorem downward_exactMass_eq_closure :
    {A : Mass | A.PosSemidef ∧ ∃ B, ExactMass B ∧ (B - A).PosSemidef} =
      closure {A : Mass | ExactMass A} := by
  rw [closure_exactMass]
  ext A
  constructor
  · rintro ⟨hA, B, hB, hBA⟩
    have hB' := (exact_subset_slice hB).2
    have ha := a_nonneg hBA
    have hd := d_nonneg hBA
    simp only [a, d, Matrix.sub_apply, Complex.sub_re] at ha hd
    exact ⟨hA, by unfold a d at hB' ⊢; linarith⟩
  · intro hA
    have hA' := hA.1
    by_cases hd : 0 < d A
    · exact ⟨hA', A, (exactMass_iff A).mpr ⟨hA', Or.inr ⟨hd, hA.2⟩⟩,
        by simpa only [sub_self] using Matrix.PosSemidef.zero⟩
    · have hz : d A = 0 := le_antisymm (le_of_not_gt hd) (d_nonneg hA')
      have hle : a A ≤ 1 := by simpa only [hz, mul_zero, add_zero] using hA.2
      refine ⟨hA', diag 1 0, (exactMass_iff _).mpr ⟨diag_posSemidef zero_le_one le_rfl,
        Or.inl rfl⟩, ?_⟩
      have hsub : diag 1 0 - A = diag (1 - a A) 0 := by
        rw [eq_diag_of_d_eq_zero hA' hz]
        simp only [a_diag]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [diag]
      rw [hsub]
      exact diag_posSemidef (sub_nonneg.mpr hle) le_rfl

end ExactAtomicMasses

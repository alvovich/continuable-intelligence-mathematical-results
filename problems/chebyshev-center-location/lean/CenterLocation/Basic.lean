import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# A Chebyshev center outside the proposed recovery subspace

The model uses an oblique projection, an observation with orthonormal rows,
and equal model and error tolerances.
-/

open Set Metric
open scoped Matrix

namespace CenterLocation

abbrev State := EuclideanSpace ℝ (Fin 3)
abbrev Report := EuclideanSpace ℝ (Fin 2)

/-- The projection defining the model prior. -/
noncomputable def modelProjection : State →ₗ[ℝ] State :=
  ( (!![1, 0, 0; 0, 1, 0; 1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ)).toLpLin 2 2

/-- The observation map returns the first and third coordinates. -/
noncomputable def observation : State →ₗ[ℝ] Report :=
  ((!![1, 0, 0; 0, 0, 1] : Matrix (Fin 2) (Fin 3) ℝ)).toLpLin 2 2

/-- Datum for the stated example. -/
noncomputable def datum : Report := WithLp.toLp 2 ![7 / 4, 0]

private noncomputable def witness : State := WithLp.toLp 2 ![4 / 5, 2 / 5, 0]
/-- The upward shift that improves every proposed center in the plane. -/
noncomputable def verticalShift : State := WithLp.toLp 2 ![0, 1 / 16, 0]

private theorem modelProjection_coordinates (v : State) :
    modelProjection v = WithLp.toLp 2 ![v 0, v 1, v 0 - v 1] := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;>
    simp [modelProjection, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_succ,
      sub_eq_add_neg]

private theorem observation_coordinates (v : State) :
    observation v = WithLp.toLp 2 ![v 0, v 2] := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;>
    simp [observation, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_succ]

private theorem observation_adjoint_coordinates (y : Report) :
    observation.adjoint y = WithLp.toLp 2 ![y 0, 0, y 1] := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint
    (!![1, 0, 0; 0, 0, 1] : Matrix (Fin 2) (Fin 3) ℝ)
  change _ = observation.adjoint at h
  rw [← h]
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Fin.sum_univ_succ]

/-- The model map is a projection. -/
theorem modelProjection_idempotent :
    modelProjection.comp modelProjection = modelProjection := by
  ext v
  rw [LinearMap.comp_apply, modelProjection_coordinates v, modelProjection_coordinates]
  rfl

/-- The observation has orthonormal rows in the Euclidean inner product. -/
theorem observation_coisometry : observation.comp observation.adjoint = LinearMap.id := by
  apply LinearMap.ext
  intro y
  rw [LinearMap.comp_apply, observation_adjoint_coordinates, observation_coordinates]
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

/-- This projection is oblique. -/
theorem modelProjection_not_selfAdjoint : modelProjection.adjoint ≠ modelProjection := by
  intro h
  let e₁ : State := WithLp.toLp 2 ![1, 0, 0]
  let e₃ : State := WithLp.toLp 2 ![0, 0, 1]
  have he := LinearMap.adjoint_inner_left modelProjection e₃ e₁
  rw [h, modelProjection_coordinates, modelProjection_coordinates] at he
  norm_num [e₁, e₃, PiLp.inner_apply, Fin.sum_univ_succ] at he

/-- With the model subspace equal to the kernel, the proposed center subspace is
the plane with second coordinate zero. -/
theorem proposed_plane (c : State) :
    c ∈ modelProjection.ker ⊔ observation.adjoint.range ↔ c 1 = 0 := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨v, hv, _, ⟨y, rfl⟩, rfl⟩
    have hv₁ := congrArg (fun q : State => q 1) (LinearMap.mem_ker.mp hv)
    rw [modelProjection_coordinates] at hv₁
    change v 1 = 0 at hv₁
    rw [observation_adjoint_coordinates]
    change v 1 + 0 = 0
    simpa using hv₁
  · intro hc
    refine ⟨0, Submodule.zero_mem _, c, ⟨observation c, ?_⟩, zero_add c⟩
    rw [observation_adjoint_coordinates, observation_coordinates]
    apply WithLp.ofLp_injective
    funext i
    fin_cases i <;> simp [hc]

/-- Local feasible set at a datum with both radii equal to one. -/
def fiber (y : Report) : Set State :=
  {v | ‖modelProjection v‖ ≤ 1 ∧ ‖y - observation v‖ ≤ 1}

private theorem model_norm_sq (v : State) :
    ‖modelProjection v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 0 - v 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, modelProjection_coordinates]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (v 0) ^ 2 + ((v 1) ^ 2 + (v 0 - v 1) ^ 2) = _
  ring

private theorem residual_norm_sq (y : Report) (v : State) :
    ‖y - observation v‖ ^ 2 = (y 0 - v 0) ^ 2 + (y 1 - v 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, observation_coordinates]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem report_distance_sq (y : Report) :
    ‖y - datum‖ ^ 2 = (y 0 - 7 / 4) ^ 2 + (y 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (y 0 - 7 / 4) ^ 2 + (y 1 - 0) ^ 2 = _
  rw [sub_zero]

/-- The same point witnesses strict feasibility for all the stated nearby data. -/
theorem strict_feasibility (y : Report) (hy : ‖y - datum‖ ≤ 1 / 100) :
    ∃ v : State, ‖modelProjection v‖ < 1 ∧ ‖y - observation v‖ < 1 := by
  have hp : ‖modelProjection witness‖ ^ 2 = 24 / 25 := by
    rw [model_norm_sq]
    norm_num [witness]
  have hd : ‖datum - observation witness‖ ^ 2 = (19 / 20 : ℝ) ^ 2 := by
    rw [residual_norm_sq]
    change (7 / 4 - 4 / 5 : ℝ) ^ 2 + (0 - 0) ^ 2 = _
    norm_num
  refine ⟨witness, ?_, ?_⟩
  · nlinarith [norm_nonneg (modelProjection witness)]
  · have h := norm_sub_le_norm_sub_add_norm_sub y datum (observation witness)
    have hd' : ‖datum - observation witness‖ = 19 / 20 :=
      (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hd
    linarith

/-- The feasible set is compact. -/
theorem compact_fiber (y : Report) (hy : ‖y - datum‖ ≤ 1 / 100) :
    IsCompact (fiber y) := by
  have hy' : ‖y - datum‖ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [report_distance_sq] at hy'
  have hy₁ : |y 1| ≤ 1 / 100 := by
    have hs : (y 1) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      linarith [sq_nonneg (y 0 - 7 / 4)]
    rwa [sq_le_sq, abs_of_nonneg (by norm_num : 0 ≤ (1 / 100 : ℝ))] at hs
  have hclosed : IsClosed (fiber y) :=
    (isClosed_le modelProjection.continuous_of_finiteDimensional.norm continuous_const).inter
      (isClosed_le (continuous_const.sub observation.continuous_of_finiteDimensional).norm
        continuous_const)
  refine (isCompact_closedBall (0 : State) 3).of_isClosed_subset hclosed ?_
  intro v hv
  obtain ⟨hp, ho⟩ := hv
  have hp' := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have ho' := pow_le_pow_left₀ (norm_nonneg _) ho 2
  rw [model_norm_sq] at hp'
  rw [residual_norm_sq] at ho'
  have hw : |y 1 - v 2| ≤ 1 := by
    have hs : (y 1 - v 2) ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith [sq_nonneg (y 0 - v 0)]
    rwa [sq_le_sq, abs_one] at hs
  have hw' : |v 2| ≤ 2 := by
    calc
      |v 2| = |y 1 - (y 1 - v 2)| := by ring_nf
      _ ≤ |y 1| + |y 1 - v 2| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hw'' : (v 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rwa [sq_le_sq, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have hn := EuclideanSpace.real_norm_sq_eq v
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hn
  change ‖v‖ ^ 2 = (v 0) ^ 2 + ((v 1) ^ 2 + (v 2) ^ 2) at hn
  rw [mem_closedBall, dist_zero_right]
  nlinarith [sq_nonneg (v 0 - v 1), norm_nonneg v]

private theorem first_coordinate_lower (y : Report) (hy : ‖y - datum‖ ≤ 1 / 100)
    (v : State) (hv : v ∈ fiber y) : 37 / 50 ≤ v 0 := by
  have hy' := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hv' := pow_le_pow_left₀ (norm_nonneg _) hv.2 2
  rw [report_distance_sq] at hy'
  rw [residual_norm_sq] at hv'
  have hy₀ : |y 0 - 7 / 4| ≤ 1 / 100 := by
    have hs : (y 0 - 7 / 4) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by linarith [sq_nonneg (y 1)]
    rwa [sq_le_sq, abs_of_nonneg (by norm_num : 0 ≤ (1 / 100 : ℝ))] at hs
  have hv₀ : |y 0 - v 0| ≤ 1 := by
    have hs : (y 0 - v 0) ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith [sq_nonneg (y 1 - v 2)]
    rwa [sq_le_sq, abs_one] at hs
  linarith [(abs_le.mp hy₀).1, (abs_le.mp hv₀).2]

/-- The reference datum gives the sharper first-coordinate lower bound. -/
theorem first_coordinate_at_datum (v : State) (hv : v ∈ fiber datum) : 3 / 4 ≤ v 0 := by
  have hv' := pow_le_pow_left₀ (norm_nonneg _) hv.2 2
  rw [residual_norm_sq] at hv'
  change (7 / 4 - v 0) ^ 2 + (0 - v 2) ^ 2 ≤ 1 ^ 2 at hv'
  have hs : (7 / 4 - v 0) ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith [sq_nonneg (0 - v 2)]
  rw [sq_le_sq, abs_one] at hs
  linarith [(abs_le.mp hs).2]

/-- Every feasible point stays strictly above the shift size. -/
theorem second_coordinate_lower (y : Report) (hy : ‖y - datum‖ ≤ 1 / 100)
    (v : State) (hv : v ∈ fiber y) : 1 / 16 < v 1 := by
  have hx := first_coordinate_lower y hy v hv
  have hp := pow_le_pow_left₀ (norm_nonneg _) hv.1 2
  rw [model_norm_sq] at hp
  by_contra! hz
  have hgap : 37 / 50 - 1 / 16 ≤ v 0 - v 1 := by linarith
  have hx2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (37 / 50 : ℝ)) hx 2
  have hg2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (37 / 50 - 1 / 16 : ℝ)) hgap 2
  nlinarith [sq_nonneg (v 1)]

/-- Translating a center candidate in the proposed plane strictly improves the
squared distance uniformly over the feasible set. -/
theorem squared_distance_improves (y : Report) (hy : ‖y - datum‖ ≤ 1 / 100)
    (v c : State) (hv : v ∈ fiber y) (hc : c ∈ modelProjection.ker ⊔ observation.adjoint.range) :
    ‖v - (c + verticalShift)‖ ^ 2 + 1 / 256 < ‖v - c‖ ^ 2 := by
  have hz := second_coordinate_lower y hy v hv
  have hplane := (proposed_plane c).mp hc
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (v 0 - (c 0 + 0)) ^ 2 + ((v 1 - (c 1 + 1 / 16)) ^ 2 +
    (v 2 - (c 2 + 0)) ^ 2) + 1 / 256 <
    (v 0 - c 0) ^ 2 + ((v 1 - c 1) ^ 2 + (v 2 - c 2) ^ 2)
  rw [hplane]
  nlinarith

/-- The maximum distance from a proposed center, written as a supremum. -/
noncomputable def worstDistance (y : Report) (c : State) : ℝ :=
  sSup (Set.range fun v : fiber y => ‖(v : State) - c‖)

/-- A Chebyshev center minimizes the worst distance over the ambient space. -/
def IsCenter (y : Report) (c : State) : Prop :=
  ∀ a : State, worstDistance y c ≤ worstDistance y a

private theorem exists_worst_point (y : Report) (hy : ‖y - datum‖ ≤ 1 / 100) (c : State) :
    IsGreatest (Set.range fun v : fiber y => ‖(v : State) - c‖) (worstDistance y c) := by
  obtain ⟨v, hp, hr⟩ := strict_feasibility y hy
  let : Nonempty (fiber y) := ⟨⟨v, hp.le, hr.le⟩⟩
  let : CompactSpace (fiber y) := isCompact_iff_compactSpace.mp (compact_fiber y hy)
  exact (isCompact_range (continuous_subtype_val.sub continuous_const).norm).isGreatest_sSup
    (Set.range_nonempty _)

/-- An actual center exists, by finite-dimensional compact minimization. -/
theorem exists_center (y : Report) (hy : ‖y - datum‖ ≤ 1 / 100) :
    ∃ c : State, IsCenter y c := by
  obtain ⟨v, hp, hr⟩ := strict_feasibility y hy
  let : CompactSpace (fiber y) := isCompact_iff_compactSpace.mp (compact_fiber y hy)
  let M := worstDistance y 0
  let v₀ : fiber y := ⟨v, hp.le, hr.le⟩
  have hbound (t : fiber y) : ‖(t : State)‖ ≤ M := by
    simpa using (exists_worst_point y hy 0).2 (Set.mem_range_self t)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound v₀)
  have hzero : (0 : State) ∈ closedBall 0 (2 * M) := by simpa using mul_nonneg zero_le_two hM
  have hcont : Continuous (worstDistance y) := by
    change Continuous (fun c : State => sSup (Set.range fun t : fiber y => ‖(t : State) - c‖))
    have h :=
      isCompact_univ.continuous_sSup
        (f := fun (c : State) (t : fiber y) => ‖(t : State) - c‖)
        (show Continuous (fun c : State × fiber y => ‖(c.2 : State) - c.1‖) by fun_prop)
    simpa only [Set.image_univ] using h
  obtain ⟨c, _, hc⟩ := (isCompact_closedBall (0 : State) (2 * M)).exists_isMinOn ⟨0, hzero⟩
    hcont.continuousOn
  refine ⟨c, fun a => ?_⟩
  by_cases ha : a ∈ closedBall 0 (2 * M)
  · exact hc ha
  · have ha' : 2 * M < ‖a‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using ha
    have ht := hbound v₀
    have hb := (exists_worst_point y hy a).2 (Set.mem_range_self v₀)
    have hn := norm_sub_le_norm_sub_add_norm_sub (0 : State) (v₀ : State) a
    simp only [zero_sub, norm_neg] at hn
    have hc0 : worstDistance y c ≤ M := hc hzero
    linarith

/-- The uniform gain persists for the squared worst-distance objective. -/
theorem squared_worstDistance_improves (y : Report) (hy : ‖y - datum‖ ≤ 1 / 100)
    (c : State) (hc : c ∈ modelProjection.ker ⊔ observation.adjoint.range) :
    worstDistance y (c + verticalShift) ^ 2 + 1 / 256 < worstDistance y c ^ 2 := by
  obtain ⟨v, hv⟩ := (exists_worst_point y hy (c + verticalShift)).1
  have hstrict := squared_distance_improves y hy (v : State) c v.2 hc
  have hb := (exists_worst_point y hy c).2 (Set.mem_range_self v)
  rw [← hv]
  exact hstrict.trans_le (pow_le_pow_left₀ (norm_nonneg _) hb 2)

/-- No Chebyshev center lies in the proposed subspace, throughout a closed
neighborhood of the reference datum. -/
theorem center_outside_proposed_plane (y : Report) (hy : ‖y - datum‖ ≤ 1 / 100)
    (c : State) (hc : IsCenter y c) : c ∉ modelProjection.ker ⊔ observation.adjoint.range := by
  intro hplane
  have himprove := squared_worstDistance_improves y hy c hplane
  obtain ⟨v, hv⟩ := (exists_worst_point y hy c).1
  have hnonneg : 0 ≤ worstDistance y c := hv ▸ norm_nonneg _
  have hs := pow_le_pow_left₀ hnonneg (hc (c + verticalShift)) 2
  linarith

/-- The proposed location fails at the reference datum, with existence and
exclusion both asserted. -/
theorem counterexample :
    (∃ c, IsCenter datum c) ∧
      ∀ c, IsCenter datum c → c ∉ modelProjection.ker ⊔ observation.adjoint.range := by
  have h : ‖datum - datum‖ ≤ (1 / 100 : ℝ) := by norm_num
  exact ⟨exists_center datum h, center_outside_proposed_plane datum h⟩

end CenterLocation

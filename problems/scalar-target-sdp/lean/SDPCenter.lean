import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A scalar target for the local recovery SDP

The observation reads the first coordinate of a Euclidean plane. The target reads
the linear functional with coefficients 3 and 4. The SDP is the one in
Foucart and Liao, *S-Procedure Relaxation*, equation (12).
-/

namespace SDPCenter

open Matrix

/-- The model space carries the Euclidean norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Coordinates in the Euclidean plane. -/
def point (x z : ℝ) : Plane := !₂[x, z]

@[simp] theorem point_zero (x z : ℝ) : point x z 0 = x := rfl

@[simp] theorem point_one (x z : ℝ) : point x z 1 = z := rfl

/-- The observed coordinate. -/
def observation (p : Plane) : ℝ := p 0

/-- The scalar quantity of interest. -/
def target (p : Plane) : ℝ := 3 * p 0 + 4 * p 1

/-- The datum and both error radii are one, and the model projector is the identity. -/
def fiber : Set Plane := {p | ‖p‖ ≤ 1 ∧ |observation p - 1| ≤ 1}

private theorem norm_sq (p : Plane) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The observation adjoint embeds a real number along the first coordinate. -/
theorem observation_adjoint (p : Plane) (y : ℝ) :
    inner ℝ (point y 0) p = y * observation p := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, observation, RCLike.inner_apply, mul_comm]

/-- The observation composed with its adjoint is the identity. -/
theorem observation_row_isometry (y : ℝ) : observation (point y 0) = y := rfl

/-- The norm constraints are exactly the right half of the Euclidean unit disk. -/
theorem mem_fiber_iff (p : Plane) :
    p ∈ fiber ↔ 0 ≤ p 0 ∧ (p 0) ^ 2 + (p 1) ^ 2 ≤ 1 := by
  change ‖p‖ ≤ 1 ∧ |p 0 - 1| ≤ 1 ↔ _
  rw [abs_le]
  have hp := norm_nonneg p
  have hs := norm_sq p
  constructor
  · rintro ⟨hn, hl, _⟩
    exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨hx, hsq⟩
    have hn : ‖p‖ ≤ 1 := by nlinarith
    exact ⟨hn, by constructor <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 0 - 1)]⟩

/-- The datum has a state satisfying both inequalities strictly. -/
theorem strictly_feasible : ∃ p : Plane, ‖p‖ < 1 ∧ |observation p - 1| < 1 := by
  refine ⟨point (1 / 2) 0, ?_, ?_⟩
  · have h := norm_sq (point (1 / 2) 0)
    simp at h
    nlinarith [norm_nonneg (point (1 / 2) 0)]
  · norm_num [observation]

/-- The feasible target image is exactly the interval with endpoints -4 and 5. -/
theorem target_image : target '' fiber = Set.Icc (-4 : ℝ) 5 := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hx, hsq⟩ := (mem_fiber_iff p).mp hp
    have hz : -1 ≤ p 1 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 + 1)]
    have hq : (target p) ^ 2 ≤ 25 := by
      unfold target
      nlinarith [sq_nonneg (4 * p 0 - 3 * p 1)]
    exact ⟨by unfold target; linarith, by nlinarith⟩
  · rintro ⟨hlo, hhi⟩
    let w := (y + 4) / 9
    have hw₀ : 0 ≤ w := by dsimp [w]; linarith
    have hw₁ : w ≤ 1 := by dsimp [w]; linarith
    refine ⟨point (3 * w / 5) (-1 + 9 * w / 5), ?_, ?_⟩
    · rw [mem_fiber_iff]
      simp only [point_zero, point_one]
      constructor
      · positivity
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hw₀ (sub_nonpos.mpr hw₁)]
    · simp [target, w]
      ring

/-- A center and radius enclose the target image and have least radius among all such pairs. -/
def IsTargetCenter (a r : ℝ) : Prop :=
  (∀ p ∈ fiber, |target p - a| ≤ r) ∧
    ∀ b s : ℝ, (∀ p ∈ fiber, |target p - b| ≤ s) → r ≤ s

/-- The unique center of the scalar target image is 1/2 and its radius is 9/2. -/
theorem target_center_iff (a r : ℝ) :
    IsTargetCenter a r ↔ a = 1 / 2 ∧ r = 9 / 2 := by
  have endpointLower : (-4 : ℝ) ∈ target '' fiber := by rw [target_image]; norm_num
  have endpointUpper : (5 : ℝ) ∈ target '' fiber := by rw [target_image]; norm_num
  obtain ⟨p, hp, hpt⟩ := endpointLower
  obtain ⟨q, hq, hqt⟩ := endpointUpper
  have encloses (v : Plane) (hv : v ∈ fiber) : |target v - 1 / 2| ≤ 9 / 2 := by
    have hmem : target v ∈ target '' fiber := ⟨v, hv, rfl⟩
    rw [target_image] at hmem
    exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  constructor
  · rintro ⟨ha, hmin⟩
    have hl := (abs_le.mp (ha p hp)).1
    have hh := (abs_le.mp (ha q hq)).2
    rw [hpt] at hl
    rw [hqt] at hh
    have hr := hmin (1 / 2) (9 / 2) encloses
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨encloses, ?_⟩
    intro b s hs
    have hl := (abs_le.mp (hs p hp)).1
    have hh := (abs_le.mp (hs q hq)).2
    rw [hpt] at hl
    rw [hqt] at hh
    linarith

/-- The first constraint of (12), with the target Gram matrix subtracted. -/
def firstBlock (c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c + d - 9, -12; -12, c - 16]

/-- The second constraint of (12), in the coordinates x, z and the auxiliary scalar. -/
def secondBlock (c d t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c + d, 0, d; 0, c, 0; d, 0, t]

/-- The row matrix of the observation. -/
def observationMatrix : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

/-- The row matrix of the target. -/
def targetMatrix : Matrix (Fin 1) (Fin 2) ℝ := !![3, 4]

/-- The weighted Gram operator in equation (12) for the identity projector. -/
def weightedGram (c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  c • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    d • (observationMatrix.transpose * observationMatrix)

/-- The first coordinate block is the source weighted Gram minus the target Gram. -/
theorem firstBlock_source (c d : ℝ) :
    firstBlock c d = weightedGram c d - targetMatrix.transpose * targetMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [firstBlock, weightedGram, observationMatrix, targetMatrix, mul_apply,
      Fin.sum_univ_one]

/-- The second coordinate block is the source augmented matrix with datum one. -/
theorem secondBlock_source (c d t : ℝ) :
    secondBlock c d t =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (weightedGram c d) (d • observationMatrix.transpose)
          (d • observationMatrix) (!![t] : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have e₀ : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 :=
    finSumFinEquiv_symm_apply_castAdd 0
  have e₁ : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 :=
    finSumFinEquiv_symm_apply_castAdd 1
  have e₂ : (finSumFinEquiv (m := 2) (n := 1)).symm ⟨2, by decide⟩ = Sum.inr 0 :=
    finSumFinEquiv_symm_apply_natAdd 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [secondBlock, weightedGram, observationMatrix, Matrix.reindex,
      e₀, e₁, e₂, mul_apply, Fin.sum_univ_one]

/-- The observation and target are the matrix row functionals in these coordinates. -/
theorem row_matrix_apply (p : Plane) :
    (observationMatrix *ᵥ (fun i => p i)) 0 = observation p ∧
      (targetMatrix *ᵥ (fun i => p i)) 0 = target p := by
  simp [mulVec, dotProduct, Fin.sum_univ_two, observationMatrix, targetMatrix, observation, target]

/-- Feasibility for the source SDP at the fixed datum. -/
def Feasible (c d t : ℝ) : Prop :=
  0 ≤ c ∧ 0 ≤ d ∧ (firstBlock c d).PosSemidef ∧ (secondBlock c d t).PosSemidef

/-- At the fixed datum the source objective is c + t. -/
def objective (c t : ℝ) : ℝ := c + t

private theorem first_quad (c d : ℝ) (v : Fin 2 → ℝ) :
    star v ⬝ᵥ (firstBlock c d *ᵥ v) =
      (c + d) * (v 0) ^ 2 + c * (v 1) ^ 2 - (3 * v 0 + 4 * v 1) ^ 2 := by
  simp [firstBlock, dotProduct, mulVec, Fin.sum_univ_two]
  ring

private theorem second_quad (c d t : ℝ) (v : Fin 3 → ℝ) :
    star v ⬝ᵥ (secondBlock c d t *ᵥ v) =
      (c + d) * (v 0) ^ 2 + c * (v 1) ^ 2 + 2 * d * v 0 * v 2 + t * (v 2) ^ 2 := by
  simp [secondBlock, dotProduct, mulVec, Fin.sum_univ_three]
  ring

private theorem first_hermitian (c d : ℝ) : (firstBlock c d).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [firstBlock, conjTranspose_apply]

private theorem second_hermitian (c d t : ℝ) : (secondBlock c d t).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [secondBlock, conjTranspose_apply]

private theorem first_nonneg (c d : ℝ) (h : (firstBlock c d).PosSemidef) (x z : ℝ) :
    0 ≤ (c + d) * x ^ 2 + c * z ^ 2 - (3 * x + 4 * z) ^ 2 := by
  simpa only [first_quad, Matrix.cons_val_zero, Matrix.cons_val_one] using
    h.dotProduct_mulVec_nonneg ![x, z]

private theorem second_nonneg (c d t : ℝ) (h : (secondBlock c d t).PosSemidef)
    (x z w : ℝ) : 0 ≤ (c + d) * x ^ 2 + c * z ^ 2 + 2 * d * x * w + t * w ^ 2 := by
  have hvec := h.dotProduct_mulVec_nonneg ![x, z, w]
  rw [second_quad] at hvec
  exact hvec

/-- For positive c and c+d, the first matrix is positive semidefinite exactly at the
scalar reciprocal bound given by the rank-one subtraction. -/
theorem firstBlock_posSemidef_iff {c d : ℝ} (hc : 0 < c) (hs : 0 < c + d) :
    (firstBlock c d).PosSemidef ↔ 9 / (c + d) + 16 / c ≤ 1 := by
  let s := c + d
  change (firstBlock c d).PosSemidef ↔ 9 / s + 16 / c ≤ 1
  change 0 < s at hs
  constructor
  · intro h
    have htest := first_nonneg c d h (3 / s) (4 / c)
    change 0 ≤ s * (3 / s) ^ 2 + c * (4 / c) ^ 2 - (3 * (3 / s) + 4 * (4 / c)) ^ 2 at htest
    have eqn : s * (3 / s) ^ 2 + c * (4 / c) ^ 2 - (3 * (3 / s) + 4 * (4 / c)) ^ 2 =
        (9 / s + 16 / c) * (1 - (9 / s + 16 / c)) := by
      field_simp
      ring
    rw [eqn] at htest
    have hp : 0 < 9 / s + 16 / c := by positivity
    linarith [(nonneg_of_mul_nonneg_right htest hp)]
  · intro h
    apply PosSemidef.of_dotProduct_mulVec_nonneg (first_hermitian c d)
    intro v
    rw [first_quad]
    let x := v 0
    let z := v 1
    change 0 ≤ s * x ^ 2 + c * z ^ 2 - (3 * x + 4 * z) ^ 2
    have eqn : s * x ^ 2 + c * z ^ 2 - (3 * x + 4 * z) ^ 2 =
        (1 - (9 / s + 16 / c)) * (s * x ^ 2 + c * z ^ 2) +
          (4 * s * x - 3 * c * z) ^ 2 / (s * c) := by
      field_simp
      ring
    rw [eqn]
    have hh : 0 ≤ 1 - (9 / s + 16 / c) := sub_nonneg.mpr h
    positivity

/-- The auxiliary matrix constraint is exactly the scalar Schur complement. -/
theorem secondBlock_posSemidef_iff {c d t : ℝ} (hc : 0 ≤ c) (hs : 0 < c + d) :
    (secondBlock c d t).PosSemidef ↔ d ^ 2 / (c + d) ≤ t := by
  let s := c + d
  change (secondBlock c d t).PosSemidef ↔ d ^ 2 / s ≤ t
  change 0 < s at hs
  have expand (x z w : ℝ) :
      s * x ^ 2 + c * z ^ 2 + 2 * d * x * w + t * w ^ 2 =
        s * (x + d * w / s) ^ 2 + c * z ^ 2 + (t - d ^ 2 / s) * w ^ 2 := by
    field_simp
    ring
  constructor
  · intro h
    have htest := second_nonneg c d t h (-d / s) 0 1
    change 0 ≤ s * (-d / s) ^ 2 + c * 0 ^ 2 + 2 * d * (-d / s) * 1 + t * 1 ^ 2 at htest
    rw [expand] at htest
    simpa [neg_div] using htest
  · intro h
    apply PosSemidef.of_dotProduct_mulVec_nonneg (second_hermitian c d t)
    intro v
    rw [second_quad]
    change 0 ≤ s * (v 0) ^ 2 + c * (v 1) ^ 2 + 2 * d * v 0 * v 2 + t * (v 2) ^ 2
    rw [expand]
    have hh : 0 ≤ t - d ^ 2 / s := sub_nonneg.mpr h
    positivity


/-- The exact feasible domain expressed as scalar inequalities. In particular c is positive. -/
theorem feasible_iff (c d t : ℝ) :
    Feasible c d t ↔
      0 < c ∧ 0 ≤ d ∧ 9 / (c + d) + 16 / c ≤ 1 ∧ d ^ 2 / (c + d) ≤ t := by
  constructor
  · rintro ⟨hc, hd, hfirst, hsecond⟩
    have hc' : 0 < c := by linarith [first_nonneg c d hfirst 0 1]
    have hs : 0 < c + d := by linarith
    exact ⟨hc', hd, (firstBlock_posSemidef_iff hc' hs).mp hfirst,
      (secondBlock_posSemidef_iff hc hs).mp hsecond⟩
  · rintro ⟨hc, hd, hfirst, hsecond⟩
    have hs : 0 < c + d := by linarith
    exact ⟨hc.le, hd, (firstBlock_posSemidef_iff hc hs).mpr hfirst,
      (secondBlock_posSemidef_iff hc.le hs).mpr hsecond⟩

/-- The admissible domain for the normalized first weight. -/
def unitWeights : Set ℝ := Set.Ioc 0 1

/-- The minimum scale at the normalized weight u. -/
noncomputable def lowerScale (u : ℝ) : ℝ := 9 + 16 / u

/-- The objective after both tight constraints have been substituted. -/
noncomputable def reducedObjective (u : ℝ) : ℝ := 9 * u ^ 2 + 7 * u - 7 + 16 / u

private theorem lowerScale_pos {u : ℝ} (hu : 0 < u) : 0 < lowerScale u := by
  unfold lowerScale
  positivity

private theorem reducedObjective_factor {u : ℝ} (hu : 0 < u) :
    reducedObjective u = lowerScale u * (u ^ 2 - u + 1) := by
  unfold reducedObjective lowerScale
  field_simp
  ring

/-- Every feasible SDP triple bounds the scalar objective at its normalized weight. -/
theorem reducedObjective_le_of_feasible {c d t : ℝ} (h : Feasible c d t) :
    c / (c + d) ∈ unitWeights ∧ reducedObjective (c / (c + d)) ≤ objective c t := by
  obtain ⟨hc, hd, hfirst, hsecond⟩ := (feasible_iff c d t).mp h
  let s := c + d
  let u := c / s
  have hs : 0 < s := by dsimp [s]; linarith
  have hu : 0 < u := div_pos hc hs
  have hule : u ≤ 1 := (div_le_one hs).mpr (by dsimp [s]; linarith)
  refine ⟨⟨hu, hule⟩, ?_⟩
  change reducedObjective u ≤ c + t
  change 9 / s + 16 / c ≤ 1 at hfirst
  change d ^ 2 / s ≤ t at hsecond
  have scale : lowerScale u ≤ s := by
    have hm := mul_le_mul_of_nonneg_left hfirst hs.le
    have eqn : lowerScale u = s * (9 / s + 16 / c) := by
      dsimp [lowerScale, u]
      field_simp
    rwa [← eqn, mul_one] at hm
  have factor : 0 ≤ u ^ 2 - u + 1 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have obj : s * (u ^ 2 - u + 1) = c + d ^ 2 / s := by
    dsimp [u, s]
    change c + d > 0 at hs
    field_simp
    ring
  rw [reducedObjective_factor hu]
  calc
    lowerScale u * (u ^ 2 - u + 1) ≤ s * (u ^ 2 - u + 1) :=
      mul_le_mul_of_nonneg_right scale factor
    _ = c + d ^ 2 / s := obj
    _ ≤ c + t := add_le_add_right hsecond c

/-- Every normalized weight has a feasible triple whose value is the reduced objective. -/
theorem feasible_of_unitWeight {u : ℝ} (hu : u ∈ unitWeights) :
    ∃ c d t : ℝ, Feasible c d t ∧ c / (c + d) = u ∧ objective c t = reducedObjective u := by
  have hu₀ : 0 < u := hu.1
  have hu₁ : u ≤ 1 := hu.2
  let s := lowerScale u
  have hs : 0 < s := lowerScale_pos hu₀
  let c := u * s
  let d := (1 - u) * s
  let t := (1 - u) ^ 2 * s
  have hc : 0 < c := mul_pos hu₀ hs
  have hd : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hu₁) hs.le
  have hcd : c + d = s := by dsimp [c, d]; ring
  refine ⟨c, d, t, (feasible_iff c d t).mpr ⟨hc, hd, ?_, ?_⟩, ?_, ?_⟩
  · rw [hcd]
    dsimp [c]
    have h : 9 / s + 16 / (u * s) = 1 := by
      field_simp
      dsimp [s, lowerScale]
      field_simp
    exact h.le
  · rw [hcd]
    have h : d ^ 2 / s = t := by
      dsimp [d, t]
      field_simp
    exact h.le
  · rw [hcd]
    dsimp [c]
    field_simp
  · rw [reducedObjective_factor hu₀]
    change c + t = s * (u ^ 2 - u + 1)
    dsimp [c, t]
    ring

/-- A feasible triple is an optimizer for the original SDP. -/
def IsSDPMinimizer (c d t : ℝ) : Prop :=
  Feasible c d t ∧ ∀ c' d' t' : ℝ, Feasible c' d' t' → objective c t ≤ objective c' t'

/-- The source SDP attains its minimum on this example. -/
theorem exists_sdp_minimizer : ∃ c d t : ℝ, IsSDPMinimizer c d t := by
  have hcont : ContinuousOn reducedObjective (Set.Icc (1 / 4 : ℝ) 1) := by
    unfold reducedObjective
    have hd : ContinuousOn (fun u : ℝ => 16 / u) (Set.Icc (1 / 4 : ℝ) 1) :=
      continuousOn_const.div continuous_id.continuousOn (fun u hu => by
        have h := hu.1
        linarith)
    exact (((continuous_const.mul (continuous_id.pow 2)).add
      (continuous_const.mul continuous_id)).sub continuous_const).continuousOn.add hd
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨17 / 20, by constructor <;> norm_num⟩ : (Set.Icc (1 / 4 : ℝ) 1).Nonempty) hcont
  have hu' : u ∈ unitWeights := ⟨lt_of_lt_of_le (by norm_num) hu.1, hu.2⟩
  obtain ⟨c, d, t, hfeas, _, heq⟩ := feasible_of_unitWeight hu'
  refine ⟨c, d, t, hfeas, ?_⟩
  intro c' d' t' h'
  obtain ⟨hv, hle⟩ := reducedObjective_le_of_feasible h'
  let v := c' / (c' + d')
  change v ∈ unitWeights at hv
  change reducedObjective v ≤ _ at hle
  rw [heq]
  apply le_trans _ hle
  by_cases hbound : 1 / 4 ≤ v
  · exact hmin ⟨hbound, hv.2⟩
  · have hv₀ : 0 < v := hv.1
    have hb : 64 < 16 / v := (lt_div_iff₀ hv₀).mpr (by linarith)
    have hvhigh : 57 < reducedObjective v := by
      unfold reducedObjective
      nlinarith [sq_nonneg v]
    have hsmall : reducedObjective (17 / 20) < 57 := by norm_num [reducedObjective]
    exact (hmin (show (17 / 20 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) 1 by
      constructor <;> norm_num)).trans (hsmall.le.trans hvhigh.le)

/-- Every optimizer of the original SDP has normalized first weight strictly above 5/6. -/
theorem normalized_weight_of_minimizer {c d t : ℝ} (h : IsSDPMinimizer c d t) :
    5 / 6 < c / (c + d) := by
  let u := c / (c + d)
  obtain ⟨hu, hbound⟩ := reducedObjective_le_of_feasible h.1
  change u ∈ unitWeights at hu
  change reducedObjective u ≤ _ at hbound
  have hu₀ : 0 < u := hu.1
  let v : ℝ := 17 / 20
  have hv₀ : 0 < v := by norm_num [v]
  have hv : v ∈ unitWeights := by
    change 0 < v ∧ v ≤ 1
    norm_num [v]
  obtain ⟨c', d', t', hfeas, _, heq⟩ := feasible_of_unitWeight hv
  have hmin : reducedObjective u ≤ reducedObjective v :=
    hbound.trans ((h.2 c' d' t' hfeas).trans_eq heq)
  by_contra! hu₁
  change u ≤ 5 / 6 at hu₁
  have huv : 0 < u * v := mul_pos hu₀ hv₀
  have hrecip : (384 / 17 : ℝ) ≤ 16 / (u * v) := by
    apply (le_div_iff₀ huv).mpr
    dsimp [v]
    nlinarith
  have hbracket : 9 * (u + v) + 7 - 16 / (u * v) < 0 := by
    dsimp [v] at hrecip ⊢
    linarith
  have hf : reducedObjective u - reducedObjective v =
      (u - v) * (9 * (u + v) + 7 - 16 / (u * v)) := by
    unfold reducedObjective
    field_simp
    ring
  have hdiff : u - v < 0 := by dsimp [v]; linarith
  linarith [mul_pos_of_neg_of_neg hdiff hbracket]

/-- The quadratic regularization objective in the actual Euclidean norms. -/
noncomputable def regularizationLoss (c d : ℝ) (p : Plane) : ℝ :=
  c * ‖p‖ ^ 2 + d * |observation p - 1| ^ 2

/-- The unique regularizer has first coordinate d/(c+d) and second coordinate zero. -/
theorem regularizer_iff {c d : ℝ} (hc : 0 < c) (hs : 0 < c + d) (p : Plane) :
    (∀ q : Plane, regularizationLoss c d p ≤ regularizationLoss c d q) ↔
      p 0 = d / (c + d) ∧ p 1 = 0 := by
  let s := c + d
  change 0 < s at hs
  have expand (q : Plane) : regularizationLoss c d q =
      s * (q 0 - d / s) ^ 2 + c * (q 1) ^ 2 + (d - d ^ 2 / s) := by
    unfold regularizationLoss observation
    rw [norm_sq, sq_abs]
    dsimp [s]
    change c + d > 0 at hs
    field_simp
    ring
  constructor
  · intro h
    have htest := h (point (d / s) 0)
    rw [expand, expand] at htest
    simp only [point_zero, point_one, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, add_zero, zero_add] at htest
    have ha : 0 ≤ s * (p 0 - d / s) ^ 2 := by positivity
    have hb : 0 ≤ c * (p 1) ^ 2 := by positivity
    have haz : s * (p 0 - d / s) ^ 2 = 0 := by linarith
    have hbz : c * (p 1) ^ 2 = 0 := by linarith
    have ha' := (mul_eq_zero.mp haz).resolve_left hs.ne'
    have hb' := (mul_eq_zero.mp hbz).resolve_left hc.ne'
    exact ⟨by nlinarith [sq_nonneg (p 0 - d / s)], by nlinarith [sq_nonneg (p 1)]⟩
  · rintro ⟨h₀, h₁⟩ q
    rw [expand, expand, h₀, h₁]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    have ha : 0 ≤ s * (q 0 - d / s) ^ 2 := by positivity
    have hb : 0 ≤ c * (q 1) ^ 2 := by positivity
    linarith

/-- Every SDP optimizer produces a scalar estimate strictly below the true center. -/
theorem sdp_regularizer_below_center {c d t : ℝ} (h : IsSDPMinimizer c d t) (p : Plane)
    (hp : ∀ q : Plane, regularizationLoss c d p ≤ regularizationLoss c d q) :
    target p < 1 / 2 := by
  obtain ⟨hc, hd, _, _⟩ := (feasible_iff c d t).mp h.1
  have hs : 0 < c + d := by linarith
  obtain ⟨h₀, h₁⟩ := (regularizer_iff hc hs p).mp hp
  have heq : c / (c + d) + d / (c + d) = 1 := by
    rw [← add_div]
    exact div_self hs.ne'
  unfold target
  rw [h₀, h₁]
  linarith [normalized_weight_of_minimizer h]


/-- At an SDP optimizer the normalization attains the scalar minimum, and the
second regularization weight is positive. -/
theorem minimizer_objective {c d t : ℝ} (h : IsSDPMinimizer c d t) :
    objective c t = reducedObjective (c / (c + d)) ∧ c / (c + d) < 1 := by
  obtain ⟨hu, hle⟩ := reducedObjective_le_of_feasible h.1
  obtain ⟨a, b, r, hfeas, _, heq⟩ := feasible_of_unitWeight hu
  have hobj := le_antisymm ((h.2 a b r hfeas).trans_eq heq) hle
  refine ⟨hobj, ?_⟩
  by_contra! hbound
  have hunit : c / (c + d) = 1 := le_antisymm hu.2 hbound
  obtain ⟨x, y, z, hxyz, _, hz⟩ := feasible_of_unitWeight
    (show (17 / 20 : ℝ) ∈ unitWeights by norm_num [unitWeights])
  have hval := h.2 x y z hxyz
  rw [hobj, hunit, hz] at hval
  norm_num [reducedObjective] at hval

/-- For a scalar estimate at or below the center, the upper endpoint attains
the exact worst-case absolute error. -/
theorem worst_error_of_below_center (a : ℝ) (ha : a ≤ 1 / 2) :
    IsGreatest ((fun p => |target p - a|) '' fiber) (5 - a) := by
  have endpoint : (5 : ℝ) ∈ target '' fiber := by rw [target_image]; norm_num
  obtain ⟨q, hq, hqt⟩ := endpoint
  refine ⟨⟨q, hq, ?_⟩, ?_⟩
  · change |target q - a| = 5 - a
    rw [hqt, abs_of_nonneg (by linarith)]
  · rintro _ ⟨p, hp, rfl⟩
    have hmem : target p ∈ target '' fiber := ⟨p, hp, rfl⟩
    rw [target_image] at hmem
    exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- The exact SDP objective exceeds the squared error of its own selected
regularizer by a positive, explicit quantity. -/
theorem strict_sdp_error_gap {c d t : ℝ} (h : IsSDPMinimizer c d t) (p : Plane)
    (hp : ∀ q : Plane, regularizationLoss c d p ≤ regularizationLoss c d q) :
    let u := c / (c + d)
    IsGreatest ((fun q => |target q - target p|) '' fiber) (5 - target p) ∧
      objective c t - (5 - target p) ^ 2 = (1 - u) * (5 * u + 16) / u ∧
      0 < (1 - u) * (5 * u + 16) / u := by
  dsimp only
  let u := c / (c + d)
  change IsGreatest ((fun q => |target q - target p|) '' fiber) (5 - target p) ∧
    objective c t - (5 - target p) ^ 2 = (1 - u) * (5 * u + 16) / u ∧
    0 < (1 - u) * (5 * u + 16) / u
  obtain ⟨hc, hd, _, _⟩ := (feasible_iff c d t).mp h.1
  have hs : 0 < c + d := by linarith
  obtain ⟨h₀, h₁⟩ := (regularizer_iff hc hs p).mp hp
  obtain ⟨hobj, hu₁⟩ := minimizer_objective h
  have hu₀ : 0 < u := div_pos hc hs
  have hu : u + d / (c + d) = 1 := by
    dsimp [u]
    rw [← add_div]
    exact div_self hs.ne'
  have htarget : target p = 3 * (1 - u) := by unfold target; rw [h₀, h₁]; linarith
  refine ⟨worst_error_of_below_center _ (sdp_regularizer_below_center h p hp).le, ?_, ?_⟩
  · rw [hobj, htarget]
    change reducedObjective u - (5 - 3 * (1 - u)) ^ 2 = (1 - u) * (5 * u + 16) / u
    unfold reducedObjective
    field_simp
    ring
  · have hu' : 0 < 1 - u := sub_pos.mpr hu₁
    positivity

/-- The regularizer at (5,1) hits the center. Scaling the weights preserves the
regularizer and gives the SDP-feasible triple (25,5,5/6). -/
theorem other_weights_attain_center :
    (∀ q : Plane, regularizationLoss 5 1 (point (1 / 6) 0) ≤ regularizationLoss 5 1 q) ∧
    Feasible 25 5 (5 / 6) ∧
    (∀ q : Plane, regularizationLoss 25 5 (point (1 / 6) 0) ≤ regularizationLoss 25 5 q) ∧
    target (point (1 / 6) 0) = 1 / 2 := by
  refine ⟨(regularizer_iff (by norm_num) (by norm_num) _).mpr ?_,
    (feasible_iff _ _ _).mpr ?_, (regularizer_iff (by norm_num) (by norm_num) _).mpr ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num [target]

end SDPCenter

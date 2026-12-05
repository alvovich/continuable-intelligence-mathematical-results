import EquiangularSeventh.LinesToGraph

/-!
# Balla's projection inequality and Perron switchings

For a `{±1/7}`-code `v`:
* Balla's projection inequality (arXiv:2110.15842, Theorem 2.1) at `α = 1/7`, proved as
  `‖X - ∑ c_v v_v ⊗ v_v‖² ≥ 0` in `E ⊗ E` with `X = w ⊗ u + u ⊗ w`;
* a maximiser of the Gram form on the unit sphere is an eigenvector, with eigenvalue
  `≥ (n + 48)/49`;
* every code has a switching (signs) whose Gram form has a nonnegative maximiser (`PerronCode`).
-/

namespace EquiangularSeventh.GramBridge

open Matrix Module Finset
open scoped InnerProductSpace TensorProduct

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `W z = ∑ z_i v_i`. -/
def W (v : V → E) (z : V → ℝ) : E := ∑ i, z i • v i

omit [DecidableEq V] [FiniteDimensional ℝ E] in
theorem inner_W_left (v : V → E) (z : V → ℝ) (y : E) :
    ⟪W v z, y⟫_ℝ = ∑ i, z i * ⟪v i, y⟫_ℝ := by
  classical
  simp [W, sum_inner, real_inner_smul_left]

omit [DecidableEq V] [FiniteDimensional ℝ E] in
theorem inner_W_right (v : V → E) (z : V → ℝ) (y : E) :
    ⟪y, W v z⟫_ℝ = ∑ i, z i * ⟪y, v i⟫_ℝ := by
  classical
  simp [W, inner_sum, real_inner_smul_right]

/-- The Gram form of `v` has a nonnegative maximiser on the unit sphere (a nonnegative top
eigenvector of the Gram matrix). -/
def PerronCode (v : V → E) : Prop :=
  ∃ x : V → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i ^ 2 = 1 ∧
    ∀ z : V → ℝ, ⟪W v z, W v z⟫_ℝ ≤ ⟪W v x, W v x⟫_ℝ * ∑ i, z i ^ 2

omit [Fintype V] [FiniteDimensional ℝ E] in
theorem sq_gram {v : V → E} (hv : IsCode v) (i j : V) :
    ⟪v i, v j⟫_ℝ ^ 2 = 1 / 49 + (if i = j then 48 / 49 else 0) := by
  classical
  by_cases h : i = j
  · subst h
    rw [hv.unit, if_pos rfl]
    norm_num
  · rw [if_neg h]
    rcases hv.ang i j h with h1 | h1 <;> rw [h1] <;> norm_num

omit [Fintype V] [DecidableEq V] [FiniteDimensional ℝ E] in
theorem IsCode.switch {v : V → E} (hv : IsCode v) (σ : V → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    IsCode (fun i => σ i • v i) := by
  classical
  have hsq : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with h | h <;> rw [h] <;> norm_num
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · simp only [real_inner_smul_left, real_inner_smul_right, hv.unit]
    rw [← mul_assoc, hsq, one_mul]
  · simp only [real_inner_smul_left, real_inner_smul_right]
    rcases hv.ang i j hij with h | h <;> rw [h] <;>
      rcases hσ i with hi | hi <;> rcases hσ j with hj | hj <;> rw [hi, hj] <;> norm_num

omit [DecidableEq V] [FiniteDimensional ℝ E] in
/-- `‖X - Y‖² ≥ 0` in `E ⊗ E`, `X = w ⊗ u + u ⊗ w`, `Y = ∑ c_i p_i ⊗ p_i`. -/
theorem balla_raw (u w : E) (p : V → E) (c : V → ℝ) :
    0 ≤ 2 * (⟪w, w⟫_ℝ * ⟪u, u⟫_ℝ + ⟪w, u⟫_ℝ ^ 2) -
      2 * ∑ i, c i * (2 * (⟪w, p i⟫_ℝ * ⟪u, p i⟫_ℝ)) +
      ∑ i, ∑ j, c i * c j * ⟪p i, p j⟫_ℝ ^ 2 := by
  classical
  have hXX : ⟪w ⊗ₜ[ℝ] u + u ⊗ₜ[ℝ] w, w ⊗ₜ[ℝ] u + u ⊗ₜ[ℝ] w⟫_ℝ =
      2 * (⟪w, w⟫_ℝ * ⟪u, u⟫_ℝ + ⟪w, u⟫_ℝ ^ 2) := by
    rw [real_inner_add_add_self]
    simp only [TensorProduct.inner_tmul]
    rw [real_inner_comm u w]
    ring
  have hXY : ⟪w ⊗ₜ[ℝ] u + u ⊗ₜ[ℝ] w, ∑ i, (c i • p i) ⊗ₜ[ℝ] p i⟫_ℝ =
      ∑ i, c i * (2 * (⟪w, p i⟫_ℝ * ⟪u, p i⟫_ℝ)) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_add_left]
    simp only [TensorProduct.inner_tmul, real_inner_smul_right]
    ring
  have hYY : ⟪∑ i, (c i • p i) ⊗ₜ[ℝ] p i, ∑ i, (c i • p i) ⊗ₜ[ℝ] p i⟫_ℝ =
      ∑ i, ∑ j, c i * c j * ⟪p i, p j⟫_ℝ ^ 2 := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [TensorProduct.inner_tmul, real_inner_smul_right, real_inner_smul_left]
    ring
  have h := real_inner_self_nonneg
    (x := (w ⊗ₜ[ℝ] u + u ⊗ₜ[ℝ] w) - ∑ i, (c i • p i) ⊗ₜ[ℝ] p i)
  rw [real_inner_sub_sub_self, hXX, hXY, hYY] at h
  linarith

omit [DecidableEq V] [FiniteDimensional ℝ E] in
/-- **Balla's projection inequality** at `α = 1/7`: for a unit eigenvector `x` of the Gram matrix
with
eigenvalue `λ > 0`, every coordinate satisfies `λ (λ² - 24 c₀) x_r² ≥ (λ - 24) c₀`,
`c₀ = (n + 48)/49`. -/
theorem balla {v : V → E} (hv : IsCode v) (x : V → ℝ) (lam : ℝ) (hx1 : ∑ i, x i ^ 2 = 1)
    (heig : ∀ i, ⟪v i, W v x⟫_ℝ = lam * x i) (hlam : 0 < lam) (r : V) :
    (lam - 24) * ((Fintype.card V + 48) / 49) ≤
      lam * (lam ^ 2 - 24 * ((Fintype.card V + 48) / 49)) * x r ^ 2 := by
  classical
  have hww : ⟪W v x, W v x⟫_ℝ = lam := by
    rw [inner_W_left]
    simp only [heig]
    rw [show ∑ i, x i * (lam * x i) = lam * ∑ i, x i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hx1, mul_one]
  have hwr : ⟪W v x, v r⟫_ℝ = lam * x r := by
    rw [real_inner_comm]
    exact heig r
  have hP1 : ∑ i, x i * ⟪v i, v r⟫_ℝ = lam * x r := by
    rw [← hwr, inner_W_left]
  have hP2 : ∑ i, (x i * ⟪v i, v r⟫_ℝ) ^ 2 = 1 / 49 + 48 / 49 * x r ^ 2 := by
    have : ∀ i, (x i * ⟪v i, v r⟫_ℝ) ^ 2 =
        x i ^ 2 / 49 + (if i = r then 48 / 49 * x r ^ 2 else 0) := by
      intro i
      rw [mul_pow, sq_gram hv]
      split_ifs with h
      · subst h
        ring
      · ring
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_div, hx1, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set c0 : ℝ := (n + 48) / 49 with hc0
  have hc0pos : 0 < c0 := by positivity
  set P1 : ℝ := ∑ i, x i * ⟪v i, v r⟫_ℝ with hP1def
  set P2 : ℝ := ∑ i, (x i * ⟪v i, v r⟫_ℝ) ^ 2 with hP2def
  set κ : ℝ := 49 * lam / 24 with hκ
  set μ : ℝ := -(lam ^ 2 * x r) / (24 * c0) with hμ
  set c : V → ℝ := fun i => κ * (x i * ⟪v i, v r⟫_ℝ) + μ with hc
  have h := balla_raw (v r) (W v x) v c
  have hcross : ∑ i, c i * (2 * (⟪W v x, v i⟫_ℝ * ⟪v r, v i⟫_ℝ)) =
      2 * lam * (κ * P2 + μ * P1) := by
    rw [hP1def, hP2def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (v i) (W v x), real_inner_comm (v i) (v r), heig i]
    simp only [hc]
    ring
  have hquad : ∑ i, ∑ j, c i * c j * ⟪v i, v j⟫_ℝ ^ 2 =
      (∑ i, c i) ^ 2 / 49 + 48 / 49 * ∑ i, c i ^ 2 := by
    have : ∀ i j, c i * c j * ⟪v i, v j⟫_ℝ ^ 2 =
        c i * c j / 49 + (if i = j then 48 / 49 * c i ^ 2 else 0) := by
      intro i j
      rw [sq_gram hv]
      split_ifs with h
      · subst h
        ring
      · ring
    have h1 : ∑ i, ∑ j, c i * c j / 49 = (∑ i, c i) ^ 2 / 49 := by
      rw [pow_two, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, h1,
      ← Finset.mul_sum]
  have hsc : ∑ i, c i = κ * P1 + n * μ := by
    simp only [hc, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hP1def]
    rw [← hn]
  have hsc2 : ∑ i, c i ^ 2 = κ ^ 2 * P2 + 2 * κ * μ * P1 + n * μ ^ 2 := by
    have : ∀ i, c i ^ 2 = κ ^ 2 * (x i * ⟪v i, v r⟫_ℝ) ^ 2 + 2 * κ * μ * (x i * ⟪v i, v r⟫_ℝ) +
        μ ^ 2 := by
      intro i
      simp only [hc]
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hP1def, hP2def]
    rw [← hn]
  rw [hcross, hquad, hsc, hsc2, hww, hv.unit, hwr] at h
  rw [hP1, hP2] at h
  have key : 12 * c0 * (2 * (lam * 1 + (lam * x r) ^ 2) -
      2 * (2 * lam * (κ * (1 / 49 + 48 / 49 * x r ^ 2) + μ * (lam * x r))) +
      ((κ * (lam * x r) + n * μ) ^ 2 / 49 +
        48 / 49 * (κ ^ 2 * (1 / 49 + 48 / 49 * x r ^ 2) + 2 * κ * μ * (lam * x r) + n * μ ^ 2))) =
      lam * (lam * (lam ^ 2 - 24 * c0) * x r ^ 2 - (lam - 24) * c0) := by
    have hn' : n = 49 * c0 - 48 := by rw [hc0]; ring
    have hc0ne : c0 ≠ 0 := hc0pos.ne'
    rw [hκ, hμ, hn']
    field_simp
    ring
  have h12 : 0 ≤ lam * (lam * (lam ^ 2 - 24 * c0) * x r ^ 2 - (lam - 24) * c0) := by
    rw [← key]
    positivity
  have h3 : 0 ≤ lam * (lam ^ 2 - 24 * c0) * x r ^ 2 - (lam - 24) * c0 := by
    by_contra hneg
    push Not at hneg
    nlinarith
  linarith

omit [DecidableEq V] [FiniteDimensional ℝ E] in
/-- A maximiser of the Gram form on the unit sphere is an eigenvector. -/
theorem eig_of_max {v : V → E} (hv : IsCode v) (x : V → ℝ) (hx1 : ∑ i, x i ^ 2 = 1)
    (hmax : ∀ z : V → ℝ, ⟪W v z, W v z⟫_ℝ ≤ ⟪W v x, W v x⟫_ℝ * ∑ i, z i ^ 2) (i : V) :
    ⟪v i, W v x⟫_ℝ = ⟪W v x, W v x⟫_ℝ * x i := by
  classical
  have key : ∀ t : ℝ, 2 * t * (⟪v i, W v x⟫_ℝ - ⟪W v x, W v x⟫_ℝ * x i) ≤
      t ^ 2 * (⟪W v x, W v x⟫_ℝ - 1) := by
    intro t
    have h := hmax (fun j => x j + if j = i then t else 0)
    have hW : W v (fun j => x j + if j = i then t else 0) = W v x + t • v i := by
      simp only [W, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    have hs : ∑ j, (x j + if j = i then t else 0) ^ 2 = 1 + 2 * t * x i + t ^ 2 := by
      have : ∀ j, (x j + if j = i then t else 0) ^ 2 =
          x j ^ 2 + (if j = i then 2 * t * x i + t ^ 2 else 0) := by
        intro j
        split_ifs with h
        · subst h
          ring
        · ring
      simp only [this, Finset.sum_add_distrib, hx1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    rw [hW, hs, real_inner_add_add_self, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, hv.unit, real_inner_comm (v i) (W v x)] at h
    nlinarith
  set r0 := ⟪v i, W v x⟫_ℝ - ⟪W v x, W v x⟫_ℝ * x i with hr0
  have hD : 0 < |⟪W v x, W v x⟫_ℝ - 1| + 1 := by positivity
  have ht : r0 / (|⟪W v x, W v x⟫_ℝ - 1| + 1) * (|⟪W v x, W v x⟫_ℝ - 1| + 1) = r0 :=
    div_mul_cancel₀ r0 hD.ne'
  have h1 := mul_le_mul_of_nonneg_right (key (r0 / (|⟪W v x, W v x⟫_ℝ - 1| + 1)))
    (sq_nonneg (|⟪W v x, W v x⟫_ℝ - 1| + 1))
  have e1 : 2 * (r0 / (|⟪W v x, W v x⟫_ℝ - 1| + 1)) * r0 * (|⟪W v x, W v x⟫_ℝ - 1| + 1) ^ 2 =
      2 * r0 ^ 2 * (|⟪W v x, W v x⟫_ℝ - 1| + 1) := by
    rw [show 2 * (r0 / (|⟪W v x, W v x⟫_ℝ - 1| + 1)) * r0 * (|⟪W v x, W v x⟫_ℝ - 1| + 1) ^ 2 =
      2 * r0 * (r0 / (|⟪W v x, W v x⟫_ℝ - 1| + 1) * (|⟪W v x, W v x⟫_ℝ - 1| + 1)) *
        (|⟪W v x, W v x⟫_ℝ - 1| + 1) by ring, ht]
    ring
  have e2 : (r0 / (|⟪W v x, W v x⟫_ℝ - 1| + 1)) ^ 2 * (⟪W v x, W v x⟫_ℝ - 1) *
      (|⟪W v x, W v x⟫_ℝ - 1| + 1) ^ 2 = r0 ^ 2 * (⟪W v x, W v x⟫_ℝ - 1) := by
    rw [show (r0 / (|⟪W v x, W v x⟫_ℝ - 1| + 1)) ^ 2 * (⟪W v x, W v x⟫_ℝ - 1) *
      (|⟪W v x, W v x⟫_ℝ - 1| + 1) ^ 2 =
      (r0 / (|⟪W v x, W v x⟫_ℝ - 1| + 1) * (|⟪W v x, W v x⟫_ℝ - 1| + 1)) ^ 2 *
        (⟪W v x, W v x⟫_ℝ - 1) by ring, ht]
  rw [e1, e2] at h1
  have h3 : r0 ^ 2 * (⟪W v x, W v x⟫_ℝ - 1) ≤ r0 ^ 2 * |⟪W v x, W v x⟫_ℝ - 1| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
  have h4 : r0 ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg (sq_nonneg r0) (abs_nonneg (⟪W v x, W v x⟫_ℝ - 1))]
  have h5 : r0 = 0 := by nlinarith [sq_nonneg r0]
  linarith

omit [DecidableEq V] [FiniteDimensional ℝ E] in
/-- The top eigenvalue is at least `tr M² / tr M = (n + 48)/49`. -/
theorem lam_ge {v : V → E} (hv : IsCode v) (x : V → ℝ)
    (hmax : ∀ z : V → ℝ, ⟪W v z, W v z⟫_ℝ ≤ ⟪W v x, W v x⟫_ℝ * ∑ i, z i ^ 2) (i0 : V) :
    ((Fintype.card V : ℝ) + 48) / 49 ≤ ⟪W v x, W v x⟫_ℝ := by
  classical
  have hzz : ∑ j, ⟪v i0, v j⟫_ℝ ^ 2 = ((Fintype.card V : ℝ) + 48) / 49 := by
    simp only [sq_gram hv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hin : ⟪v i0, W v (fun j => ⟪v i0, v j⟫_ℝ)⟫_ℝ = ((Fintype.card V : ℝ) + 48) / 49 := by
    rw [inner_W_right, ← hzz]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hcs := real_inner_mul_inner_self_le (v i0) (W v (fun j => ⟪v i0, v j⟫_ℝ))
  rw [hin, hv.unit, one_mul] at hcs
  have hm := hmax (fun j => ⟪v i0, v j⟫_ℝ)
  rw [hzz] at hm
  have hc0 : 0 < ((Fintype.card V : ℝ) + 48) / 49 := by positivity
  nlinarith

omit [DecidableEq V] [FiniteDimensional ℝ E] in
/-- The Gram form has a maximiser on the unit sphere. -/
theorem exists_max (v : V → E) (i0 : V) :
    ∃ y : V → ℝ, ∑ i, y i ^ 2 = 1 ∧
      ∀ z : V → ℝ, ⟪W v z, W v z⟫_ℝ ≤ ⟪W v y, W v y⟫_ℝ * ∑ i, z i ^ 2 := by
  classical
  set S : Set (V → ℝ) := {z | ∑ i, z i ^ 2 = 1} with hS
  have hcl : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have hbd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : z i ^ 2 ≤ 1 := by
      rw [← (show ∑ i, z i ^ 2 = 1 from hz)]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (z i), sq_abs (z i)]
  have hcpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hne : S.Nonempty := ⟨Pi.single i0 1, by simp [hS, Pi.single_apply]⟩
  have hcont : Continuous fun z : V → ℝ => ⟪W v z, W v z⟫_ℝ := by
    unfold W
    fun_prop
  obtain ⟨y, hyS, hy⟩ := hcpt.exists_isMaxOn hne hcont.continuousOn
  refine ⟨y, hyS, fun z => ?_⟩
  by_cases hz : ∑ i, z i ^ 2 = 0
  · have hz0 : z = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (z j))).mp hz i
        (Finset.mem_univ i)
      simpa using this
    subst hz0
    simp [W]
  · have hpos : 0 < ∑ i, z i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hz)
    set sq := Real.sqrt (∑ i, z i ^ 2) with hsq
    have hs0 : 0 < sq := Real.sqrt_pos.mpr hpos
    have hss : sq ^ 2 = ∑ i, z i ^ 2 := Real.sq_sqrt hpos.le
    have hmem : sq⁻¹ • z ∈ S := by
      change ∑ i, (sq⁻¹ • z) i ^ 2 = 1
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [inv_pow, hss]
      exact inv_mul_cancel₀ hpos.ne'
    have h := isMaxOn_iff.mp hy _ hmem
    have hW : W v (sq⁻¹ • z) = sq⁻¹ • W v z := by
      simp [W, Finset.smul_sum, smul_smul]
    simp only [hW, real_inner_smul_left, real_inner_smul_right] at h
    have e : ⟪W v z, W v z⟫_ℝ = sq ^ 2 * (sq⁻¹ * (sq⁻¹ * ⟪W v z, W v z⟫_ℝ)) := by
      field_simp
    calc ⟪W v z, W v z⟫_ℝ = sq ^ 2 * (sq⁻¹ * (sq⁻¹ * ⟪W v z, W v z⟫_ℝ)) := e
      _ ≤ sq ^ 2 * ⟪W v y, W v y⟫_ℝ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = ⟪W v y, W v y⟫_ℝ * ∑ i, z i ^ 2 := by rw [hss, mul_comm]

omit [DecidableEq V] [FiniteDimensional ℝ E] in
/-- **Perron switching.** Every code has signs `σ` such that the switched code is `PerronCode`. -/
theorem perron_switch (v : V → E) (i0 : V) :
    ∃ σ : V → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ PerronCode (fun i => σ i • v i) := by
  classical
  obtain ⟨y, hy1, hymax⟩ := exists_max v i0
  refine ⟨fun i => if 0 ≤ y i then 1 else -1, fun i => by dsimp only; split_ifs <;> simp, ?_⟩
  refine ⟨fun i => |y i|, fun i => abs_nonneg _, by simp only [sq_abs]; exact hy1, ?_⟩
  have hWs : ∀ z : V → ℝ, W (fun i => (if 0 ≤ y i then (1 : ℝ) else -1) • v i) z =
      W v (fun i => (if 0 ≤ y i then (1 : ℝ) else -1) * z i) := by
    intro z
    simp only [W, smul_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  have hσx : (fun i => (if 0 ≤ y i then (1 : ℝ) else -1) * |y i|) = y := by
    funext i
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]
      ring
  intro z
  rw [hWs, hWs, hσx]
  have hσz : ∑ i, ((if 0 ≤ y i then (1 : ℝ) else -1) * z i) ^ 2 = ∑ i, z i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [← hσz]
  exact hymax _

omit [DecidableEq V] [FiniteDimensional ℝ E] in
/-- The eigenvalue equation in graph form: `(A x)_i = 3 x_i + (∑ x)/2 - (7/2) λ x_i`. -/
theorem adj_eig {v : V → E} (hv : IsCode v) (x : V → ℝ) (lam : ℝ)
    (heig : ∀ i, ⟪v i, W v x⟫_ℝ = lam * x i) (i : V) :
    ((negGraph v).adjMatrix ℝ *ᵥ x) i = 3 * x i + (∑ j, x j) / 2 - 7 / 2 * lam * x i := by
  classical
  have h1 : ⟪v i, W v x⟫_ℝ = 2 / 7 * (Qm ((negGraph v).adjMatrix ℝ) *ᵥ x) i := by
    rw [inner_W_right]
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gram_eq hv]
    ring
  have h2 := congrFun (Qm_mulVec ((negGraph v).adjMatrix ℝ) x) i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
  rw [heig i, h2] at h1
  linarith

end EquiangularSeventh.GramBridge

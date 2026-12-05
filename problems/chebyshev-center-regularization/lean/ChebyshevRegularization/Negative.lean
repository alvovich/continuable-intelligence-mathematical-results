import ChebyshevRegularization.Center

set_option autoImplicit false

/-!
# A map that is not a scaled projection

If `T* T` has two distinct positive eigenvalues, a slab in the plane of the two eigenvectors cuts
the ellipsoid `‖T f‖ ≤ R` in a set whose Chebyshev center is the midpoint of two opposite corners,
and this midpoint is not a limit of regularizers.
-/

namespace ChebyshevRegularization

open Metric Module RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map that is not a scaled projection has two orthonormal eigenvectors of `T* T` with distinct
positive eigenvalues. -/
theorem exists_eigenpair {T : H →ₗ[ℝ] E} (hT : ¬ IsScaledProjection T) :
    ∃ (e g : H) (lam mu : ℝ), ‖e‖ = 1 ∧ ‖g‖ = 1 ∧ ⟪e, g⟫ = 0 ∧ 0 < lam ∧ lam < mu ∧
      LinearMap.adjoint T (T e) = lam • e ∧ LinearMap.adjoint T (T g) = mu • g := by
  set A : H →ₗ[ℝ] H := LinearMap.adjoint T ∘ₗ T with hA
  have hAs : A.IsSymmetric := fun x y => by
    change ⟪LinearMap.adjoint T (T x), y⟫ = ⟪x, LinearMap.adjoint T (T y)⟫
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ H = n := ⟨_, rfl⟩
  set b := hAs.eigenvectorBasis hn with hb
  set ev := hAs.eigenvalues hn with hev
  have hAb : ∀ i, A (b i) = ev i • b i := fun i => hAs.apply_eigenvectorBasis hn i
  have hpos : ∀ i, 0 ≤ ev i := by
    intro i
    have h1 : ⟪A (b i), b i⟫ = ev i := by
      rw [hAb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one i]; norm_num
    have h2 : ⟪A (b i), b i⟫ = ‖T (b i)‖ ^ 2 := by
      rw [hA, LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [← h1, h2]; positivity
  have main : ∃ i j, 0 < ev i ∧ ev i < ev j := by
    by_contra hcon
    push Not at hcon
    apply hT
    have heq : ∀ i j, 0 < ev i → 0 < ev j → ev i = ev j := fun i j hi hj =>
      le_antisymm (hcon j i hj) (hcon i j hi)
    obtain ⟨α, hα⟩ : ∃ α : ℝ, ∀ i, ev i ≠ 0 → ev i = α := by
      by_cases hex : ∃ i, ev i ≠ 0
      · obtain ⟨i, hi⟩ := hex
        exact ⟨ev i, fun j hj => heq j i (lt_of_le_of_ne (hpos j) hj.symm)
          (lt_of_le_of_ne (hpos i) hi.symm)⟩
      · push Not at hex
        exact ⟨0, fun i hi => absurd (hex i) hi⟩
    refine ⟨α, (LinearMap.ker A)ᗮ, ?_⟩
    refine b.toBasis.ext fun i => ?_
    rw [OrthonormalBasis.coe_toBasis]
    change A (b i) = α • (LinearMap.ker A)ᗮ.starProjection (b i)
    by_cases h0 : ev i = 0
    · have hker : b i ∈ LinearMap.ker A := by
        rw [LinearMap.mem_ker, hAb i, h0, zero_smul]
      have : (LinearMap.ker A)ᗮ.starProjection (b i) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff _).2
          (Submodule.le_orthogonal_orthogonal _ hker)
      rw [this, hAb i, h0, zero_smul, smul_zero]
    · have hmem : b i ∈ (LinearMap.ker A)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro x hx
        have h1 : ⟪x, A (b i)⟫ = 0 := by
          rw [← hAs x (b i), LinearMap.mem_ker.1 hx, inner_zero_left]
        rw [hAb i, real_inner_smul_right] at h1
        exact (mul_eq_zero.1 h1).resolve_left h0
      rw [Submodule.starProjection_eq_self_iff.2 hmem, hAb i, hα i h0]
  obtain ⟨i, j, hi, hij⟩ := main
  have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
  refine ⟨b i, b j, ev i, ev j, b.norm_eq_one i, b.norm_eq_one j, ?_, hi, hij, hAb i, hAb j⟩
  exact b.orthonormal.2 hne

/-- The range of the coordinate along `v` in the slab. -/
private theorem slab_bounds {α γ b T₀ ρ ℓ s t : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hb : 0 < b)
    (hD : 0 < α * γ - b ^ 2) (hbT : b * T₀ = 2 * α) (hρ : ρ = 4 * α - 4 * b * T₀ + γ * T₀ ^ 2)
    (hℓ : 0 < ℓ) (hℓ2 : γ * ℓ ^ 2 = ρ) (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hq : α * s ^ 2 - 2 * b * s * t + γ * t ^ 2 ≤ ρ) : -ℓ ≤ t ∧ t ≤ T₀ := by
  constructor
  · by_contra hcon
    push Not at hcon
    have h2 : 0 < t ^ 2 - ℓ ^ 2 := by nlinarith
    have h3 : 0 ≤ s * (-t) := mul_nonneg hs0 (by linarith)
    have h4 := mul_pos hγ h2
    have h5 := mul_nonneg hb.le h3
    have h6 := mul_nonneg hα.le (sq_nonneg s)
    have e : b * (s * -t) = -(b * s * t) := by ring
    linarith
  · by_contra hcon
    push Not at hcon
    have hx : 0 < t - T₀ := by linarith
    have hγT : 2 * b < γ * T₀ := by
      refine lt_of_mul_lt_mul_left (a := b) ?_ hb.le
      have : b * (γ * T₀) = γ * (2 * α) := by rw [← hbT]; ring
      rw [this]; linarith
    have hid : α * s ^ 2 - 2 * b * s * t + γ * t ^ 2 - ρ =
        α * (2 - s) ^ 2 + (t - T₀) * (2 * (γ * T₀) - 2 * b * s) + γ * (t - T₀) ^ 2 := by
      rw [hρ]; linear_combination (4 - 2 * s) * hbT
    have hbs : b * s ≤ b * 2 := mul_le_mul_of_nonneg_left hs2 hb.le
    have h2 : 0 < 2 * (γ * T₀) - 2 * b * s := by linarith
    have h3 := mul_pos hx h2
    have h4 := mul_nonneg hα.le (sq_nonneg (2 - s))
    have h5 := mul_nonneg hγ.le (sq_nonneg (t - T₀))
    linarith

/-- A plane on which the form `‖T f‖²` has a negative mixed term. -/
private theorem exists_frame {T : H →ₗ[ℝ] E} (hT : ¬ IsScaledProjection T) :
    ∃ (u v : H) (α γ b : ℝ), 0 < α ∧ 0 < γ ∧ 0 < b ∧ 0 < α * γ - b ^ 2 ∧
      ⟪u, u⟫ = 1 ∧ ⟪v, v⟫ = 1 ∧ ⟪u, v⟫ = 0 ∧ ⟪T u, T v⟫ = -b ∧ ⟪T v, T v⟫ = γ ∧
      (∀ f : H, α * ⟪u, f⟫ ^ 2 - 2 * b * ⟪u, f⟫ * ⟪v, f⟫ + γ * ⟪v, f⟫ ^ 2 ≤ ‖T f‖ ^ 2) ∧
      ∀ s t : ℝ, ‖T (s • u + t • v)‖ ^ 2 = α * s ^ 2 - 2 * b * s * t + γ * t ^ 2 := by
  obtain ⟨e, g, lam, mu, he, hg, heg, hlam, hmu, hAe, hAg⟩ := exists_eigenpair hT
  have hge : ⟪g, e⟫ = 0 := by rw [real_inner_comm]; exact heg
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hgg : ⟪g, g⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hg]; norm_num
  set u : H := (3 / 5 : ℝ) • e + (4 / 5 : ℝ) • g with hu
  set v : H := (4 / 5 : ℝ) • e - (3 / 5 : ℝ) • g with hv
  set α : ℝ := (9 * lam + 16 * mu) / 25 with hα
  set γ : ℝ := (16 * lam + 9 * mu) / 25 with hγ
  set b : ℝ := 12 * (mu - lam) / 25 with hb
  have hαp : 0 < α := by rw [hα]; linarith
  have hγp : 0 < γ := by rw [hγ]; linarith
  have hbp : 0 < b := by rw [hb]; linarith
  have hD : α * γ - b ^ 2 = lam * mu := by rw [hα, hγ, hb]; ring
  have hDp : 0 < α * γ - b ^ 2 := by rw [hD]; exact mul_pos hlam (hlam.trans hmu)
  have huu : ⟪u, u⟫ = 1 := by
    simp only [hu, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hee, hgg, heg, hge]; norm_num
  have hvv : ⟪v, v⟫ = 1 := by
    simp only [hv, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hee, hgg, heg, hge]; norm_num
  have huv : ⟪u, v⟫ = 0 := by
    simp only [hu, hv, inner_add_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hee, hgg, heg, hge]; norm_num
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  -- the form of `T* T`
  have hTe : ∀ x, ⟪T e, T x⟫ = lam * ⟪e, x⟫ := fun x => by
    rw [← LinearMap.adjoint_inner_left, hAe, real_inner_smul_left]
  have hTg : ∀ x, ⟪T g, T x⟫ = mu * ⟪g, x⟫ := fun x => by
    rw [← LinearMap.adjoint_inner_left, hAg, real_inner_smul_left]
  have hTu : ∀ x, ⟪T u, T x⟫ = 3 / 5 * lam * ⟪e, x⟫ + 4 / 5 * mu * ⟪g, x⟫ := fun x => by
    rw [hu, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hTe, hTg]; ring
  have hTv : ∀ x, ⟪T v, T x⟫ = 4 / 5 * lam * ⟪e, x⟫ - 3 / 5 * mu * ⟪g, x⟫ := fun x => by
    rw [hv, map_sub, map_smul, map_smul, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, hTe, hTg]; ring
  have heu : ⟪e, u⟫ = 3 / 5 := by
    simp only [hu, inner_add_right, real_inner_smul_right, hee, heg]; norm_num
  have hgu : ⟪g, u⟫ = 4 / 5 := by
    simp only [hu, inner_add_right, real_inner_smul_right, hgg, hge]; norm_num
  have hev : ⟪e, v⟫ = 4 / 5 := by
    simp only [hv, inner_sub_right, real_inner_smul_right, hee, heg]; norm_num
  have hgv : ⟪g, v⟫ = -(3 / 5) := by
    simp only [hv, inner_sub_right, real_inner_smul_right, hgg, hge]; norm_num
  have hTuu : ⟪T u, T u⟫ = α := by rw [hTu, heu, hgu, hα]; ring
  have hTvv : ⟪T v, T v⟫ = γ := by rw [hTv, hev, hgv, hγ]; ring
  have hTuv : ⟪T u, T v⟫ = -b := by rw [hTu, hev, hgv, hb]; ring
  have hTvu : ⟪T v, T u⟫ = -b := by rw [real_inner_comm]; exact hTuv
  -- lower bound of the form by its restriction to the plane
  have hq : ∀ f : H, α * ⟪u, f⟫ ^ 2 - 2 * b * ⟪u, f⟫ * ⟪v, f⟫ + γ * ⟪v, f⟫ ^ 2 ≤ ‖T f‖ ^ 2 := by
    intro f
    set s := ⟪u, f⟫ with hs
    set t := ⟪v, f⟫ with ht
    have hef : ⟪e, f⟫ = 3 / 5 * s + 4 / 5 * t := by
      simp only [hs, ht, hu, hv, inner_add_left, inner_sub_left, real_inner_smul_left]; ring
    have hgf : ⟪g, f⟫ = 4 / 5 * s - 3 / 5 * t := by
      simp only [hs, ht, hu, hv, inner_add_left, inner_sub_left, real_inner_smul_left]; ring
    have hTuf : ⟪T u, T f⟫ = α * s - b * t := by rw [hTu, hef, hgf, hα, hb]; ring
    have hTvf : ⟪T v, T f⟫ = -b * s + γ * t := by rw [hTv, hef, hgf, hγ, hb]; ring
    have h0 : 0 ≤ ‖T f - (s • T u + t • T v)‖ ^ 2 := by positivity
    rw [← real_inner_self_eq_norm_sq] at h0
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hTuu, hTvv, hTuv, hTvu, hTuf, hTvf] at h0
    rw [real_inner_comm (T u) (T f), real_inner_comm (T v) (T f), hTuf, hTvf,
      real_inner_self_eq_norm_sq] at h0
    nlinarith
  have hqe : ∀ s t : ℝ, ‖T (s • u + t • v)‖ ^ 2 = α * s ^ 2 - 2 * b * s * t + γ * t ^ 2 := by
    intro s t
    rw [← real_inner_self_eq_norm_sq, map_add, map_smul, map_smul]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hTuu,
      hTvv, hTuv, hTvu]
    ring
  exact ⟨u, v, α, γ, b, hαp, hγp, hbp, hDp, huu, hvv, huv, hTuv, hTvv, hq, hqe⟩

set_option maxHeartbeats 800000 in
-- one long elementary computation in the plane
/-- The slab construction. For a map `T` that is not a scaled projection there are a unit vector
`v`, a vector `w`, a radius `R` and a point `m`, such that `m` is a Chebyshev center of the set of
all `f` with `‖T f‖ ≤ R` and `‖(w - f) - ⟪v, w - f⟫ v‖ ≤ 1`, while `T m` is not orthogonal to
`T v`. -/
theorem exists_slab {T : H →ₗ[ℝ] E} (hT : ¬ IsScaledProjection T) :
    ∃ (v w m : H) (R : ℝ), ‖v‖ = 1 ∧ T v ≠ 0 ∧ 0 < R ∧
      ({f : H | ‖T f‖ ≤ R ∧ ‖w - f‖ ^ 2 - ⟪v, w - f⟫ ^ 2 ≤ 1}).Nonempty ∧
      IsChebyshevCenter {f : H | ‖T f‖ ≤ R ∧ ‖w - f‖ ^ 2 - ⟪v, w - f⟫ ^ 2 ≤ 1} m ∧
      ⟪T m, T v⟫ ≠ 0 := by
  obtain ⟨u, v, α, γ, b, hαp, hγp, hbp, hDp, huu, hvv, huv, hTuv, hTvv, hq, hqe⟩ :=
    exists_frame hT
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  -- the parameters
  set T₀ : ℝ := 2 * α / b with hT₀
  have hbT : b * T₀ = 2 * α := by rw [hT₀]; field_simp
  have hT₀p : 0 < T₀ := by rw [hT₀]; positivity
  set ρ : ℝ := 4 * α - 4 * b * T₀ + γ * T₀ ^ 2 with hρ
  have hρb : b ^ 2 * ρ = 4 * α * (α * γ - b ^ 2) := by
    rw [hρ]
    linear_combination (γ * (b * T₀ + 2 * α) - 4 * b ^ 2) * hbT
  have hρp : 0 < ρ := by
    have : 0 < b ^ 2 * ρ := by rw [hρb]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  set ℓ : ℝ := √(ρ / γ) with hℓ
  have hℓp : 0 < ℓ := by rw [hℓ]; positivity
  have hℓ2 : γ * ℓ ^ 2 = ρ := by
    rw [hℓ, Real.sq_sqrt (by positivity)]; field_simp
  set κ : ℝ := (T₀ - ℓ) / 2 with hκ
  have hRsq : √ρ ^ 2 = ρ := Real.sq_sqrt hρp.le
  set K : Set H := {f : H | ‖T f‖ ≤ √ρ ∧ ‖u - f‖ ^ 2 - ⟪v, u - f⟫ ^ 2 ≤ 1} with hK
  -- plane coordinates
  have hplane : ∀ s t : ℝ, ‖u - (s • u + t • v)‖ ^ 2 - ⟪v, u - (s • u + t • v)⟫ ^ 2 =
      (1 - s) ^ 2 := by
    intro s t
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, huu, hvv, huv, hvu]
    ring
  have hmemK : ∀ s t : ℝ, α * s ^ 2 - 2 * b * s * t + γ * t ^ 2 ≤ ρ → (1 - s) ^ 2 ≤ 1 →
      s • u + t • v ∈ K := by
    intro s t h1 h2
    refine ⟨?_, ?_⟩
    · refine Real.le_sqrt_of_sq_le ?_
      rw [hqe]; exact h1
    · rw [hplane]; exact h2
  have hR : (2 : ℝ) • u + T₀ • v ∈ K := hmemK 2 T₀ (by rw [hρ]; linarith) (by norm_num)
  have hL : (0 : ℝ) • u + (-ℓ) • v ∈ K := hmemK 0 (-ℓ) (by rw [← hℓ2]; linarith) (by norm_num)
  have hTvne : T v ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hTvv
    exact hγp.ne hTvv
  have hsub : K ⊆ closedBall (u + κ • v) (√(1 + ((T₀ + ℓ) / 2) ^ 2)) := by
    intro f hf
    set s := ⟪u, f⟫ with hs
    set t := ⟪v, f⟫ with ht
    have hvuf : ⟪v, u - f⟫ = -t := by rw [inner_sub_right, hvu, ht]; ring
    have huuf : ⟪u, u - f⟫ = 1 - s := by rw [inner_sub_right, huu, hs]
    have h1 : ‖u - f‖ ^ 2 - t ^ 2 ≤ 1 := by
      have := hf.2
      rw [hvuf] at this
      linarith [neg_sq t]
    -- Bessel
    have hbes : (1 - s) ^ 2 + t ^ 2 ≤ ‖u - f‖ ^ 2 := by
      have h0 : 0 ≤ ‖(u - f) - ((1 - s) • u + (-t) • v)‖ ^ 2 := by positivity
      have huf' : ⟪u - f, u⟫ = 1 - s := by rw [real_inner_comm]; exact huuf
      have hvf' : ⟪u - f, v⟫ = -t := by rw [real_inner_comm]; exact hvuf
      have hp : ⟪u - f, (1 - s) • u + (-t) • v⟫ = (1 - s) ^ 2 + t ^ 2 := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, huf', hvf']; ring
      have hpp : ‖(1 - s) • u + (-t) • v‖ ^ 2 = (1 - s) ^ 2 + t ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          huu, hvv, huv, hvu]
        ring
      rw [norm_sub_sq_real, hp, hpp] at h0
      linarith
    have hs1 : (1 - s) ^ 2 ≤ 1 := by linarith
    have habs : -1 ≤ 1 - s ∧ 1 - s ≤ 1 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hs1)
    have hs0 : 0 ≤ s := by linarith [habs.2]
    have hs2 : s ≤ 2 := by linarith [habs.1]
    have hqf : α * s ^ 2 - 2 * b * s * t + γ * t ^ 2 ≤ ρ := by
      refine (hq f).trans ?_
      rw [← hRsq]
      exact pow_le_pow_left₀ (norm_nonneg _) hf.1 2
    obtain ⟨htℓ, htT⟩ := slab_bounds hαp hγp hbp hDp hbT hρ hℓp hℓ2 hs0 hs2 hqf
    rw [mem_closedBall, dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ?_
    have hexp : ‖f - (u + κ • v)‖ ^ 2 = ‖u - f‖ ^ 2 - 2 * κ * t + κ ^ 2 := by
      have : f - (u + κ • v) = -((u - f) + κ • v) := by abel
      rw [this, norm_neg, norm_add_sq_real, real_inner_smul_right, real_inner_comm, hvuf,
        norm_smul, mul_pow, ← real_inner_self_eq_norm_sq v, hvv, Real.norm_eq_abs, sq_abs]
      ring
    rw [hexp]
    have hk : (t - κ) ^ 2 ≤ ((T₀ + ℓ) / 2) ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;> rw [hκ] <;> linarith
    have e : (t - κ) ^ 2 = t ^ 2 - 2 * κ * t + κ ^ 2 := by ring
    linarith
  have hcenter : IsChebyshevCenter K (u + κ • v) := by
    refine isChebyshevCenter_of_diameter hR hL hsub ?_
    have : ‖((2 : ℝ) • u + T₀ • v) - ((0 : ℝ) • u + (-ℓ) • v)‖ ^ 2 =
        (2 * √(1 + ((T₀ + ℓ) / 2) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, huu, hvv, huv, hvu]
      ring
    exact le_of_eq ((sq_eq_sq₀ (by positivity) (norm_nonneg _)).1 this.symm)
  refine ⟨v, u, u + κ • v, √ρ, ?_, hTvne, Real.sqrt_pos.2 hρp, ⟨_, hR⟩, hcenter, ?_⟩
  · have : ‖v‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hvv]
    nlinarith [norm_nonneg v]
  · rw [map_add, map_smul, inner_add_left, real_inner_smul_left, hTuv, hTvv]
    intro h
    have h1 : b * γ * ℓ = 2 * (α * γ - b ^ 2) := by
      have : γ * (T₀ - ℓ) = 2 * b := by rw [hκ] at h; linarith
      linear_combination γ * hbT - b * this
    have h2 : b ^ 2 * γ * (γ * ℓ ^ 2) = 4 * (α * γ - b ^ 2) ^ 2 := by
      linear_combination (b * γ * ℓ + 2 * (α * γ - b ^ 2)) * h1
    rw [hℓ2] at h2
    have h3 : 4 * α * γ * (α * γ - b ^ 2) = 4 * (α * γ - b ^ 2) ^ 2 := by
      linear_combination h2 - γ * hρb
    have h4 : b ^ 2 * (α * γ - b ^ 2) = 0 := by linear_combination h3 / 4
    exact (mul_pos (pow_pos hbp 2) hDp).ne' h4

end ChebyshevRegularization

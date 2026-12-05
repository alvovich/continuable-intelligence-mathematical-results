import KuramotoFourCluster.Statement

set_option autoImplicit false

/-!
# Products of three linear forms on the unit sphere of a Euclidean three-space
-/

namespace KuramotoFourCluster

open Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Derivatives along great circles -/

theorem hasDerivAt_trigLin (a b t : ℝ) :
    HasDerivAt (fun t => Real.cos t * a + Real.sin t * b) (-Real.sin t * a + Real.cos t * b) t :=
  ((Real.hasDerivAt_cos t).mul_const a).add ((Real.hasDerivAt_sin t).mul_const b)

theorem hasDerivAt_trigLin' (a b t : ℝ) :
    HasDerivAt (fun t => -Real.sin t * a + Real.cos t * b)
      (-(Real.cos t * a + Real.sin t * b)) t := by
  have h := (((Real.hasDerivAt_sin t).neg).mul_const a).add ((Real.hasDerivAt_cos t).mul_const b)
  exact h.congr_deriv (by ring)

/-- The product of three trigonometric linear functions. -/
noncomputable def trigProd (a b : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (Real.cos t * a 0 + Real.sin t * b 0) * (Real.cos t * a 1 + Real.sin t * b 1) *
    (Real.cos t * a 2 + Real.sin t * b 2)

/-- The derivative of `trigProd`. -/
noncomputable def trigProd' (a b : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (-Real.sin t * a 0 + Real.cos t * b 0) * (Real.cos t * a 1 + Real.sin t * b 1) *
      (Real.cos t * a 2 + Real.sin t * b 2) +
    (Real.cos t * a 0 + Real.sin t * b 0) * (-Real.sin t * a 1 + Real.cos t * b 1) *
      (Real.cos t * a 2 + Real.sin t * b 2) +
    (Real.cos t * a 0 + Real.sin t * b 0) * (Real.cos t * a 1 + Real.sin t * b 1) *
      (-Real.sin t * a 2 + Real.cos t * b 2)

theorem hasDerivAt_trigProd (a b : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (trigProd a b) (trigProd' a b t) t := by
  have h := ((hasDerivAt_trigLin (a 0) (b 0) t).mul (hasDerivAt_trigLin (a 1) (b 1) t)).mul
    (hasDerivAt_trigLin (a 2) (b 2) t)
  exact h.congr_deriv (by simp only [trigProd', Pi.mul_apply]; ring)

theorem deriv_trigProd (a b : Fin 3 → ℝ) : deriv (trigProd a b) = trigProd' a b :=
  funext fun t => (hasDerivAt_trigProd a b t).deriv

theorem deriv_trigProd_zero (a b : Fin 3 → ℝ) :
    deriv (trigProd a b) 0 = b 0 * a 1 * a 2 + a 0 * b 1 * a 2 + a 0 * a 1 * b 2 := by
  rw [deriv_trigProd]
  simp only [trigProd', Real.sin_zero, Real.cos_zero]
  ring

theorem deriv_deriv_trigProd_zero (a b : Fin 3 → ℝ) :
    deriv (deriv (trigProd a b)) 0 =
      2 * (b 0 * b 1 * a 2 + b 0 * a 1 * b 2 + a 0 * b 1 * b 2) - 3 * (a 0 * a 1 * a 2) := by
  rw [deriv_trigProd]
  have h1 := hasDerivAt_trigLin (a 0) (b 0) 0
  have h2 := hasDerivAt_trigLin (a 1) (b 1) 0
  have h3 := hasDerivAt_trigLin (a 2) (b 2) 0
  have g1 := hasDerivAt_trigLin' (a 0) (b 0) 0
  have g2 := hasDerivAt_trigLin' (a 1) (b 1) 0
  have g3 := hasDerivAt_trigLin' (a 2) (b 2) 0
  have h := (((g1.mul h2).mul h3).add ((h1.mul g2).mul h3)).add ((h1.mul h2).mul g3)
  have h' : HasDerivAt (trigProd' a b)
      (2 * (b 0 * b 1 * a 2 + b 0 * a 1 * b 2 + a 0 * b 1 * b 2) - 3 * (a 0 * a 1 * a 2)) 0 :=
    h.congr_deriv (by simp only [Pi.mul_apply, Real.sin_zero, Real.cos_zero]; ring)
  exact h'.deriv

theorem alongCircle_eq (l : Fin 3 → E →ₗ[ℝ] ℝ) (u z : E) :
    alongCircle l u z = trigProd (fun i => l i u) (fun i => l i z) := by
  funext t
  simp [alongCircle, cubic, trigProd]

/-- The first variation of `P` at `u` in the direction `z`. -/
def dP (l : Fin 3 → E →ₗ[ℝ] ℝ) (u z : E) : ℝ :=
  l 0 z * l 1 u * l 2 u + l 0 u * l 1 z * l 2 u + l 0 u * l 1 u * l 2 z

/-- The second variation of `p` at `u` along the great circle with unit velocity `z`. -/
def hessP (l : Fin 3 → E →ₗ[ℝ] ℝ) (u z : E) : ℝ :=
  2 * (l 0 z * l 1 z * l 2 u + l 0 z * l 1 u * l 2 z + l 0 u * l 1 z * l 2 z) - 3 * cubic l u

theorem deriv_alongCircle_zero (l : Fin 3 → E →ₗ[ℝ] ℝ) (u z : E) :
    deriv (alongCircle l u z) 0 = dP l u z := by
  rw [alongCircle_eq, deriv_trigProd_zero]; rfl

theorem deriv_deriv_alongCircle_zero (l : Fin 3 → E →ₗ[ℝ] ℝ) (u z : E) :
    deriv (deriv (alongCircle l u z)) 0 = hessP l u z := by
  rw [alongCircle_eq, deriv_deriv_trigProd_zero]; rfl

theorem dP_add (l : Fin 3 → E →ₗ[ℝ] ℝ) (u z w : E) : dP l u (z + w) = dP l u z + dP l u w := by
  simp only [dP, map_add]; ring

theorem dP_smul (l : Fin 3 → E →ₗ[ℝ] ℝ) (u z : E) (c : ℝ) : dP l u (c • z) = c * dP l u z := by
  simp only [dP, map_smul, smul_eq_mul]; ring

theorem dP_self (l : Fin 3 → E →ₗ[ℝ] ℝ) (u : E) : dP l u u = 3 * cubic l u := by
  simp only [dP, cubic]; ring

theorem hessP_smul (l : Fin 3 → E →ₗ[ℝ] ℝ) (u z : E) (c : ℝ) (h0 : cubic l u = 0) :
    hessP l u (c • z) = c ^ 2 * hessP l u z := by
  simp only [hessP, h0, map_smul, smul_eq_mul]; ring

/-! ## The gradient identity at a critical point -/

theorem dP_eq_of_crit (l : Fin 3 → E →ₗ[ℝ] ℝ) {u : E} (hu : u ∈ sphereCrit l) (w : E) :
    dP l u w = 3 * cubic l u * inner ℝ u w := by
  obtain ⟨hn, hc⟩ := hu
  -- the derivative vanishes on every tangent vector
  have htan : ∀ z : E, inner ℝ u z = 0 → dP l u z = 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simpa using dP_smul l u (0 : E) 0
    have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    have h1 : ‖(‖z‖⁻¹) • z‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnz]
    have h2 : inner ℝ u ((‖z‖⁻¹) • z) = 0 := by rw [inner_smul_right, hz, mul_zero]
    have h3 := hc _ h1 h2
    rw [deriv_alongCircle_zero, dP_smul] at h3
    exact (mul_eq_zero.mp h3).resolve_left (inv_ne_zero hnz)
  have hw : inner ℝ u (w - inner ℝ u w • u) = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
  have := htan _ hw
  have hsplit : w = (w - inner ℝ u w • u) + inner ℝ u w • u := by abel
  rw [hsplit, dP_add, this, dP_smul, dP_self]
  rw [inner_add_right, inner_smul_right, hw, real_inner_self_eq_norm_sq, hn]
  ring

/-! ## Coordinates given by three independent forms -/

section Coordinates

variable [FiniteDimensional ℝ E]

theorem eq_zero_of_forms (hE : Module.finrank ℝ E = 3) {l : Fin 3 → E →ₗ[ℝ] ℝ}
    (hl : LinearIndependent ℝ l) {u : E} (hu : ∀ i, l i u = 0) : u = 0 := by
  have hspan : Submodule.span ℝ (Set.range l) = ⊤ :=
    hl.span_eq_top_of_card_eq_finrank (by simp [Subspace.dual_finrank_eq, hE])
  refine (Module.forall_dual_apply_eq_zero_iff ℝ u).mp fun φ => ?_
  have hφ : φ ∈ Submodule.span ℝ (Set.range l) := hspan ▸ Submodule.mem_top
  induction hφ using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hu i
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- The coordinate map `u ↦ (l₀ u, l₁ u, l₂ u)`. -/
def coordMap (l : Fin 3 → E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi l

theorem coordMap_injective (hE : Module.finrank ℝ E = 3) {l : Fin 3 → E →ₗ[ℝ] ℝ}
    (hl : LinearIndependent ℝ l) : Function.Injective (coordMap l) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  exact eq_zero_of_forms hE hl fun i => congrFun hu i

/-- The dual vectors `e_k` with `l_i e_k = δ_ik`. -/
noncomputable def dualVec (hE : Module.finrank ℝ E = 3) {l : Fin 3 → E →ₗ[ℝ] ℝ}
    (hl : LinearIndependent ℝ l) (k : Fin 3) : E :=
  (LinearMap.linearEquivOfInjective (coordMap l) (coordMap_injective hE hl)
    (by simp [hE])).symm (Pi.single k 1)

theorem forms_dualVec (hE : Module.finrank ℝ E = 3) {l : Fin 3 → E →ₗ[ℝ] ℝ}
    (hl : LinearIndependent ℝ l) (i k : Fin 3) :
    l i (dualVec hE hl k) = (Pi.single k (1 : ℝ) : Fin 3 → ℝ) i := by
  have := (LinearMap.linearEquivOfInjective (coordMap l) (coordMap_injective hE hl)
    (by simp [hE])).apply_symm_apply (Pi.single k 1)
  exact congrFun this i

theorem eq_sum_dualVec (hE : Module.finrank ℝ E = 3) {l : Fin 3 → E →ₗ[ℝ] ℝ}
    (hl : LinearIndependent ℝ l) (u : E) :
    u = ∑ k, l k u • dualVec hE hl k := by
  apply coordMap_injective hE hl
  funext i
  simp only [coordMap, LinearMap.pi_apply, map_sum, map_smul, forms_dualVec, smul_eq_mul]
  simp [Pi.single_apply]

end Coordinates


section Strict

variable [FiniteDimensional ℝ E]

theorem exists_unit_tangent (hE : Module.finrank ℝ E = 3) (u : E) :
    ∃ z : E, ‖z‖ = 1 ∧ inner ℝ u z = 0 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (𝕜 := ℝ) (ℝ ∙ u)
  have h2 : Module.finrank ℝ (ℝ ∙ u) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({u} : Set E)
  have h3 : (ℝ ∙ u)ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.ne_bot_iff _ |>.mp h3
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
  have hnz : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnz]
  · rw [inner_smul_right, hw, mul_zero]

theorem dP_dualVec (hE : Module.finrank ℝ E = 3) {l : Fin 3 → E →ₗ[ℝ] ℝ}
    (hl : LinearIndependent ℝ l) (u : E) :
    dP l u (dualVec hE hl 0) = l 1 u * l 2 u ∧ dP l u (dualVec hE hl 1) = l 0 u * l 2 u ∧
      dP l u (dualVec hE hl 2) = l 0 u * l 1 u := by
  simp only [dP, forms_dualVec]
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- At a critical point with `P(u) = 0` the products of pairs of coordinates vanish. -/
theorem pairs_zero (hE : Module.finrank ℝ E = 3) {l : Fin 3 → E →ₗ[ℝ] ℝ}
    (hl : LinearIndependent ℝ l) {u : E} (hu : u ∈ sphereCrit l) (h0 : cubic l u = 0) :
    l 1 u * l 2 u = 0 ∧ l 0 u * l 2 u = 0 ∧ l 0 u * l 1 u = 0 := by
  obtain ⟨e0, e1, e2⟩ := dP_dualVec hE hl u
  refine ⟨?_, ?_, ?_⟩
  · rw [← e0, dP_eq_of_crit l hu, h0]; ring
  · rw [← e1, dP_eq_of_crit l hu, h0]; ring
  · rw [← e2, dP_eq_of_crit l hu, h0]; ring

theorem exists_coord_ne_zero (hE : Module.finrank ℝ E = 3) {l : Fin 3 → E →ₗ[ℝ] ℝ}
    (hl : LinearIndependent ℝ l) {u : E} (hu : ‖u‖ = 1) : ∃ i, l i u ≠ 0 := by
  by_contra h
  push Not at h
  have := eq_zero_of_forms hE hl h
  rw [this, norm_zero] at hu
  exact zero_ne_one hu

/-- The case `l j u = l k u = 0 ≠ l i u`. -/
theorem zero_case (hE : Module.finrank ℝ E = 3) {l : Fin 3 → E →ₗ[ℝ] ℝ}
    (hl : LinearIndependent ℝ l) {u : E} (hu : ‖u‖ = 1) (h0 : cubic l u = 0) (i j k : Fin 3)
    (hjk : j ≠ k) (hj : l j u = 0) (hk : l k u = 0) (hi : l i u ≠ 0)
    (hform : ∀ z, hessP l u z = 2 * l i u * l j z * l k z) :
    ∃ z : E, ‖z‖ = 1 ∧ inner ℝ u z = 0 ∧ hessP l u z < 0 := by
  set z0 := dualVec hE hl j - l i u • dualVec hE hl k
  set z1 := z0 - inner ℝ u z0 • u
  have hz1 : inner ℝ u z1 = 0 := by
    simp only [z1, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring
  have hlj : l j z1 = 1 := by
    simp only [z1, z0, map_sub, map_smul, forms_dualVec, hj, smul_eq_mul]
    simp [hjk]
  have hlk : l k z1 = -l i u := by
    simp only [z1, z0, map_sub, map_smul, forms_dualVec, hk, smul_eq_mul]
    simp [hjk.symm]
  have hz10 : z1 ≠ 0 := by
    intro h; rw [h, map_zero] at hlj; exact zero_ne_one hlj
  have hnz : ‖z1‖ ≠ 0 := norm_ne_zero_iff.mpr hz10
  refine ⟨‖z1‖⁻¹ • z1, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnz]
  · rw [inner_smul_right, hz1, mul_zero]
  · rw [hessP_smul l u z1 _ h0, hform z1, hlj, hlk]
    have : 0 < (‖z1‖⁻¹) ^ 2 := by positivity
    have : 0 < l i u ^ 2 := by positivity
    nlinarith

/-- Weak strictness: every critical point of `p` with `p ≥ 0` has a direction of negative second
variation. -/
theorem weakly_strict (hE : Module.finrank ℝ E = 3) {l : Fin 3 → E →ₗ[ℝ] ℝ}
    (hl : LinearIndependent ℝ l) {u : E} (hu : u ∈ sphereCrit l) (hp : 0 ≤ cubic l u) :
    ∃ z : E, ‖z‖ = 1 ∧ inner ℝ u z = 0 ∧ hessP l u z < 0 := by
  rcases hp.lt_or_eq with hpos | hzero
  · obtain ⟨z, hz, hzu⟩ := exists_unit_tangent hE u
    refine ⟨z, hz, hzu, ?_⟩
    have hsum : l 0 z * l 1 u * l 2 u + l 0 u * l 1 z * l 2 u + l 0 u * l 1 u * l 2 z = 0 := by
      have := dP_eq_of_crit l hu z
      rw [hzu, mul_zero] at this
      exact this
    have key : cubic l u * hessP l u z =
        -((l 0 z * l 1 u * l 2 u) ^ 2 + (l 0 u * l 1 z * l 2 u) ^ 2 + (l 0 u * l 1 u * l 2 z) ^ 2)
          - 3 * cubic l u ^ 2 := by
      simp only [hessP, cubic]
      linear_combination (l 0 z * l 1 u * l 2 u + l 0 u * l 1 z * l 2 u + l 0 u * l 1 u * l 2 z)
        * hsum
    by_contra hcon
    push Not at hcon
    have h1 := mul_nonneg hpos.le hcon
    nlinarith [sq_nonneg (l 0 z * l 1 u * l 2 u), sq_nonneg (l 0 u * l 1 z * l 2 u),
      sq_nonneg (l 0 u * l 1 u * l 2 z)]
  · have h0 : cubic l u = 0 := hzero.symm
    obtain ⟨p12, p02, p01⟩ := pairs_zero hE hl hu h0
    obtain ⟨i, hi⟩ := exists_coord_ne_zero hE hl hu.1
    fin_cases i
    · have h1 : l 1 u = 0 := (mul_eq_zero.mp p01).resolve_left hi
      have h2 : l 2 u = 0 := (mul_eq_zero.mp p02).resolve_left hi
      exact zero_case hE hl hu.1 h0 0 1 2 (by decide) h1 h2 hi
        fun z => by simp only [hessP, h0, h1, h2]; ring
    · have h1 : l 0 u = 0 := (mul_eq_zero.mp p01).resolve_right hi
      have h2 : l 2 u = 0 := (mul_eq_zero.mp p12).resolve_left hi
      exact zero_case hE hl hu.1 h0 1 0 2 (by decide) h1 h2 hi
        fun z => by simp only [hessP, h0, h1, h2]; ring
    · have h1 : l 0 u = 0 := (mul_eq_zero.mp p02).resolve_right hi
      have h2 : l 1 u = 0 := (mul_eq_zero.mp p12).resolve_right hi
      exact zero_case hE hl hu.1 h0 2 0 1 (by decide) h1 h2 hi
        fun z => by simp only [hessP, h0, h1, h2]; ring

end Strict

section Finite

variable [FiniteDimensional ℝ E]

theorem same_sign_pos {a b : ℝ} (h : SignType.sign a = SignType.sign b) (ha : a ≠ 0) :
    0 < a * b := by
  rcases ha.lt_or_gt with ha | ha
  · rw [sign_neg ha, eq_comm, sign_eq_neg_one_iff] at h; nlinarith
  · rw [sign_pos ha, eq_comm, sign_eq_one_iff] at h; positivity

theorem same_sign_zero {a b : ℝ} (h : SignType.sign a = SignType.sign b) (ha : a = 0) : b = 0 := by
  rw [ha, _root_.sign_zero, eq_comm, _root_.sign_eq_zero_iff] at h; exact h

theorem amgm_step {a b c d : ℝ} (hab : 0 < a * b) (hc : a * c = 1 / 3) (hd : b * d = 1 / 3) :
    2 / 3 ≤ b * c + a * d ∧ (b * c + a * d ≤ 2 / 3 → a = b) := by
  have key : a * b * (b * c + a * d - 2 / 3) = (a - b) ^ 2 / 3 := by
    linear_combination b ^ 2 * hc + a ^ 2 * hd
  constructor
  · by_contra h
    have h' : b * c + a * d - 2 / 3 < 0 := by linarith [not_le.mp h]
    have := mul_neg_of_pos_of_neg hab h'
    nlinarith [sq_nonneg (a - b)]
  · intro h
    have h1 := mul_le_mul_of_nonneg_left (show b * c + a * d - 2 / 3 ≤ 0 by linarith) hab.le
    have h2 : (a - b) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b)]
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)

theorem coord_inner (hE : Module.finrank ℝ E = 3) {l : Fin 3 → E →ₗ[ℝ] ℝ}
    (hl : LinearIndependent ℝ l) {u : E} (hu : u ∈ sphereCrit l) (hP : cubic l u ≠ 0)
    (k : Fin 3) : l k u * inner ℝ u (dualVec hE hl k) = 1 / 3 := by
  obtain ⟨e0, e1, e2⟩ := dP_dualVec hE hl u
  have key : cubic l u * (3 * (l k u * inner ℝ u (dualVec hE hl k)) - 1) = 0 := by
    match k with
    | 0 =>
      have g := dP_eq_of_crit l hu (dualVec hE hl 0)
      rw [e0] at g; simp only [cubic] at g ⊢
      linear_combination (-(l 0 u)) * g
    | 1 =>
      have g := dP_eq_of_crit l hu (dualVec hE hl 1)
      rw [e1] at g; simp only [cubic] at g ⊢
      linear_combination (-(l 1 u)) * g
    | 2 =>
      have g := dP_eq_of_crit l hu (dualVec hE hl 2)
      rw [e2] at g; simp only [cubic] at g ⊢
      linear_combination (-(l 2 u)) * g
  have := (mul_eq_zero.mp key).resolve_left hP
  linarith

theorem inner_eq_sum (hE : Module.finrank ℝ E = 3) {l : Fin 3 → E →ₗ[ℝ] ℝ}
    (hl : LinearIndependent ℝ l) (u v : E) :
    inner ℝ u v = ∑ k, l k v * inner ℝ u (dualVec hE hl k) := by
  conv_lhs => rw [eq_sum_dualVec hE hl v]
  rw [inner_sum]
  simp only [inner_smul_right]

/-- Two critical points with the same signs of the three coordinates coincide. -/
theorem crit_inj (hE : Module.finrank ℝ E = 3) {l : Fin 3 → E →ₗ[ℝ] ℝ}
    (hl : LinearIndependent ℝ l) {u v : E} (hu : u ∈ sphereCrit l) (hv : v ∈ sphereCrit l)
    (hs : ∀ i, SignType.sign (l i u) = SignType.sign (l i v)) : u = v := by
  by_cases hP : cubic l u = 0
  · obtain ⟨k, hk⟩ := exists_coord_ne_zero hE hl hu.1
    obtain ⟨p12, p02, p01⟩ := pairs_zero hE hl hu hP
    have hzero : ∀ i, i ≠ k → l i u = 0 := by
      intro i hik
      fin_cases i <;> fin_cases k <;> simp_all
    have hpos := same_sign_pos (hs k) hk
    set c := l k v / l k u with hc
    have hcoord : ∀ i, l i v = c * l i u := by
      intro i
      by_cases hik : i = k
      · subst hik; rw [hc]; field_simp
      · rw [hzero i hik, same_sign_zero (hs i) (hzero i hik), mul_zero]
    have hvc : v = c • u := by
      apply coordMap_injective hE hl
      funext i
      simp [coordMap, hcoord i]
    have hcpos : 0 < c := by
      have h1 : c * (l k u * l k u) = l k u * l k v := by rw [hc]; field_simp
      nlinarith [mul_self_pos.mpr hk]
    have hnorm := hv.1
    rw [hvc, norm_smul, hu.1, mul_one, Real.norm_eq_abs, abs_of_pos hcpos] at hnorm
    rw [hvc, hnorm, one_smul]
  · have ha : ∀ i, l i u ≠ 0 := by
      intro i hi
      apply hP
      simp only [cubic]
      fin_cases i <;> simp_all
    have hab : ∀ i, 0 < l i u * l i v := fun i => same_sign_pos (hs i) (ha i)
    have hb : ∀ i, l i v ≠ 0 := fun i h => by
      have := hab i; rw [h, mul_zero] at this; exact lt_irrefl _ this
    have hPv : cubic l v ≠ 0 := by
      simp only [cubic]; exact mul_ne_zero (mul_ne_zero (hb 0) (hb 1)) (hb 2)
    have cu := coord_inner hE hl hu hP
    have cv := coord_inner hE hl hv hPv
    have iuv := inner_eq_sum hE hl u v
    have ivu := inner_eq_sum hE hl v u
    have huv : inner ℝ u v ≤ 1 := by
      have := real_inner_le_norm u v; rw [hu.1, hv.1, mul_one] at this; exact this
    have hvu : inner ℝ v u ≤ 1 := by
      have := real_inner_le_norm v u; rw [hu.1, hv.1, mul_one] at this; exact this
    rw [Fin.sum_univ_three] at iuv ivu
    have s0 := amgm_step (hab 0) (cu 0) (cv 0)
    have s1 := amgm_step (hab 1) (cu 1) (cv 1)
    have s2 := amgm_step (hab 2) (cu 2) (cv 2)
    have e0 := s0.2 (by linarith [s1.1, s2.1])
    have e1 := s1.2 (by linarith [s0.1, s2.1])
    have e2 := s2.2 (by linarith [s0.1, s1.1])
    apply coordMap_injective hE hl
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2

theorem sphereCrit_finite (hE : Module.finrank ℝ E = 3) {l : Fin 3 → E →ₗ[ℝ] ℝ}
    (hl : LinearIndependent ℝ l) : (sphereCrit l).Finite := by
  refine Set.Finite.of_finite_image (f := fun u => fun i => SignType.sign (l i u))
    (Set.toFinite _) ?_
  intro u hu v hv h
  exact crit_inj hE hl hu hv fun i => congrFun h i

end Finite

theorem isolated_of_finite {X : Type} [MetricSpace X] {S : Set X} (hfin : S.Finite) (u : X) :
    ∃ ε > 0, ∀ v ∈ S, dist v u < ε → v = u := by
  have hc : IsClosed (S \ {u}) := (hfin.subset Set.sdiff_subset).isClosed
  have hmem : (S \ {u})ᶜ ∈ nhds u := hc.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨ε, hε, fun v hv hd => ?_⟩
  by_contra hne
  exact hball (Metric.mem_ball.mpr hd) ⟨hv, hne⟩

/-- Clause 4 of `Statement`. -/
theorem sphere_clause (hE : Module.finrank ℝ E = 3) (l : Fin 3 → E →ₗ[ℝ] ℝ)
    (hl : LinearIndependent ℝ l) :
    (∀ u ∈ sphereCrit l, 0 ≤ cubic l u →
        ∃ z : E, ‖z‖ = 1 ∧ inner ℝ u z = 0 ∧ deriv (deriv (alongCircle l u z)) 0 < 0) ∧
      (sphereCrit l).Finite ∧
      ∀ u ∈ sphereCrit l, ∃ ε > 0, ∀ v ∈ sphereCrit l, dist v u < ε → v = u := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have hfin := sphereCrit_finite hE hl
  refine ⟨fun u hu hp => ?_, hfin, fun u _ => isolated_of_finite hfin u⟩
  obtain ⟨z, hz, hzu, hneg⟩ := weakly_strict hE hl hu hp
  exact ⟨z, hz, hzu, by rw [deriv_deriv_alongCircle_zero]; exact hneg⟩

end KuramotoFourCluster

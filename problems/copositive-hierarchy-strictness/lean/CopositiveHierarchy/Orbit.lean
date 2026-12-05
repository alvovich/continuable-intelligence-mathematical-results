import CopositiveHierarchy.HornExclusion
import CopositiveHierarchy.Multiplier

/-!
# Every positive entry level is attained on the Horn orbit
-/

set_option autoImplicit false

namespace CopositiveHierarchy

open MvPolynomial Matrix Filter Topology

/-! ### Binary forms in two multipliers -/

section Binary

variable {n : ℕ} (U V Q : MvPolynomial (Fin n) ℝ)

/-- The binary form of degree `r + 1` with coefficients `c`, times `Q`. -/
noncomputable def binary (r : ℕ) (c : Fin (r + 2) → ℝ) : MvPolynomial (Fin n) ℝ :=
  (∑ k : Fin (r + 2), C (c k) * (U ^ (r + 1 - k) * V ^ (k : ℕ))) * Q

theorem binary_powVec (r : ℕ) (s : ℝ) :
    binary U V Q r (powVec r s) = (U + C s * V) ^ (r + 1) * Q := by
  rw [binary, add_comm U, add_pow, ← Fin.sum_univ_eq_sum_range
    (fun k => (C s * V) ^ k * U ^ (r + 1 - k) * ((r + 1).choose k : MvPolynomial (Fin n) ℝ))]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [powVec, map_mul, map_pow, map_natCast]
  ring

theorem binary_leftVec (r : ℕ) (s : ℝ) :
    binary U V Q r (leftVec r s) = U * ((U + C s * V) ^ r * Q) := by
  rw [binary, add_comm U, add_pow, ← mul_assoc, Finset.mul_sum, Fin.sum_univ_castSucc,
    ← Fin.sum_univ_eq_sum_range
      (fun k => U * ((C s * V) ^ k * U ^ (r - k) * (r.choose k : MvPolynomial (Fin n) ℝ)))]
  congr 1
  have h0 : leftVec r s (Fin.last (r + 1)) = 0 := by simp [leftVec]
  rw [h0, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : r + 1 - (k : ℕ) = (r - k) + 1 := by have := k.2; omega
  simp only [leftVec, Fin.val_castSucc, map_mul, map_pow, map_natCast, hk]
  ring

theorem binary_rightVec (r : ℕ) (s : ℝ) :
    binary U V Q r (rightVec r s) = V * ((U + C s * V) ^ r * Q) := by
  rw [binary, add_comm U, add_pow, ← mul_assoc, Finset.mul_sum, Fin.sum_univ_succ,
    ← Fin.sum_univ_eq_sum_range
      (fun k => V * ((C s * V) ^ k * U ^ (r - k) * (r.choose k : MvPolynomial (Fin n) ℝ)))]
  congr 1
  have h0 : rightVec r s 0 = 0 := by simp [rightVec]
  rw [h0, map_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : rightVec r s k.succ = (r.choose k : ℝ) * s ^ (k : ℕ) := by
    have h := Nat.add_one_mul_choose_eq r k
    have h' : ((r : ℝ) + 1) * r.choose k = (r + 1).choose (k + 1) * (k + 1) := by exact_mod_cast h
    have hr : ((r : ℝ) + 1) ≠ 0 := by positivity
    simp only [rightVec, Fin.val_succ, Nat.add_sub_cancel]
    congr 1
    push_cast
    field_simp
    linarith
  have hk : r + 1 - (k.succ : ℕ) = r - k := by rw [Fin.val_succ]; omega
  rw [hc, hk]
  simp only [Fin.val_succ, map_mul, map_pow, map_natCast]
  ring

variable {U V Q}

/-- The closed cone of binary forms whose product with `Q` is a sum of squares. -/
noncomputable def binaryCone {e r : ℕ} (hU : U.IsHomogeneous 2) (hV : V.IsHomogeneous 2)
    (hQ : Q.IsHomogeneous (2 * e)) : ProperCone ℝ (Fin (r + 2) → ℝ) where
  carrier := {c | IsSumSq (binary U V Q r c)}
  add_mem' {c c'} hc hc' := by
    have : binary U V Q r (c + c') = binary U V Q r c + binary U V Q r c' := by
      simp only [binary, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    change IsSumSq _
    rw [this]; exact IsSumSq.add hc hc'
  zero_mem' := by
    change IsSumSq _
    simp [binary]
  smul_mem' t c hc := by
    have : binary U V Q r (t • c) = C (t : ℝ) * binary U V Q r c := by
      have h : ∀ k, (C ((t • c) k) : MvPolynomial (Fin n) ℝ) = C (t : ℝ) * C (c k) := fun k => by
        rw [← C_mul]; rfl
      simp only [binary, h, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    change IsSumSq _
    rw [this]; exact (isSumSq_C t.2).mul hc
  isClosed' := by
    refine isClosed_isSumSq (d := r + 1 + e) (fun c => binary U V Q r c) (fun c => ?_) fun x => ?_
    · rw [mul_add]
      refine IsHomogeneous.mul (IsHomogeneous.sum _ _ _ fun k _ => IsHomogeneous.C_mul ?_ _) hQ
      have h := (hU.pow (r + 1 - k)).mul (hV.pow (k : ℕ))
      have hk : 2 * (r + 1 - (k : ℕ)) + 2 * k = 2 * (r + 1) := by have := k.2; omega
      rwa [hk] at h
    · simp only [binary, map_mul, map_sum, eval_C]
      fun_prop

/-- If the level `r` holds on `[a, ∞)`, the level `r + 1` holds near `a`, on both sides. -/
theorem eventually_isSumSq {e r : ℕ} (hU : U.IsHomogeneous 2) (hV : V.IsHomogeneous 2)
    (hQ : Q.IsHomogeneous (2 * e)) (hUs : IsSumSq U) (hVs : IsSumSq V) {a : ℝ} (ha : 0 < a)
    (h : ∀ s, a ≤ s → IsSumSq ((U + C s * V) ^ r * Q)) :
    ∀ᶠ s in 𝓝 a, IsSumSq ((U + C s * V) ^ (r + 1) * Q) := by
  have key := eventually_powVec_mem ha (binaryCone (r := r) hU hV hQ) (fun s hs => ?_)
    fun s hs => ?_
  · filter_upwards [key] with s hs
    have : IsSumSq (binary U V Q r (powVec r s)) := hs
    rwa [binary_powVec] at this
  · change IsSumSq (binary U V Q r (leftVec r s))
    rw [binary_leftVec]; exact hUs.mul (h s hs)
  · change IsSumSq (binary U V Q r (rightVec r s))
    rw [binary_rightVec]; exact hVs.mul (h s hs)

end Binary

/-! ### The ray of weights `(1, s, s, s, s)` -/

/-- The weights along the ray. -/
def rayWeight (s : ℝ) : Fin 5 → ℝ := ![1, s, s, s, s]

theorem weight_rayWeight (s : ℝ) :
    weight (rayWeight s) = X 0 ^ 2 + C s * weight ![0, 1, 1, 1, 1] := by
  simp [weight, rayWeight, Fin.sum_univ_five]
  ring

theorem isHomogeneous_weight (w : Fin 5 → ℝ) : (weight w).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.C_mul ((isHomogeneous_X ℝ i).pow 2) _

theorem isHomogeneous_horn : (biquadratic horn).IsHomogeneous (2 * 2) :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.C_mul
    (((isHomogeneous_X ℝ i).pow 2).mul ((isHomogeneous_X ℝ j).pow 2)) _

theorem isSumSq_ray {r : ℕ} (hr : 1 ≤ r) {s : ℝ} (hs : 1 / 2 ≤ s) :
    IsSumSq (weight (rayWeight s) ^ r * biquadratic horn) := by
  have hs0 : 0 ≤ s := by linarith
  have hw : ∀ i, 0 ≤ rayWeight s i := by
    intro i; fin_cases i <;> simp [rayWeight, hs0]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction q with
  | zero =>
    rw [zero_add, pow_one]
    refine isSumSq_weight_mul_horn hw fun i => ?_
    have h1 : ∀ i : Fin 5, i + 1 = ![1, 2, 3, 4, 0] i := by decide
    have h2 : ∀ i : Fin 5, i - 1 = ![4, 0, 1, 2, 3] i := by decide
    rw [h1, h2]
    fin_cases i <;> simp [rayWeight] <;> linarith
  | succ q ih =>
    rw [pow_succ', mul_assoc]
    exact (isSumSq_weight hw).mul (ih (by omega))

/-- Every level is left and entered: some weight on the ray has level exactly `r + 1`. -/
theorem exists_ray {r : ℕ} (hr : 1 ≤ r) : ∃ s : ℝ, 0 < s ∧
    IsSumSq (weight (rayWeight s) ^ (r + 1) * biquadratic horn) ∧
    ¬ IsSumSq (weight (rayWeight s) ^ r * biquadratic horn) := by
  let T : Set ℝ := {s | IsSumSq (weight (rayWeight s) ^ r * biquadratic horn)}
  have hT : IsClosed T := by
    refine isClosed_isSumSq (d := r + 2) _ (fun s => ?_) fun x => ?_
    · rw [mul_add]
      exact ((isHomogeneous_weight _).pow r).mul isHomogeneous_horn
    · simp only [weight_rayWeight, map_mul, map_pow, map_add, eval_C]
      fun_prop
  have h0 : (0 : ℝ) ∉ T := by
    intro h
    have h' : IsSumSq (weight (rayWeight 0) ^ r * biquadratic horn) := h
    rw [weight_rayWeight, map_zero, zero_mul, add_zero] at h'
    exact not_isSumSq_pow_mul_horn r h'
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hT.isOpen_compl 0 h0
  let A : Set ℝ := {a | 0 < a ∧ ∀ s, a ≤ s → s ∈ T}
  have hAne : A.Nonempty := ⟨1 / 2, by norm_num, fun s hs => isSumSq_ray hr hs⟩
  have hAδ : ∀ a ∈ A, δ ≤ a := by
    rintro a ⟨ha, h⟩
    by_contra hlt
    refine hball (show a ∈ Metric.ball 0 δ from ?_) (h a le_rfl)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha]
    exact not_le.1 hlt
  have hbdd : BddBelow A := ⟨δ, hAδ⟩
  have ha0 : 0 < sInf A := hδ.trans_le (le_csInf hAne hAδ)
  have hgt : ∀ s, sInf A < s → s ∈ T := by
    intro s hs
    obtain ⟨a, ha, has⟩ := exists_lt_of_csInf_lt hAne hs
    exact ha.2 s has.le
  have hge : ∀ s, sInf A ≤ s → s ∈ T := by
    intro s hs
    have : closure (Set.Ioi (sInf A)) ⊆ T := hT.closure_subset_iff.2 hgt
    rw [closure_Ioi] at this
    exact this hs
  have hev := eventually_isSumSq (r := r) (U := X 0 ^ 2) (V := weight ![0, 1, 1, 1, 1])
    ((isHomogeneous_X ℝ 0).pow 2) (isHomogeneous_weight _) isHomogeneous_horn (isSumSq_sq _)
    (isSumSq_weight fun i => by fin_cases i <;> simp) ha0 fun s hs => by
      rw [← weight_rayWeight]; exact hge s hs
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
  by_contra hno
  push Not at hno
  have hmem : max (sInf A / 2) (sInf A - ε / 2) ∈ A := by
    refine ⟨lt_max_of_lt_left (by linarith), fun s hs => ?_⟩
    rcases le_or_gt (sInf A) s with h | h
    · exact hge s h
    · refine hno s ?_ ?_
      · exact lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hs)
      · rw [weight_rayWeight]
        refine hb ?_
        have := (le_max_right _ _).trans hs
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
  have := csInf_le hbdd hmem
  rcases le_max_iff.1 this with h | h <;> linarith

/-! ### Scaling -/

theorem isSumSq_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) {a : R}
    (h : IsSumSq a) : IsSumSq (φ a) := by
  induction h with
  | zero => rw [map_zero]; exact IsSumSq.zero
  | sq_add b _ ih => rw [map_add, map_mul]; exact IsSumSq.sq_add _ ih

/-- The substitution `xᵢ ↦ cᵢ xᵢ`. -/
noncomputable def scale (c : Fin 5 → ℝ) : MvPolynomial (Fin 5) ℝ →ₐ[ℝ] MvPolynomial (Fin 5) ℝ :=
  aeval fun i => C (c i) * X i

theorem scale_weight (c w : Fin 5 → ℝ) : scale c (weight w) = weight fun i => c i ^ 2 * w i := by
  simp only [scale, weight, map_sum, map_mul, map_pow, aeval_X, algHom_C, algebraMap_eq]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem scale_biquadratic (c : Fin 5 → ℝ) (M : Matrix (Fin 5) (Fin 5) ℝ) :
    scale c (biquadratic M) =
      biquadratic (diagonal (fun i => c i ^ 2) * M * diagonal fun i => c i ^ 2) := by
  simp only [scale, biquadratic, map_sum, map_mul, map_pow, aeval_X, algHom_C, algebraMap_eq,
    mul_diagonal, diagonal_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `D H D ∈ K_5^{(r)}` is the weighted condition on the Horn form, `wᵢ = 1 / dᵢ`. -/
theorem scaled_mem_iff {w : Fin 5 → ℝ} (hw : ∀ i, 0 < w i) (r : ℕ) :
    diagonal (fun i => (w i)⁻¹) * horn * diagonal (fun i => (w i)⁻¹) ∈ parrilo 5 r ↔
      IsSumSq (weight w ^ r * biquadratic horn) := by
  have hsymm : (diagonal (fun i => (w i)⁻¹) * horn * diagonal fun i => (w i)⁻¹).IsSymm := by
    simp [Matrix.IsSymm, transpose_mul, diagonal_transpose, horn_isSymm.eq, Matrix.mul_assoc]
  have h1 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i).le
  have h2 : ∀ i, (Real.sqrt (w i))⁻¹ ^ 2 = (w i)⁻¹ := fun i => by rw [inv_pow, h1]
  constructor
  · rintro ⟨-, h⟩
    have := isSumSq_map (scale fun i => Real.sqrt (w i)).toRingHom h
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow] at this
    rw [← weight_one, scale_weight, scale_biquadratic] at this
    simp only [h1, mul_one] at this
    have hM : diagonal (fun i => w i) * (diagonal (fun i => (w i)⁻¹) * horn *
        diagonal (fun i => (w i)⁻¹)) * diagonal (fun i => w i) = horn := by
      ext i j
      simp only [mul_diagonal, diagonal_mul]
      have := (hw i).ne'
      have := (hw j).ne'
      field_simp
    rwa [hM] at this
  · intro h
    refine ⟨hsymm, ?_⟩
    have := isSumSq_map (scale fun i => (Real.sqrt (w i))⁻¹).toRingHom h
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow] at this
    rw [scale_weight, scale_biquadratic] at this
    simp only [h2] at this
    simp only [inv_mul_cancel₀ (hw _).ne', weight_one] at this
    exact this

/-- The entry level attains every positive integer. -/
theorem main_orbit : StatementOrbit := by
  intro s hs
  have hleast : ∀ {d : Fin 5 → ℝ} {r : ℕ}, diagonal d * horn * diagonal d ∈ parrilo 5 (r + 1) →
      diagonal d * horn * diagonal d ∉ parrilo 5 r →
      IsLeast {r : ℕ | diagonal d * horn * diagonal d ∈ parrilo 5 r} (r + 1) := by
    intro d r h h'
    refine ⟨h, fun q hq => ?_⟩
    by_contra hlt
    exact h' (parrilo_mono 5 (by omega : q ≤ r) hq)
  rcases Nat.eq_or_lt_of_le hs with rfl | h2
  · refine ⟨fun _ => 1, fun _ => one_pos, hleast (r := 0) ?_ ?_⟩
    · simpa using horn_mem
    · rintro ⟨-, h⟩
      simp only [diagonal_one, Matrix.mul_one, pow_zero, _root_.one_mul] at h
      exact not_isSumSq_horn h
  · obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    obtain ⟨t, ht, hin, hout⟩ := exists_ray (r := r) (by omega)
    have hw : ∀ i, 0 < rayWeight t i := by
      intro i; fin_cases i <;> simp [rayWeight, ht]
    refine ⟨fun i => (rayWeight t i)⁻¹, fun i => inv_pos.2 (hw i), hleast ?_ ?_⟩
    · exact (scaled_mem_iff hw _).2 hin
    · exact fun h => hout ((scaled_mem_iff hw _).1 h)

/-- Every consecutive inclusion of the hierarchy over `COP_5` is strict. -/
theorem main_strict : StatementStrict := by
  intro r
  obtain ⟨d, -, h, hmin⟩ := main_orbit (r + 1) (by omega)
  exact ⟨_, h, fun h' => absurd (hmin h') (by omega)⟩

end CopositiveHierarchy

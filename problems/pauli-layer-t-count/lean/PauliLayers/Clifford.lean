import PauliLayers.Steps

/-! # Clifford unitaries -/

set_option autoImplicit false

namespace PauliLayers

open Matrix Complex

variable {n : ℕ}

theorem pauli_smul_injective {p q : Label n} {c d : ℂ} (hc : c ≠ 0)
    (h : c • pauli p = d • pauli q) : p = q := by
  classical
  have h1 : ∑ r, (Pi.single p c : Label n → ℂ) r • pauli r =
      ∑ r, (Pi.single q d : Label n → ℂ) r • pauli r := by
    rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
    · simpa using h
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  have h2 := congrFun (pauli_coeff_injective h1) p
  by_contra hne
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h2
  exact hc h2

theorem sign_ne_zero (s : ℤˣ) : ((s : ℤ) : ℂ) ≠ 0 := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

theorem isClifford_mul {C D : Matrix (Index n) (Index n) ℂ} (hC : IsClifford C)
    (hD : IsClifford D) : IsClifford (C * D) := by
  refine ⟨mul_mem hC.1 hD.1, fun p => ?_⟩
  obtain ⟨q, s, hq⟩ := hD.2 p
  obtain ⟨r, t, hr⟩ := hC.2 q
  refine ⟨r, s * t, ?_⟩
  have : C * D * pauli p * (C * D)ᴴ = C * (D * pauli p * Dᴴ) * Cᴴ := by
    rw [Matrix.conjTranspose_mul]
    noncomm_ring
  rw [this, hq, Matrix.mul_smul, Matrix.smul_mul, hr, smul_smul]
  simp

theorem isClifford_conjTranspose {C : Matrix (Index n) (Index n) ℂ} (hC : IsClifford C) :
    IsClifford Cᴴ := by
  have h1 : C * Cᴴ = 1 := mem_unitaryGroup_iff.1 hC.1
  have h2 : Cᴴ * C = 1 := mem_unitaryGroup_iff'.1 hC.1
  have hback : ∀ X Y : Matrix (Index n) (Index n) ℂ, C * X * Cᴴ = Y → X = Cᴴ * Y * C := by
    rintro X _ rfl
    calc X = (Cᴴ * C) * X * (Cᴴ * C) := by rw [h2, one_mul, mul_one]
      _ = _ := by noncomm_ring
  choose f s hf using hC.2
  have hinj : Function.Injective f := by
    intro p q hpq
    have hp := hback _ _ (hf p)
    have hq := hback _ _ (hf q)
    rw [hpq] at hp
    refine pauli_smul_injective (c := ((s q : ℤ) : ℂ)) (d := ((s p : ℤ) : ℂ)) (sign_ne_zero _) ?_
    rw [hp, hq]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [mul_comm]
  refine ⟨?_, fun q => ?_⟩
  · rw [mem_unitaryGroup_iff]
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose, h2]
  · obtain ⟨p, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) q
    refine ⟨p, s p, ?_⟩
    rw [conjTranspose_conjTranspose]
    conv_rhs => rw [hback _ _ (hf p)]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, sign_sq, one_smul]

theorem isClifford_one : IsClifford (1 : Matrix (Index n) (Index n) ℂ) :=
  ⟨one_mem _, fun p => ⟨p, 1, by simp⟩⟩

theorem isClifford_smul {c : ℂ} (hc : c * star c = 1) {C : Matrix (Index n) (Index n) ℂ}
    (hC : IsClifford C) : IsClifford (c • C) := by
  refine ⟨?_, fun p => ?_⟩
  · rw [mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul]
    exact mem_unitaryGroup_iff.1 hC.1
  · obtain ⟨q, s, h⟩ := hC.2 p
    refine ⟨q, s, ?_⟩
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hc, one_smul, h]

/-- A hermitian unitary that maps every Pauli operator to a multiple of a Pauli operator. -/
theorem isClifford_of_smul {H : Matrix (Index n) (Index n) ℂ} (hh : Hᴴ = H) (hu : H * H = 1)
    (h : ∀ p, ∃ (q : Label n) (c : ℂ), H * pauli p * H = c • pauli q) : IsClifford H := by
  refine ⟨?_, fun p => ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hh, hu]
  · obtain ⟨q, c, hq⟩ := h p
    have h1 : (c ^ 2) • pauli (0 : Label n) = (1 : ℂ) • pauli (0 : Label n) := by
      rw [one_smul, pauli_zero]
      calc (c ^ 2) • (1 : Matrix (Index n) (Index n) ℂ) = (c • pauli q) * (c • pauli q) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli_mul_self, sq]
        _ = (H * pauli p * H) * (H * pauli p * H) := by rw [hq]
        _ = H * pauli p * (H * H) * pauli p * H := by noncomm_ring
        _ = H * (pauli p * pauli p) * H := by rw [hu, mul_one]; noncomm_ring
        _ = 1 := by rw [pauli_mul_self, mul_one, hu]
    have h2 : c ^ 2 = 1 := by
      have h3 := congrFun (congrFun h1 (fun _ => 0)) (fun _ => 0)
      rw [pauli_zero] at h3
      simpa using h3
    rw [hh, hq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h2.trans (one_pow 2).symm) with rfl | rfl
    · exact ⟨q, 1, by simp⟩
    · exact ⟨q, -1, by simp⟩

/-- The Clifford unitary `(P + Q)/√2` for anticommuting Pauli operators; it interchanges them. -/
noncomputable def swapC (p q : Label n) : Matrix (Index n) (Index n) ℂ :=
  r2⁻¹ • (pauli p + pauli q)

theorem r2_star : star r2 = r2 := Complex.conj_ofReal _

theorem r2_inv_star : star r2⁻¹ = r2⁻¹ := by rw [star_inv₀, r2_star]

theorem swapC_conjTranspose (p q : Label n) : (swapC p q)ᴴ = swapC p q := by
  rw [swapC, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, pauli_conjTranspose,
    pauli_conjTranspose, r2_inv_star]

theorem swapC_mul (p q : Label n) (X : Matrix (Index n) (Index n) ℂ) :
    swapC p q * X * swapC p q =
      (1 / 2 : ℂ) • ((pauli p + pauli q) * X * (pauli p + pauli q)) := by
  rw [swapC, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, r2_inv_sq]

theorem swapC_sq {p q : Label n} (h : symp p q = 1) : swapC p q * swapC p q = 1 := by
  obtain ⟨-, -, h2⟩ := pauli_anticomm h
  have := swapC_mul p q 1
  rw [mul_one] at this
  rw [this, mul_one, add_mul, mul_add, mul_add, pauli_mul_self, pauli_mul_self, h2]
  module

theorem swapC_apply {p q : Label n} (h : symp p q = 1) :
    swapC p q * pauli p * (swapC p q)ᴴ = pauli q := by
  obtain ⟨-, -, h2⟩ := pauli_anticomm h
  rw [swapC_conjTranspose, swapC_mul]
  have h3 : (pauli p + pauli q) * pauli p * (pauli p + pauli q) =
      pauli p * pauli p * pauli p + pauli p * pauli p * pauli q + pauli q * pauli p * pauli p +
        pauli q * pauli p * pauli q := by noncomm_ring
  have h4 : pauli q * pauli p * pauli q = -pauli p := by
    rw [h2, neg_mul, mul_assoc, pauli_mul_self, mul_one]
  rw [h3, h4, pauli_mul_self, one_mul, one_mul, mul_assoc, pauli_mul_self, mul_one]
  module

theorem swapC_fix {p q r : Label n} (h : symp p q = 1) (hp : symp r p = 0) (hq : symp r q = 0) :
    swapC p q * pauli r * (swapC p q)ᴴ = pauli r := by
  have h1 : swapC p q * pauli r = pauli r * swapC p q := by
    rw [swapC, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, pauli_comm hp, pauli_comm hq]
  rw [h1, swapC_conjTranspose, mul_assoc, swapC_sq h, mul_one]

/-- The sign with which `P_p` passes through `P_q`. -/
theorem pauli_mul_comm (p q : Label n) :
    pauli p * pauli q = chi (symp p q) • (pauli q * pauli p) := by
  rcases zmod_two (symp p q) with h | h
  · rw [h, pauli_comm h]
    simp [chi]
  · obtain ⟨-, -, h2⟩ := pauli_anticomm h
    rw [h, h2]
    simp [chi]

theorem swapC_isClifford {p q : Label n} (h : symp p q = 1) : IsClifford (swapC p q) := by
  refine isClifford_of_smul (swapC_conjTranspose p q) (swapC_sq h) fun r => ?_
  obtain ⟨-, -, h2⟩ := pauli_anticomm h
  have h3 : (pauli p + pauli q) * pauli r * (pauli p + pauli q) =
      pauli r * ((chi (symp p r) • pauli p + chi (symp q r) • pauli q) *
        (pauli p + pauli q)) := by
    rw [add_mul (pauli p) (pauli q) (pauli r), pauli_mul_comm p r, pauli_mul_comm q r]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
  rw [swapC_mul, h3]
  have hmul : (pauli p + pauli q) * (pauli p + pauli q) = (2 : ℂ) • 1 := by
    rw [add_mul, mul_add, mul_add, pauli_mul_self, pauli_mul_self, h2]
    module
  have hmul' : (pauli p - pauli q) * (pauli p + pauli q) = (2 : ℂ) • (pauli p * pauli q) := by
    rw [sub_mul, mul_add, mul_add, pauli_mul_self, pauli_mul_self, h2]
    module
  have hprod : ∃ c : ℂ, pauli r * (pauli p * pauli q) = c • pauli (r + (p + q)) := by
    obtain ⟨c, hc, -⟩ := pauli_mul p q
    obtain ⟨d, hd, -⟩ := pauli_mul r (p + q)
    exact ⟨c * d, by rw [hc, Matrix.mul_smul, hd, smul_smul]⟩
  obtain ⟨c, hc⟩ := hprod
  rcases zmod_two (symp p r) with h4 | h4 <;> rcases zmod_two (symp q r) with h5 | h5 <;>
    simp only [h4, h5, chi, if_true, one_ne_zero, if_false, one_smul, neg_smul]
  · rw [hmul]
    exact ⟨r, 1, by simp⟩
  · rw [← sub_eq_add_neg, hmul', Matrix.mul_smul, hc]
    exact ⟨r + (p + q), c, by rw [smul_smul, smul_smul]; norm_num⟩
  · rw [show -pauli p + pauli q = -(pauli p - pauli q) by abel, neg_mul, hmul', mul_neg,
      Matrix.mul_smul, hc]
    exact ⟨r + (p + q), -c, by rw [smul_neg, smul_smul, smul_smul, neg_smul]; norm_num⟩
  · rw [show -pauli p + -pauli q = -(pauli p + pauli q) by abel, neg_mul, hmul]
    exact ⟨r, -1, by simp⟩

/-- The Clifford unitary `exp(iπP/4) = (1 + iP)/√2`. -/
noncomputable def quarter (p : Label n) : Matrix (Index n) (Index n) ℂ :=
  r2⁻¹ • (1 + I • pauli p)

theorem quarter_isClifford (p : Label n) : IsClifford (quarter p) := by
  have hd : (quarter p)ᴴ = r2⁻¹ • (1 - I • pauli p) := by
    rw [quarter, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, pauli_conjTranspose, r2_inv_star, star_def, conj_I, neg_smul,
      ← sub_eq_add_neg]
  have hconj : ∀ X, quarter p * X * (quarter p)ᴴ = (1 / 2 : ℂ) •
      (X + pauli p * X * pauli p + I • (pauli p * X - X * pauli p)) := by
    intro X
    rw [hd, quarter, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, r2_inv_sq]
    congr 1
    simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
      I_mul_I]
    module
  refine ⟨?_, fun q => ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    have := hconj 1
    rw [mul_one] at this
    rw [this, mul_one, one_mul, pauli_mul_self]
    module
  · rw [hconj]
    rcases zmod_two (symp p q) with h | h
    · refine ⟨q, 1, ?_⟩
      rw [pauli_comm h, mul_assoc, pauli_mul_self]
      simp only [mul_one, sub_self, smul_zero, add_zero, Units.val_one, Int.cast_one, one_smul]
      module
    · obtain ⟨s, h1, h2⟩ := pauli_anticomm h
      refine ⟨p + q, -s, ?_⟩
      have h3 : pauli p * pauli q * pauli p = -pauli q := by
        rw [show pauli p * pauli q = -(pauli q * pauli p) by rw [h2, neg_neg], neg_mul, mul_assoc,
          pauli_mul_self, mul_one]
      rw [h3, h2, h1]
      simp only [Units.val_neg, Int.cast_neg]
      have h4 : (1 / 2 : ℂ) * (I * (2 * (((s : ℤ) : ℂ) * I))) = -((s : ℤ) : ℂ) := by
        linear_combination ((s : ℤ) : ℂ) * I_sq
      rw [← h4]
      module

theorem rot_neg_eq (p : Label n) : rot (p, -1) = rot (p, 1) * quarter p := by
  have hc : (Real.cos (Real.pi / 8) : ℂ) ^ 2 - (Real.sin (Real.pi / 8) : ℂ) ^ 2 = r2⁻¹ := by
    have h1 : Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 = (Real.sqrt 2)⁻¹ := by
      rw [← Real.cos_two_mul', show 2 * (Real.pi / 8) = Real.pi / 4 by ring,
        Real.cos_pi_div_four, half_sqrt_two]
    rw [r2]
    exact_mod_cast h1
  have hs : 2 * (Real.sin (Real.pi / 8) : ℂ) * (Real.cos (Real.pi / 8) : ℂ) = r2⁻¹ := by
    have h1 : 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = (Real.sqrt 2)⁻¹ := by
      rw [← Real.sin_two_mul, show 2 * (Real.pi / 8) = Real.pi / 4 by ring,
        Real.sin_pi_div_four, half_sqrt_two]
    rw [r2]
    exact_mod_cast h1
  have hcs : (Real.cos (Real.pi / 8) : ℂ) ^ 2 + (Real.sin (Real.pi / 8) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi / 8)
  rw [rot_eq, rot_eq, quarter]
  generalize (Real.cos (Real.pi / 8) : ℂ) = c at *
  generalize (Real.sin (Real.pi / 8) : ℂ) = d at *
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_mul,
    Matrix.mul_smul, sub_mul, Matrix.smul_mul, mul_add, mul_one, pauli_mul_self, smul_smul]
  have h1 : c = r2⁻¹ * (c + d) := by
    rw [mul_add]
    nth_rewrite 1 [← hc]
    rw [← hs]
    linear_combination (-c) * hcs
  have h2 : d = r2⁻¹ * (c - d) := by
    rw [mul_sub]
    nth_rewrite 1 [← hs]
    rw [← hc]
    linear_combination (-d) * hcs
  match_scalars
  · linear_combination h1 + r2⁻¹ * d * I_sq
  · linear_combination I * h2

end PauliLayers

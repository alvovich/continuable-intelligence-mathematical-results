import PauliLayers.Clifford
import PauliLayers.Growth

/-! # Circuits for words of commuting layers -/

set_option autoImplicit false

namespace PauliLayers

open Matrix Complex

variable {n : ℕ}

theorem tCircuit_mul {m : ℕ} {U C : Matrix (Index n) (Index n) ℂ} (h : TCircuit m U)
    (hC : IsClifford C) : TCircuit m (U * C) := by
  cases h with
  | clifford hU => exact TCircuit.clifford (isClifford_mul hU hC)
  | gate j hU hD =>
    rw [mul_assoc]
    exact TCircuit.gate j hU (isClifford_mul hD hC)

theorem tDepthCircuit_mul {m : ℕ} {U C : Matrix (Index n) (Index n) ℂ} (h : TDepthCircuit m U)
    (hC : IsClifford C) : TDepthCircuit m (U * C) := by
  cases h with
  | clifford hU => exact TDepthCircuit.clifford (isClifford_mul hU hC)
  | layer S hU hD =>
    rw [mul_assoc]
    exact TDepthCircuit.layer S hU (isClifford_mul hD hC)

theorem tLayer_empty : tLayer (∅ : Finset (Fin n)) = 1 := by
  simp [tLayer, ← Matrix.diagonal_one]

theorem tLayer_insert {j : Fin n} {S : Finset (Fin n)} (h : j ∉ S) :
    tLayer (insert j S) = tLayer S * tLayer {j} := by
  rw [tLayer, tLayer, tLayer, Matrix.diagonal_mul_diagonal]
  congr 1
  funext u
  rw [Finset.prod_insert h, Finset.prod_singleton, mul_comm]

theorem tLayer_comm (S S' : Finset (Fin n)) : tLayer S * tLayer S' = tLayer S' * tLayer S := by
  rw [tLayer, tLayer, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext u
  rw [mul_comm]

theorem tCircuit_layer (S : Finset (Fin n)) {m : ℕ} {U : Matrix (Index n) (Index n) ℂ}
    (h : TCircuit m U) : TCircuit (m + S.card) (U * tLayer S) := by
  induction S using Finset.induction_on with
  | empty => simpa [tLayer_empty] using h
  | insert j S hj ih =>
    rw [Finset.card_insert_of_notMem hj, ← add_assoc, tLayer_insert hj, ← mul_assoc]
    have := TCircuit.gate j ih isClifford_one
    rwa [mul_one] at this

/-- A circuit of T-depth `d` has at most `n d` gates `T`. -/
theorem tCircuit_of_depth {d : ℕ} {U : Matrix (Index n) (Index n) ℂ} (h : TDepthCircuit d U) :
    ∃ m ≤ n * d, TCircuit m U := by
  induction h with
  | clifford hU => exact ⟨0, Nat.zero_le _, TCircuit.clifford hU⟩
  | @layer d U C S _ hC ih =>
    obtain ⟨m, hm, hU⟩ := ih
    refine ⟨m + S.card, ?_, tCircuit_mul (tCircuit_layer S hU) hC⟩
    have : S.card ≤ n := by simpa using S.card_le_univ
    rw [Nat.mul_succ]
    exact Nat.add_le_add hm this

/-- The label of the Pauli operator `Z` on the qubit `j`. -/
def zl (j : Fin n) : Label n := Pi.single j (0, 1)

/-- The label of the Pauli operator `X` on the qubit `j`. -/
def xl (j : Fin n) : Label n := Pi.single j (1, 0)

theorem symp_zl (j : Fin n) (q : Label n) : symp (zl j) q = (q j).1 := by
  rw [symp, Finset.sum_eq_single j]
  · simp [zl]
  · intro b _ hb
    simp [zl, Pi.single_eq_of_ne hb]
  · simp

theorem symp_xl (j : Fin n) (q : Label n) : symp (xl j) q = (q j).2 := by
  rw [symp, Finset.sum_eq_single j]
  · simp [xl]
  · intro b _ hb
    simp [xl, Pi.single_eq_of_ne hb]
  · simp

theorem pauli_zl (j : Fin n) :
    pauli (zl j) = diagonal fun u : Index n => if u j = 1 then (-1 : ℂ) else 1 := by
  have hz : ∀ a b : Fin 2, sigma ((0, 1) : ZMod 2 × ZMod 2) a b =
      if a = b then (if a = 1 then (-1 : ℂ) else 1) else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [sigma]
  ext u v
  rw [Matrix.diagonal_apply]
  simp only [pauli, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl, Finset.prod_eq_single j]
    · simp [zl, hz]
    · intro b _ hb
      simp [zl, Pi.single_eq_of_ne hb, sigma_zero]
    · simp
  · rw [if_neg huv]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 huv
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hij : i = j
    · subst hij
      simp [zl, hz, hi]
    · simp [zl, Pi.single_eq_of_ne hij, sigma_zero, hi]

/-- The rotation about `Z` is the gate `T` up to a phase. -/
theorem rot_zl (j : Fin n) :
    rot (zl j, 1) = exp (-(I * (Real.pi / 8))) • tLayer {j} := by
  have hc : ((Real.cos (Real.pi / 8) : ℝ) : ℂ) = cos (Real.pi / 8) := by push_cast; rfl
  have hs : ((Real.sin (Real.pi / 8) : ℝ) : ℂ) = sin (Real.pi / 8) := by push_cast; rfl
  rw [rot_eq, pauli_zl, tLayer, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
    ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_sub, hc, hs]
  congr 1
  funext u
  simp only [Finset.prod_singleton, Pi.smul_apply, smul_eq_mul, Units.val_one, Int.cast_one,
    one_mul]
  by_cases hu : u j = 1
  · rw [if_pos hu, if_pos hu, ← exp_add,
      show -(I * ((Real.pi : ℂ) / 8)) + I * ((Real.pi : ℂ) / 4) = (Real.pi / 8 : ℂ) * I by ring,
      exp_mul_I]
    ring
  · rw [if_neg hu, if_neg hu,
      show -(I * ((Real.pi : ℂ) / 8)) = (-(Real.pi / 8 : ℂ)) * I by ring, mul_one, exp_mul_I,
      cos_neg, sin_neg]
    ring

theorem phase_mul_star :
    exp (-(I * ((Real.pi : ℂ) / 8))) * star (exp (-(I * ((Real.pi : ℂ) / 8)))) = 1 := by
  have h : (starRingEnd ℂ) (-(I * ((Real.pi : ℂ) / 8))) = I * ((Real.pi : ℂ) / 8) := by
    rw [show ((Real.pi : ℂ) / 8) = ((Real.pi / 8 : ℝ) : ℂ) by push_cast; rfl, map_neg, map_mul,
      conj_I, conj_ofReal]
    ring
  rw [star_def, ← exp_conj, ← exp_add, h, neg_add_cancel, exp_zero]

/-- Every rotation about `Z` is a gate `T` times a Clifford unitary commuting with all layers of
gates `T`. -/
theorem rot_zl_sign (j : Fin n) (s : ℤˣ) : ∃ K : Matrix (Index n) (Index n) ℂ,
    IsClifford K ∧ rot (zl j, s) = tLayer {j} * K ∧ ∀ S : Finset (Fin n),
      K * tLayer S = tLayer S * K := by
  have hcomm : ∀ S : Finset (Fin n), pauli (zl j) * tLayer S = tLayer S * pauli (zl j) := by
    intro S
    rw [pauli_zl, tLayer, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext u
    rw [mul_comm]
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine ⟨exp (-(I * (Real.pi / 8))) • 1, isClifford_smul phase_mul_star isClifford_one, ?_, ?_⟩
    · rw [rot_zl, Matrix.mul_smul, mul_one]
    · intro S
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  · refine ⟨exp (-(I * (Real.pi / 8))) • quarter (zl j),
      isClifford_smul phase_mul_star (quarter_isClifford _), ?_, ?_⟩
    · rw [rot_neg_eq, rot_zl, Matrix.mul_smul, Matrix.smul_mul]
    · intro S
      rw [Matrix.smul_mul, Matrix.mul_smul, quarter, Matrix.smul_mul, Matrix.mul_smul, add_mul,
        mul_add, Matrix.smul_mul, Matrix.mul_smul, hcomm, one_mul, mul_one]

/-- A product of rotations about the operators `Z` of different qubits. -/
theorem prod_rot_zl (J : List (Fin n × ℤˣ)) (hJ : (J.map Prod.fst).Nodup) :
    ∃ K : Matrix (Index n) (Index n) ℂ, IsClifford K ∧
      (J.map fun x => rot (zl x.1, x.2)).prod = tLayer (J.map Prod.fst).toFinset * K ∧
      ∀ S : Finset (Fin n), K * tLayer S = tLayer S * K := by
  induction J with
  | nil =>
    exact ⟨1, isClifford_one, by simp [tLayer_empty], fun S => by rw [one_mul, mul_one]⟩
  | cons x J ih =>
    rw [List.map_cons, List.nodup_cons] at hJ
    obtain ⟨K, hK, hprod, hcomm⟩ := ih hJ.2
    obtain ⟨K', hK', hrot, hcomm'⟩ := rot_zl_sign x.1 x.2
    refine ⟨K' * K, isClifford_mul hK' hK, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, hprod, hrot, List.map_cons, List.toFinset_cons,
        tLayer_insert (by simpa using hJ.1), tLayer_comm _ {x.1}]
      calc tLayer {x.1} * K' * (tLayer (J.map Prod.fst).toFinset * K)
          = tLayer {x.1} * (K' * tLayer (J.map Prod.fst).toFinset) * K := by noncomm_ring
        _ = _ := by rw [hcomm']; noncomm_ring
    · intro S
      rw [mul_assoc, hcomm, ← mul_assoc, hcomm', mul_assoc]

theorem forall₂_exists {α β : Type*} {R : α → β → Prop} {L : List α} {J : List β}
    (h : List.Forall₂ R L J) : ∀ j ∈ J, ∃ a ∈ L, R a j := by
  induction h with
  | nil => intro j hj; exact absurd hj List.not_mem_nil
  | cons hab _ ih =>
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih j hj
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem forall₂_imp_mem {α β : Type*} {R R' : α → β → Prop} {L : List α} {J : List β}
    (h : List.Forall₂ R L J) : (∀ a, ∀ j ∈ J, R a j → R' a j) → List.Forall₂ R' L J := by
  induction h with
  | nil => intro _; exact List.Forall₂.nil
  | cons hab _ ih =>
    intro hR
    exact List.Forall₂.cons (hR _ _ List.mem_cons_self hab)
      (ih fun a j hj => hR a j (List.mem_cons_of_mem _ hj))

/-- Clifford unitaries preserve the symplectic form. -/
theorem symp_conj {C : Matrix (Index n) (Index n) ℂ} (hC : IsClifford C) {p q p' q' : Label n}
    {s t : ℤˣ} (hp : C * pauli p * Cᴴ = ((s : ℤ) : ℂ) • pauli p')
    (hq : C * pauli q * Cᴴ = ((t : ℤ) : ℂ) • pauli q') : symp p q = symp p' q' := by
  have h2 : Cᴴ * C = 1 := mem_unitaryGroup_iff'.1 hC.1
  have hmul : ∀ X Y : Matrix (Index n) (Index n) ℂ,
      C * (X * Y) * Cᴴ = (C * X * Cᴴ) * (C * Y * Cᴴ) := by
    intro X Y
    calc C * (X * Y) * Cᴴ = C * X * (Cᴴ * C) * Y * Cᴴ := by rw [h2]; noncomm_ring
      _ = _ := by noncomm_ring
  have h3 := congrArg (fun X => C * X * Cᴴ) (pauli_mul_comm p q)
  simp only [Matrix.mul_smul, Matrix.smul_mul] at h3
  rw [hmul, hmul, hp, hq] at h3
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at h3
  rw [pauli_mul_comm p' q'] at h3
  have hne : pauli q' * pauli p' ≠ 0 := by
    intro h0
    have h4 : (pauli q' * pauli p') * (pauli p' * pauli q') = 1 := by
      rw [mul_assoc, ← mul_assoc (pauli p'), pauli_mul_self, one_mul, pauli_mul_self]
    rw [h0, zero_mul] at h4
    exact zero_ne_one h4
  rw [smul_smul] at h3
  have h5 := smul_left_injective ℂ hne h3
  have hst : ((s : ℤ) : ℂ) * ((t : ℤ) : ℂ) ≠ 0 := mul_ne_zero (sign_ne_zero s) (sign_ne_zero t)
  have h6 : chi (symp p q) = chi (symp p' q') := by
    have : ((s : ℤ) : ℂ) * ((t : ℤ) : ℂ) * (chi (symp p' q') - chi (symp p q)) = 0 := by
      linear_combination h5
    exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hst)).symm
  rcases zmod_two (symp p q) with h | h <;> rcases zmod_two (symp p' q') with h' | h' <;>
    rw [h, h'] at h6 ⊢ <;> simp [chi] at h6
  · norm_num at h6
  · norm_num at h6

/-- A Clifford unitary that maps `Z` on the qubit `j` to a given Pauli operator and fixes the
operators `Z` on the other qubits with which the given operator commutes. -/
theorem exists_move (j : Fin n) (q : Label n) (hq : q j ≠ 0) :
    ∃ D : Matrix (Index n) (Index n) ℂ, IsClifford D ∧ D * pauli (zl j) * Dᴴ = pauli q ∧
      ∀ i, i ≠ j → (q i).1 = 0 → D * pauli (zl i) * Dᴴ = pauli (zl i) := by
  have hzz : ∀ i, i ≠ j → symp (zl i) (zl j) = 0 := by
    intro i hi
    rw [symp_zl]
    simp [zl, Pi.single_eq_of_ne hi]
  have hzx : ∀ i, i ≠ j → symp (zl i) (xl j) = 0 := by
    intro i hi
    rw [symp_zl]
    simp [xl, Pi.single_eq_of_ne hi]
  rcases zmod_two (q j).1 with h | h
  · have h2 : (q j).2 = 1 := by
      rcases zmod_two (q j).2 with h2 | h2
      · exact absurd (Prod.ext h h2) hq
      · exact h2
    have h3 : symp (xl j) q = 1 := by rw [symp_xl, h2]
    have h4 : symp (zl j) (xl j) = 1 := by rw [symp_zl]; simp [xl]
    have hexp : ∀ r, swapC (xl j) q * swapC (zl j) (xl j) * pauli r *
        (swapC (xl j) q * swapC (zl j) (xl j))ᴴ =
        swapC (xl j) q * (swapC (zl j) (xl j) * pauli r * (swapC (zl j) (xl j))ᴴ) *
          (swapC (xl j) q)ᴴ := by
      intro r
      rw [Matrix.conjTranspose_mul]
      noncomm_ring
    refine ⟨swapC (xl j) q * swapC (zl j) (xl j),
      isClifford_mul (swapC_isClifford h3) (swapC_isClifford h4), ?_, ?_⟩
    · rw [hexp, swapC_apply h4, swapC_apply h3]
    · intro i hi hqi
      rw [hexp, swapC_fix h4 (hzz i hi) (hzx i hi),
        swapC_fix h3 (hzx i hi) (by rw [symp_zl, hqi])]
  · have h3 : symp (zl j) q = 1 := by rw [symp_zl, h]
    refine ⟨swapC (zl j) q, swapC_isClifford h3, swapC_apply h3, ?_⟩
    intro i hi hqi
    exact swapC_fix h3 (hzz i hi) (by rw [symp_zl, hqi])

/-- A layer is simultaneously conjugate, by a Clifford unitary, to operators `Z` of different
qubits. -/
theorem exists_diagonalizer (L : List (Label n × ℤˣ)) (hL : IsLayer L) :
    ∃ (C : Matrix (Index n) (Index n) ℂ) (J : List (Fin n)), IsClifford C ∧ J.Nodup ∧
      List.Forall₂ (fun a j => ∃ s : ℤˣ,
        C * pauli (zl j) * Cᴴ = ((s : ℤ) : ℂ) • pauli a.1) L J := by
  induction L with
  | nil => exact ⟨1, [], isClifford_one, List.nodup_nil, List.Forall₂.nil⟩
  | cons a L ih =>
    obtain ⟨hL', hna, hcomm⟩ := isLayer_cons hL
    obtain ⟨C, J, hC, hJ, hCJ⟩ := ih hL'
    have h1 : C * Cᴴ = 1 := mem_unitaryGroup_iff.1 hC.1
    have h2 : Cᴴ * C = 1 := mem_unitaryGroup_iff'.1 hC.1
    obtain ⟨q, s, hq⟩ := (isClifford_conjTranspose hC).2 a.1
    rw [conjTranspose_conjTranspose] at hq
    have hq' : C * pauli q * Cᴴ = ((s : ℤ) : ℂ) • pauli a.1 := by
      have h3 : pauli q = ((s : ℤ) : ℂ) • (Cᴴ * pauli a.1 * C) := by
        rw [hq, smul_smul, sign_sq, one_smul]
      rw [h3, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc C * (Cᴴ * pauli a.1 * C) * Cᴴ = (C * Cᴴ) * pauli a.1 * (C * Cᴴ) := by noncomm_ring
        _ = _ := by rw [h1, one_mul, mul_one]
    have hqJ : ∀ j ∈ J, (q j).1 = 0 := by
      intro j hj
      obtain ⟨b, hb, t, hbt⟩ := forall₂_exists hCJ j hj
      rw [← symp_zl, symp_conj hC hbt hq', symp_comm]
      exact hcomm b hb
    have hspan : ∀ r ∈ Submodule.span (ZMod 2) {r : Label n | ∃ j ∈ J, zl j = r},
        ∃ p ∈ layerSpan L, ∃ c : ℂ, c ≠ 0 ∧ C * pauli r * Cᴴ = c • pauli p := by
      intro r hr
      refine Submodule.span_induction
        (p := fun r _ => ∃ p ∈ layerSpan L, ∃ c : ℂ, c ≠ 0 ∧ C * pauli r * Cᴴ = c • pauli p)
        ?_ ?_ ?_ ?_ hr
      · rintro _ ⟨j, hj, rfl⟩
        obtain ⟨b, hb, t, hbt⟩ := forall₂_exists hCJ j hj
        exact ⟨b.1, mem_layerSpan hb, _, sign_ne_zero t, hbt⟩
      · exact ⟨0, Submodule.zero_mem _, 1, one_ne_zero, by rw [pauli_zero, mul_one, h1, one_smul]⟩
      · rintro x y _ _ ⟨p, hp, c, hc, hpc⟩ ⟨p', hp', c', hc', hpc'⟩
        obtain ⟨d, hd, hd2⟩ := pauli_mul x y
        obtain ⟨d', hd', hd2'⟩ := pauli_mul p p'
        have hchi : ∀ z : ZMod 2, chi z ≠ 0 := by
          intro z
          rcases zmod_two z with rfl | rfl <;> simp [chi]
        have hd0 : d ≠ 0 := by
          rintro rfl
          exact hchi _ (hd2.symm.trans (by norm_num))
        have hd0' : d' ≠ 0 := by
          rintro rfl
          exact hchi _ (hd2'.symm.trans (by norm_num))
        refine ⟨p + p', Submodule.add_mem _ hp hp', d⁻¹ * (c * c' * d'),
          mul_ne_zero (inv_ne_zero hd0) (mul_ne_zero (mul_ne_zero hc hc') hd0'), ?_⟩
        have h4 : pauli (x + y) = d⁻¹ • (pauli x * pauli y) := by
          rw [hd, smul_smul, inv_mul_cancel₀ hd0, one_smul]
        rw [h4, Matrix.mul_smul, Matrix.smul_mul, ← smul_smul]
        congr 1
        calc C * (pauli x * pauli y) * Cᴴ = C * pauli x * (Cᴴ * C) * pauli y * Cᴴ := by
              rw [h2]; noncomm_ring
          _ = (C * pauli x * Cᴴ) * (C * pauli y * Cᴴ) := by noncomm_ring
          _ = _ := by rw [hpc, hpc', Matrix.smul_mul, Matrix.mul_smul, smul_smul, hd', smul_smul]
      · rintro x y _ ⟨p, hp, c, hc, hpc⟩
        rcases zmod_two x with rfl | rfl
        · exact ⟨0, Submodule.zero_mem _, 1, one_ne_zero, by
            rw [zero_smul, pauli_zero, mul_one, h1, one_smul]⟩
        · exact ⟨p, hp, c, hc, by rw [one_smul]; exact hpc⟩
    have hex : ∃ j, j ∉ J ∧ q j ≠ 0 := by
      by_contra hno
      push Not at hno
      have hmem : q ∈ Submodule.span (ZMod 2) {r : Label n | ∃ j ∈ J, zl j = r} := by
        have hsum : q = ∑ j ∈ J.toFinset, (q j).2 • zl j := by
          funext i
          rw [Finset.sum_apply]
          by_cases hi : i ∈ J
          · rw [Finset.sum_eq_single i]
            · simp only [Pi.smul_apply, zl, Pi.single_eq_same]
              ext
              · simpa using hqJ i hi
              · simp
            · intro b _ hb
              simp [zl, Pi.single_eq_of_ne (Ne.symm hb)]
            · intro h
              exact absurd (List.mem_toFinset.2 hi) h
          · rw [hno i hi, Finset.sum_eq_zero]
            intro b hb
            have : i ≠ b := fun h => hi (h ▸ List.mem_toFinset.1 hb)
            simp [zl, Pi.single_eq_of_ne this]
        rw [hsum]
        exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨j, List.mem_toFinset.1 hj, rfl⟩)
      obtain ⟨p, hp, c, hc, hpc⟩ := hspan q hmem
      rw [hq'] at hpc
      exact hna (pauli_smul_injective (sign_ne_zero s) hpc ▸ hp)
    obtain ⟨j, hj, hqj⟩ := hex
    obtain ⟨D, hD, hDj, hDi⟩ := exists_move j q hqj
    have hexp : ∀ r, C * D * pauli r * (C * D)ᴴ = C * (D * pauli r * Dᴴ) * Cᴴ := by
      intro r
      rw [Matrix.conjTranspose_mul]
      noncomm_ring
    refine ⟨C * D, j :: J, isClifford_mul hC hD, List.nodup_cons.2 ⟨hj, hJ⟩,
      List.Forall₂.cons ⟨s, by rw [hexp, hDj, hq']⟩ (forall₂_imp_mem hCJ ?_)⟩
    rintro b i hi ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hexp, hDi i (fun h => hj (h ▸ hi)) (hqJ i hi), ht]

/-- A layer is one layer of gates `T` between Clifford unitaries. -/
theorem layer_eq (L : List (Label n × ℤˣ)) (hL : IsLayer L) :
    ∃ (C K : Matrix (Index n) (Index n) ℂ) (S : Finset (Fin n)), IsClifford C ∧ IsClifford K ∧
      S.card = L.length ∧ (L.map rot).prod = C * tLayer S * K := by
  obtain ⟨C, J, hC, hJ, hCJ⟩ := exists_diagonalizer L hL
  have h1 : C * Cᴴ = 1 := mem_unitaryGroup_iff.1 hC.1
  have h2 : Cᴴ * C = 1 := mem_unitaryGroup_iff'.1 hC.1
  have hprod : ∃ M : List (Fin n × ℤˣ), M.map Prod.fst = J ∧
      (L.map rot).prod = C * (M.map fun x => rot (zl x.1, x.2)).prod * Cᴴ := by
    clear hL hJ
    induction hCJ with
    | nil => exact ⟨[], rfl, by simp [h1]⟩
    | @cons a j L J haj _ ih =>
      obtain ⟨M, hM, hprod⟩ := ih
      obtain ⟨s, hs⟩ := haj
      refine ⟨(j, a.2 * s) :: M, by rw [List.map_cons, hM], ?_⟩
      have hrot : rot a = C * rot (zl j, a.2 * s) * Cᴴ := by
        obtain ⟨p, t⟩ := a
        rw [rot_eq, rot_eq, mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.smul_mul, mul_one, h1, hs, smul_smul]
        congr 2
        simp only [Units.val_mul, Int.cast_mul]
        linear_combination (-(((t : ℤ) : ℂ) * Real.sin (Real.pi / 8) * I)) * sign_sq s
      rw [List.map_cons, List.prod_cons, hprod, hrot, List.map_cons, List.prod_cons]
      calc C * rot (zl j, a.2 * s) * Cᴴ * (C * (M.map fun x => rot (zl x.1, x.2)).prod * Cᴴ)
          = C * rot (zl j, a.2 * s) * (Cᴴ * C) * (M.map fun x => rot (zl x.1, x.2)).prod * Cᴴ := by
            noncomm_ring
        _ = _ := by rw [h2]; noncomm_ring
  obtain ⟨M, hM, hprod⟩ := hprod
  obtain ⟨K, hK, hMK, -⟩ := prod_rot_zl M (hM ▸ hJ)
  refine ⟨C, K * Cᴴ, (M.map Prod.fst).toFinset, hC,
    isClifford_mul hK (isClifford_conjTranspose hC), ?_, ?_⟩
  · rw [hM, List.toFinset_card_of_nodup hJ, hCJ.length_eq]
  · rw [hprod, hMK]
    noncomm_ring

theorem wordUnitary_append (w : Word n) (L : List (Label n × ℤˣ)) :
    wordUnitary (w ++ [L]) = wordUnitary w * (L.map rot).prod := by
  simp [wordUnitary]

/-- A word of layers has a circuit with as many gates `T` as rotations. -/
theorem tCircuit_word (w : Word n) (hw : ∀ L ∈ w, IsLayer L) :
    TCircuit w.flatten.length (wordUnitary w) := by
  induction w using List.reverseRecOn with
  | nil => simpa [wordUnitary] using TCircuit.clifford (isClifford_one (n := n))
  | append_singleton w L ih =>
    obtain ⟨C, K, S, hC, hK, hS, hL⟩ := layer_eq L (hw L (by simp))
    have h := tCircuit_mul
      (tCircuit_layer S (tCircuit_mul (ih fun M hM => hw M (by simp [hM])) hC)) hK
    rw [wordUnitary_append, hL, List.flatten_append, List.length_append, List.flatten_singleton,
      ← hS, ← mul_assoc, ← mul_assoc]
    exact h

/-- A word of layers has a circuit with as many layers of gates `T` as layers. -/
theorem tDepthCircuit_word (w : Word n) (hw : ∀ L ∈ w, IsLayer L) :
    TDepthCircuit w.length (wordUnitary w) := by
  induction w using List.reverseRecOn with
  | nil => simpa [wordUnitary] using TDepthCircuit.clifford (isClifford_one (n := n))
  | append_singleton w L ih =>
    obtain ⟨C, K, S, hC, hK, hS, hL⟩ := layer_eq L (hw L (by simp))
    have h := TDepthCircuit.layer S (tDepthCircuit_mul (ih fun M hM => hw M (by simp [hM])) hC) hK
    rw [wordUnitary_append, hL, List.length_append, List.length_singleton, ← mul_assoc,
      ← mul_assoc]
    exact h

end PauliLayers

import StabRankGalois.Upper

set_option autoImplicit false

/-!
# Examples and checks of the definitions

Basis states, `|+⟩^{⊗ m}`, `|0⟩ + i |1⟩` and the Bell pair are stabilizer states, the T state is
not; every vector obtained from a basis state by Hadamard, phase and CNOT gates is a stabilizer
state; the infimum in the definition of the stabilizer rank is attained.
-/

namespace StabRankGalois

open Matrix Complex

variable {m : ℕ}

/-- The state of the computational basis. -/
noncomputable def basisState (a : Bits m) : Bits m → ℂ := fun x => if x = a then 1 else 0

theorem isStabilizer_basisState (a : Bits m) : IsStabilizer (basisState a) := by
  convert isStabilizer_explicit' (⊥ : Submodule (ZMod 2) (Bits m)) a 0 0 using 1
  funext x
  have : x + a = 0 ↔ x = a := by
    constructor
    · intro h
      rw [← add_add_self_bits x a, h, zero_add]
    · rintro rfl
      exact add_self_bits x
  simp [basisState, explicit, phase, ipow_zero, sgn_zero, this]

/-- `|+⟩^{⊗ m}`, not normalized. -/
theorem isStabilizer_plus : IsStabilizer (fun _ : Bits m => (1 : ℂ)) := by
  convert isStabilizer_explicit' (⊤ : Submodule (ZMod 2) (Bits m)) 0 0 0 using 1
  funext x
  simp [explicit, phase, ipow_zero, sgn_zero]

/-- `|0⟩ + i |1⟩`. -/
theorem isStabilizer_plus_I : IsStabilizer (fun x : Bits 1 => if x 0 = 0 then 1 else I) := by
  convert isStabilizer_explicit' (⊤ : Submodule (ZMod 2) (Bits 1)) 0 1 0 using 1
  funext x
  rcases zmod2_cases (x 0) with h | h <;>
    simp [explicit, phase, ipow_zero, ipow_one, sgn_zero, h]

/-- The Bell pair `|00⟩ + |11⟩`. -/
theorem isStabilizer_bell : IsStabilizer (fun x : Bits 2 => if x 0 = x 1 then (1 : ℂ) else 0) := by
  convert isStabilizer_explicit' (m := 2) (equalBits 0 1) 0 0 0 using 1
  funext x
  simp [explicit, phase, ipow_zero, sgn_zero, mem_equalBits, CharTwo.add_eq_zero]

/-- The T state is not a stabilizer state. -/
theorem not_isStabilizer_magic_one : ¬ IsStabilizer (magic 1) := by
  intro h
  obtain ⟨U, h1, h2⟩ := h.good
  have v0 : magic 1 0 = 1 := by simp [magic]
  have v1 : magic 1 1 = ζ := by simp [magic, ζ]
  obtain ⟨μ, v, hμ, h⟩ := h2 _
    (h1 0 1 (by rw [v0]; exact one_ne_zero) (by rw [v1]; exact ζ_ne_zero))
  have h3 := h 0
  rw [zero_add, zero_add, v0, v1, dotProduct_zero, sgn_zero, mul_one, mul_one] at h3
  have h5 : ζ ^ 4 = -1 := by
    rw [show ζ ^ 4 = (ζ ^ 2) ^ 2 by ring, ζ_sq, I_sq]
  rw [h3, hμ] at h5
  norm_num at h5

/-- Every vector is a combination of finitely many stabilizer states. -/
theorem exists_isCombination (ψ : Bits m → ℂ) : ∃ r, IsCombination ψ r := by
  let e := Fintype.equivFin (Bits m)
  refine ⟨Fintype.card (Bits m), fun j => basisState (e.symm j),
    fun j => isStabilizer_basisState _, fun j => ψ (e.symm j), ?_⟩
  funext x
  rw [Finset.sum_apply, Equiv.sum_comp e.symm (fun y => (ψ y • basisState y) x)]
  simp [basisState]

/-- The infimum in the definition of the stabilizer rank is attained. -/
theorem isCombination_stabRank (ψ : Bits m → ℂ) : IsCombination ψ (stabRank ψ) :=
  Nat.sInf_mem (exists_isCombination ψ)

/-- The stabilizer rank of a stabilizer state is one. -/
theorem stabRank_eq_one {ψ : Bits m → ℂ} (h : IsStabilizer ψ) : stabRank ψ = 1 := by
  refine le_antisymm (Nat.sInf_le ⟨fun _ => ψ, fun _ => h, fun _ => 1, by simp⟩) ?_
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  obtain ⟨φ, -, c, hc⟩ := h0 ▸ isCombination_stabRank ψ
  exact h.1 (by simpa using hc)

/-! ## Clifford gates -/

/-- The Hadamard gate on the qubit `j`, without the factor `1 / √2`. -/
noncomputable def hadamard (j : Fin m) (ψ : Bits m → ℂ) : Bits m → ℂ :=
  fun x => ψ (Function.update x j 0) + sgn (x j) * ψ (Function.update x j 1)

/-- The phase gate on the qubit `j`. -/
noncomputable def phaseGate (j : Fin m) (ψ : Bits m → ℂ) : Bits m → ℂ :=
  fun x => ipow (x j) * ψ x

/-- The CNOT gate with control `j` and target `k`. -/
noncomputable def cnot (j k : Fin m) (ψ : Bits m → ℂ) : Bits m → ℂ :=
  fun x => ψ (x + Pi.single k (x j))

lemma pauli_apply (u v : Bits m) (ψ : Bits m → ℂ) (x : Bits m) :
    pauli u v ψ x = sgn (v ⬝ᵥ x) * ψ (x + u) := rfl

lemma single_dot (j : Fin m) (a : ZMod 2) (x : Bits m) : Pi.single j a ⬝ᵥ x = a * x j :=
  single_dotProduct ..

/-- A map of states which permutes the Pauli operators, up to nonzero factors, by an injective
linear map preserves stabilizer states. -/
lemma IsStabilizer.map {ψ : Bits m → ℂ} (h : IsStabilizer ψ)
    (G : (Bits m → ℂ) → Bits m → ℂ) (hG : ∀ (c : ℂ) φ, G (c • φ) = c • G φ) (hne : G ψ ≠ 0)
    (σ : (Bits m × Bits m) →ₗ[ZMod 2] Bits m × Bits m) (hσ : Function.Injective σ)
    (hp : ∀ p, ∃ c : ℂ, pauli (σ p).1 (σ p).2 (G ψ) = c • G (pauli p.1 p.2 ψ)) :
    IsStabilizer (G ψ) := by
  obtain ⟨-, L, hL, hμ⟩ := h
  refine ⟨hne, L.map σ, ?_, ?_⟩
  · exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective σ hσ L)).symm.trans hL
  · rintro _ ⟨p, hpL, rfl⟩
    obtain ⟨μ, h1⟩ := hμ p hpL
    obtain ⟨c, h2⟩ := hp p
    exact ⟨c * μ, by rw [h2, h1, hG, smul_smul]⟩

/-- `x ↦ x + e_k (x j)` as a linear map. -/
noncomputable def shear (j k : Fin m) : Bits m →ₗ[ZMod 2] Bits m :=
  LinearMap.id + LinearMap.single (ZMod 2) (fun _ => ZMod 2) k ∘ₗ LinearMap.proj j

lemma shear_apply (j k : Fin m) (x : Bits m) : shear j k x = x + Pi.single k (x j) := rfl

lemma shear_shear {j k : Fin m} (h : j ≠ k) (x : Bits m) : shear j k (shear j k x) = x := by
  rw [shear_apply, shear_apply, Pi.add_apply, Pi.single_eq_of_ne h, add_zero, add_add_self_bits]

lemma shear_dot (j k : Fin m) (v x : Bits m) : shear k j v ⬝ᵥ x = v ⬝ᵥ shear j k x := by
  rw [shear_apply, shear_apply, add_dotProduct, dotProduct_add, single_dot,
    dotProduct_comm v (Pi.single _ _), single_dot, mul_comm]

theorem IsStabilizer.cnot {ψ : Bits m → ℂ} (h : IsStabilizer ψ) {j k : Fin m} (hjk : j ≠ k) :
    IsStabilizer (cnot j k ψ) := by
  have hinj : ∀ {a b : Fin m}, a ≠ b → Function.Injective (shear a b) := fun hab =>
    Function.LeftInverse.injective (g := shear _ _) (shear_shear hab)
  refine h.map (StabRankGalois.cnot j k) (fun _ _ => rfl) ?_
    (LinearMap.prodMap (shear j k) (shear k j))
    (Function.Injective.prodMap (hinj hjk) (hinj hjk.symm)) ?_
  · obtain ⟨z, hz⟩ := Function.ne_iff.mp h.1
    refine Function.ne_iff.mpr ⟨shear j k z, ?_⟩
    change ψ (shear j k (shear j k z)) ≠ 0
    rw [shear_shear hjk]
    exact hz
  · rintro ⟨u, v⟩
    refine ⟨1, ?_⟩
    rw [one_smul]
    funext x
    change sgn (shear k j v ⬝ᵥ x) * ψ (shear j k (x + shear j k u))
      = sgn (v ⬝ᵥ shear j k x) * ψ (shear j k x + u)
    rw [shear_dot, map_add, shear_shear hjk]

theorem IsStabilizer.phaseGate {ψ : Bits m → ℂ} (h : IsStabilizer ψ) (j : Fin m) :
    IsStabilizer (phaseGate j ψ) := by
  refine h.map (StabRankGalois.phaseGate j) ?_ ?_
    { toFun := fun p => (p.1, p.2 + Pi.single j (p.1 j))
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.single_add, Prod.mk_add_mk]
        rw [add_add_add_comm]
      map_smul' := fun a p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.single_smul', smul_add,
          RingHom.id_apply, Prod.smul_mk] } ?_ ?_
  · intro c φ
    funext x
    simp only [StabRankGalois.phaseGate, Pi.smul_apply, smul_eq_mul]
    ring
  · obtain ⟨z, hz⟩ := Function.ne_iff.mp h.1
    exact Function.ne_iff.mpr ⟨z, mul_ne_zero (ipow_ne_zero _) hz⟩
  · rintro ⟨u, v⟩ ⟨u', v'⟩ e
    have e1 : u = u' := congrArg Prod.fst e
    have e2 : v + Pi.single j (u j) = v' + Pi.single j (u' j) := congrArg Prod.snd e
    rw [e1] at e2
    exact Prod.ext e1 (add_right_cancel e2)
  · rintro ⟨u, v⟩
    refine ⟨ipow (u j), ?_⟩
    funext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, pauli_apply, StabRankGalois.phaseGate,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rw [add_dotProduct, single_dot, sgn_add, ipow_add, mul_comm (u j)]
    linear_combination (ipow (u j) * ipow (x j) * sgn (v ⬝ᵥ x) * ψ (x + u)) * sgn_sq (x j * u j)

lemma hadamard_eq (j : Fin m) (ψ : Bits m → ℂ) (x : Bits m) (a : ZMod 2) :
    hadamard j ψ x = sgn (x j * a) * ψ (Function.update x j a)
      + sgn (x j * (a + 1)) * ψ (Function.update x j (a + 1)) := by
  rcases zmod2_cases a with rfl | rfl
  · simp [hadamard, sgn_zero]
  · simp [hadamard, sgn_zero, one_add_one2, add_comm]

theorem IsStabilizer.hadamard {ψ : Bits m → ℂ} (h : IsStabilizer ψ) (j : Fin m) :
    IsStabilizer (hadamard j ψ) := by
  refine h.map (StabRankGalois.hadamard j) ?_ ?_
    { toFun := fun p => (p.1 + Pi.single j (p.1 j + p.2 j), p.2 + Pi.single j (p.1 j + p.2 j))
      map_add' := fun p q => by
        have : Pi.single j ((p + q).1 j + (p + q).2 j)
            = (Pi.single j (p.1 j + p.2 j) + Pi.single j (q.1 j + q.2 j) : Bits m) := by
          rw [← Pi.single_add]
          congr 1
          exact add_add_add_comm _ _ _ _
        rw [this, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_add_add_comm,
          add_add_add_comm p.2]
      map_smul' := fun a p => by
        have : Pi.single j ((a • p).1 j + (a • p).2 j)
            = (a • Pi.single j (p.1 j + p.2 j) : Bits m) := by
          rw [← Pi.single_smul', smul_add]
          rfl
        rw [this, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk, smul_add,
          smul_add] } ?_ ?_
  · intro c φ
    funext x
    simp only [StabRankGalois.hadamard, Pi.smul_apply, smul_eq_mul]
    ring
  · intro h0
    apply h.1
    funext z
    have e1 := congrFun h0 (Function.update z j 0)
    have e2 := congrFun h0 (Function.update z j 1)
    simp only [StabRankGalois.hadamard, Function.update_idem, Function.update_self, sgn_zero,
      sgn_one, Pi.zero_apply] at e1 e2
    rcases zmod2_cases (z j) with hz | hz
    · have : Function.update z j 0 = z := by rw [← hz, Function.update_eq_self]
      rw [this] at e1 e2
      rw [Pi.zero_apply]
      linear_combination (e1 + e2) / 2
    · have : Function.update z j 1 = z := by rw [← hz, Function.update_eq_self]
      rw [this] at e1 e2
      rw [Pi.zero_apply]
      linear_combination (e1 - e2) / 2
  · rintro ⟨u, v⟩ ⟨u', v'⟩ e
    have e1 : u + Pi.single j (u j + v j) = u' + Pi.single j (u' j + v' j) := congrArg Prod.fst e
    have e2 : v + Pi.single j (u j + v j) = v' + Pi.single j (u' j + v' j) := congrArg Prod.snd e
    have f1 := congrFun e1 j
    have f2 := congrFun e2 j
    simp only [Pi.add_apply, Pi.single_eq_same] at f1 f2
    have f3 : u j + v j = u' j + v' j := by
      linear_combination f1 + f2 - CharTwo.add_self_eq_zero (u j + v j)
        + CharTwo.add_self_eq_zero (u' j + v' j)
    rw [f3] at e1 e2
    exact Prod.ext (add_right_cancel e1) (add_right_cancel e2)
  · rintro ⟨u, v⟩
    refine ⟨sgn (u j * v j), ?_⟩
    funext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    rw [pauli_apply]
    have hup : ∀ b, Function.update (x + (u + Pi.single j (u j + v j))) j (u j + b)
        = Function.update x j b + u := by
      intro b
      funext i
      by_cases hi : i = j
      · subst hi
        simp [add_comm]
      · simp [hi]
    have hdot : ∀ b, v ⬝ᵥ Function.update x j b = v ⬝ᵥ x + v j * (x j + b) := by
      intro b
      have : Function.update x j b = x + Pi.single j (x j + b) := by
        funext i
        by_cases hi : i = j
        · subst hi
          simp [← add_assoc, CharTwo.add_self_eq_zero]
        · simp [hi]
      rw [this, dotProduct_add, dotProduct_comm v (Pi.single _ _), single_dot, mul_comm]
    have h0 := hup 0
    rw [add_zero] at h0
    rw [hadamard_eq j ψ _ (u j), h0, hup 1, hadamard_eq j (pauli u v ψ) x 0]
    rw [pauli_apply, pauli_apply]
    rw [zero_add, hdot, hdot, add_dotProduct, single_dot]
    have hc : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
    have hx : (x + (u + Pi.single j (u j + v j)) : Bits m) j = x j + v j := by
      simp only [Pi.add_apply, Pi.single_eq_same]
      linear_combination hc (u j)
    rw [hx]
    have s0 : sgn (v ⬝ᵥ x + (u j + v j) * x j) * sgn ((x j + v j) * u j)
        = sgn (u j * v j) * (sgn (x j * 0) * sgn (v ⬝ᵥ x + v j * (x j + 0))) := by
      rw [← sgn_add, ← sgn_add, ← sgn_add]
      congr 1
      linear_combination hc (u j * x j)
    have s1 : sgn (v ⬝ᵥ x + (u j + v j) * x j) * sgn ((x j + v j) * (u j + 1))
        = sgn (u j * v j) * (sgn (x j * 1) * sgn (v ⬝ᵥ x + v j * (x j + 1))) := by
      rw [← sgn_add, ← sgn_add, ← sgn_add]
      congr 1
      linear_combination hc (u j * x j)
    linear_combination s0 * ψ (Function.update x j 0 + u) + s1 * ψ (Function.update x j 1 + u)

/-- The vectors obtained from basis states by Clifford gates and nonzero factors. -/
inductive CliffordOrbit : (Bits m → ℂ) → Prop
  | basis (a : Bits m) : CliffordOrbit (basisState a)
  | smul {ψ : Bits m → ℂ} (c : ℂ) (hc : c ≠ 0) : CliffordOrbit ψ → CliffordOrbit (c • ψ)
  | hadamard {ψ : Bits m → ℂ} (j : Fin m) : CliffordOrbit ψ → CliffordOrbit (hadamard j ψ)
  | phaseGate {ψ : Bits m → ℂ} (j : Fin m) : CliffordOrbit ψ → CliffordOrbit (phaseGate j ψ)
  | cnot {ψ : Bits m → ℂ} (j k : Fin m) (hjk : j ≠ k) :
      CliffordOrbit ψ → CliffordOrbit (cnot j k ψ)

/-- Clifford circuits applied to basis states give stabilizer states. -/
theorem CliffordOrbit.isStabilizer {ψ : Bits m → ℂ} (h : CliffordOrbit ψ) : IsStabilizer ψ := by
  induction h with
  | basis a => exact isStabilizer_basisState a
  | @smul ψ c hc _ ih =>
    obtain ⟨hne, L, hL, hp⟩ := ih
    refine ⟨smul_ne_zero hc hne, L, hL, fun p hpL => ?_⟩
    obtain ⟨μ, hμ⟩ := hp p hpL
    refine ⟨μ, ?_⟩
    rw [smul_comm, ← hμ]
    funext x
    simp only [pauli, Pi.smul_apply, smul_eq_mul]
    ring
  | hadamard j _ ih => exact ih.hadamard j
  | phaseGate j _ ih => exact ih.phaseGate j
  | cnot j k hjk _ ih => exact ih.cnot hjk

end StabRankGalois

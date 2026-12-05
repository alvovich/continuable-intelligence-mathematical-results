import StabRankGalois.Explicit

set_option autoImplicit false

/-!
# Support and phases of a stabilizer state

A stabilizer state is supported on one coset of a subspace `U`, and the translation by `u ∈ U`
multiplies its amplitudes by a fourth root of unity times a character.
-/

namespace StabRankGalois

open Matrix Complex

variable {m : ℕ}

/-- The properties used in the lower bounds. The zero vector has them as well. -/
def Good (f : Bits m → ℂ) : Prop :=
  ∃ U : Submodule (ZMod 2) (Bits m),
    (∀ x y, f x ≠ 0 → f y ≠ 0 → x + y ∈ U) ∧
    ∀ u ∈ U, ∃ (μ : ℂ) (v : Bits m), μ ^ 4 = 1 ∧ ∀ x, f (x + u) = μ * sgn (v ⬝ᵥ x) * f x

lemma good_zero : Good (0 : Bits m → ℂ) :=
  ⟨⊤, fun _ _ _ _ => trivial, fun _ _ => ⟨1, 0, by simp, fun x => by simp⟩⟩

lemma Good.smul {f : Bits m → ℂ} (hf : Good f) (c : ℂ) : Good (c • f) := by
  obtain ⟨U, h1, h2⟩ := hf
  refine ⟨U, fun x y hx hy => h1 x y ?_ ?_, fun u hu => ?_⟩
  · exact right_ne_zero_of_mul hx
  · exact right_ne_zero_of_mul hy
  · obtain ⟨μ, v, hμ, h⟩ := h2 u hu
    refine ⟨μ, v, hμ, fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, h x]
    ring

/-- **Stabilizer states have an affine support and multiplicative phases.** -/
theorem IsStabilizer.good {f : Bits m → ℂ} (hf : IsStabilizer f) : Good f := by
  obtain ⟨hne, L, hL, hp⟩ := hf
  obtain ⟨z, hz⟩ : ∃ z, f z ≠ 0 := Function.ne_iff.mp hne
  -- the action of an element of `L`
  have act : ∀ p ∈ L, ∃ μ : ℂ, ∀ x, f (x + p.1) = μ * sgn (p.2 ⬝ᵥ x) * f x := by
    intro p hpL
    obtain ⟨μ, hμ⟩ := hp p hpL
    refine ⟨μ, fun x => ?_⟩
    have h := congrFun hμ x
    simp only [Pi.smul_apply, smul_eq_mul] at h
    change sgn (p.2 ⬝ᵥ x) * f (x + p.1) = μ * f x at h
    linear_combination sgn (p.2 ⬝ᵥ x) * h - f (x + p.1) * sgn_sq (p.2 ⬝ᵥ x)
  have act_ne : ∀ p ∈ L, ∀ x, f x ≠ 0 → f (x + p.1) ≠ 0 := by
    intro p hpL x hx h0
    obtain ⟨μ, hμ⟩ := act p hpL
    have h1 := hμ (x + p.1)
    rw [add_add_self_bits, h0, mul_zero] at h1
    exact hx h1
  let U : Submodule (ZMod 2) (Bits m) := L.map (LinearMap.fst _ _ _)
  let N : Submodule (ZMod 2) (Bits m) := L.comap (LinearMap.inr (ZMod 2) (Bits m) (Bits m))
  have hN : ∀ n ∈ N, ∀ x y, f x ≠ 0 → f y ≠ 0 → n ⬝ᵥ (x + y) = 0 := by
    intro n hn x y hx hy
    obtain ⟨μ, hμ⟩ := act (0, n) hn
    have h1 := hμ x
    have h2 := hμ y
    simp only [add_zero] at h1 h2
    have e1 : μ * sgn (n ⬝ᵥ x) = 1 := by
      apply mul_right_cancel₀ hx; rw [one_mul]; exact h1.symm
    have e2 : μ * sgn (n ⬝ᵥ y) = 1 := by
      apply mul_right_cancel₀ hy; rw [one_mul]; exact h2.symm
    have hμ0 : μ ≠ 0 := left_ne_zero_of_mul_eq_one e1
    have e3 : sgn (n ⬝ᵥ x) = sgn (n ⬝ᵥ y) := mul_left_cancel₀ hμ0 (e1.trans e2.symm)
    rw [dotProduct_add, sgn_inj e3]
    exact CharTwo.add_self_eq_zero _
  have hle : U ≤ perp N := by
    rintro _ ⟨p, hpL, rfl⟩
    rw [mem_perp]
    intro n hn
    have h := hN n hn z (z + p.1) hz (act_ne p hpL z hz)
    rwa [← add_assoc, add_self_bits, zero_add] at h
  have hdim : Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) N = m := by
    let g : L →ₗ[ZMod 2] Bits m := (LinearMap.fst _ _ _).domRestrict L
    have h1 := g.finrank_range_add_finrank_ker
    have h2 : LinearMap.range g = U := LinearMap.range_domRestrict ..
    have h3 : Module.finrank (ZMod 2) (LinearMap.ker g) = Module.finrank (ZMod 2) N := by
      refine LinearEquiv.finrank_eq
        { toFun := fun p => ⟨p.1.1.2, ?_⟩
          invFun := fun n => ⟨⟨(0, n.1), n.2⟩, rfl⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := ?_
          right_inv := fun _ => rfl }
      · have h0 : p.1.1.1 = 0 := p.2
        have : ((0 : Bits m), p.1.1.2) = p.1.1 := Prod.ext h0.symm rfl
        change ((0 : Bits m), p.1.1.2) ∈ L
        rw [this]
        exact p.1.2
      · intro p
        have h0 : p.1.1.1 = 0 := p.2
        exact Subtype.ext (Subtype.ext (Prod.ext h0.symm rfl))
    rw [h2, h3, hL] at h1
    exact h1
  have hU : U = perp N := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have := finrank_perp N
    omega
  refine ⟨U, fun x y hx hy => ?_, ?_⟩
  · rw [hU, mem_perp]
    exact fun n hn => hN n hn x y hx hy
  · rintro _ ⟨p, hpL, rfl⟩
    obtain ⟨μ, hμ⟩ := act p hpL
    refine ⟨μ, p.2, ?_, hμ⟩
    have h1 := hμ (z + p.1)
    rw [add_add_self_bits, hμ z, dotProduct_add, sgn_add] at h1
    have h2 : μ ^ 2 * sgn (p.2 ⬝ᵥ p.1) = 1 := by
      apply mul_right_cancel₀ hz
      linear_combination (norm := skip) -h1
      have := sgn_sq (p.2 ⬝ᵥ z)
      linear_combination (-(μ ^ 2 * sgn (p.2 ⬝ᵥ p.1) * f z)) * this
    calc μ ^ 4 = (μ ^ 2 * sgn (p.2 ⬝ᵥ p.1)) ^ 2 := by
          rw [mul_pow, sgn_sq]; ring
      _ = 1 := by rw [h2, one_pow]

/-- Amplitudes on two parallel edges have equal ratios up to a sign. -/
lemma Good.edge {f : Bits m → ℂ} (hf : Good f) {x u : Bits m} (hx : f x ≠ 0) (hu : f (x + u) ≠ 0)
    (y : Bits m) : f (y + u) * f x = f (x + u) * f y ∨ f (y + u) * f x = -(f (x + u) * f y) := by
  obtain ⟨U, h1, h2⟩ := hf
  have hmem : u ∈ U := by
    have h := h1 x (x + u) hx hu
    rwa [← add_assoc, add_self_bits, zero_add] at h
  obtain ⟨μ, v, -, h⟩ := h2 u hmem
  rw [h x, h y]
  rcases sgn_eq (v ⬝ᵥ x) with e1 | e1 <;> rcases sgn_eq (v ⬝ᵥ y) with e2 | e2 <;>
    rw [e1, e2] <;> [left; right; right; left] <;> ring

end StabRankGalois

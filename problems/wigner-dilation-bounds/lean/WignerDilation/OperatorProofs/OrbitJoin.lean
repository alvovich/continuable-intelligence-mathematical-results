import WignerDilation.OperatorProofs.ContourCycles

namespace WignerDilation.OperatorProofs

open Equiv

variable {D : Type*} [DecidableEq D] [Finite D]

omit [DecidableEq D] [Finite D] in
private theorem step_sameCycle (p : Perm D) (w : D) : p.SameCycle w (p w) :=
  ⟨1, by simp⟩

private theorem swap_mul_joins_separate_cycles (p : Perm D) {x y : D} (hne : ¬p.SameCycle x y) :
    (swap x y * p).SameCycle x y := by
  let q := swap x y * p
  change q.SameCycle x y
  by_contra hsep
  have hp (n : ℕ) : q.SameCycle x ((p ^ n) x) := by
    induction n with
    | zero => simp [Perm.SameCycle.refl]
    | succ n ih =>
      let z := (p ^ n) x
      have hx : p.SameCycle x z := ⟨(n : ℤ), by simp [z]⟩
      have hy : p z ≠ y := fun h ↦ hne (h ▸ hx.trans (step_sameCycle p z))
      by_cases hz : p z = x
      · have hh : q z = y := by simp [q, Perm.mul_apply, hz]
        exact (hsep (ih.trans (hh ▸ step_sameCycle q z))).elim
      · have hh : q z = p z := by
          change swap x y (p z) = p z
          exact swap_apply_of_ne_of_ne hz hy
        rw [pow_succ', Perm.mul_apply]
        exact ih.trans (hh ▸ step_sameCycle q z)
  let z := p.symm x
  have hz : p.SameCycle x z := ⟨-1, by simp [z, Perm.inv_def]⟩
  obtain ⟨n, _, hz'⟩ := hz.exists_pow_eq'
  have hq : q.SameCycle x z := hz' ▸ hp n
  have hqy : q z = y := by simp [q, z, Perm.mul_apply]
  exact hsep (hq.trans (hqy ▸ step_sameCycle q z))

/-- The joined relation consists of the original rotation cycles and the new connecting pair. -/
def JoinedOrbit (p : Perm D) (x y u v : D) : Prop :=
  Relation.EqvGen (fun a b ↦ p.SameCycle a b ∨ (a = x ∧ b = y)) u v

/-- Composing with one transposition joins exactly the two original cycles. -/
theorem sameCycle_swap_mul_iff_joined (p : Perm D) {x y : D} (hne : ¬p.SameCycle x y)
    (u v : D) : (swap x y * p).SameCycle u v ↔ JoinedOrbit p x y u v := by
  let q := swap x y * p
  have hJ : Equivalence (JoinedOrbit p x y) :=
    ⟨Relation.EqvGen.refl, fun h ↦ Relation.EqvGen.symm _ _ h,
      fun h k ↦ Relation.EqvGen.trans _ _ _ h k⟩
  have hxy : JoinedOrbit p x y x y := Relation.EqvGen.rel _ _ (Or.inr ⟨rfl,rfl⟩)
  have hstep (z : D) : JoinedOrbit p x y (p z) (q z) := by
    change JoinedOrbit p x y (p z) (swap x y (p z))
    by_cases hx : p z = x
    · simpa [hx] using hxy
    · by_cases hy : p z = y
      · simpa [hy] using hJ.symm hxy
      · rw [swap_apply_of_ne_of_ne hx hy]
        exact hJ.refl _
  constructor
  · intro h
    apply equivalence_contains_perm_orbit hJ q (fun z ↦ ?_) h
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (Or.inl (step_sameCycle p z))) (hstep z)
  · intro h
    have hjq : q.SameCycle x y := swap_mul_joins_separate_cycles p hne
    have hqstep (z : D) : q.SameCycle (q z) (p z) := by
      change q.SameCycle (swap x y (p z)) (p z)
      by_cases hx : p z = x
      · simpa [hx] using hjq.symm
      · by_cases hy : p z = y
        · simpa [hy] using hjq
        · rw [swap_apply_of_ne_of_ne hx hy]
    induction h with
    | rel a b hab =>
      rcases hab with hp | ⟨rfl,rfl⟩
      · exact equivalence_contains_perm_orbit (Perm.SameCycle.equivalence q) p
          (fun z ↦ (step_sameCycle q z).trans (hqstep z)) hp
      · exact hjq
    | refl z => exact Perm.SameCycle.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [DecidableEq D] [Finite D] in
private theorem joinedOrbit_le {p : Perm D} {x₁ y₁ x₂ y₂ : D}
    (h : JoinedOrbit p x₂ y₂ x₁ y₁) :
    JoinedOrbit p x₁ y₁ ≤ JoinedOrbit p x₂ y₂ := by
  intro u v hu
  induction hu with
  | rel a b hab =>
    rcases hab with h' | ⟨rfl,rfl⟩
    · exact Relation.EqvGen.rel _ _ (.inl h')
    · exact h
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Right multiplication by a cross-cycle transposition also joins exactly its endpoints. -/
theorem sameCycle_mul_swap_iff_joined (p : Perm D) {x y : D} (hne : ¬p.SameCycle x y)
    (u v : D) : (p * swap x y).SameCycle u v ↔ JoinedOrbit p x y u v := by
  rw [mul_swap_eq_swap_mul]
  have hp : ¬ p.SameCycle (p x) (p y) := fun h ↦
    hne ((step_sameCycle p x).trans (h.trans (step_sameCycle p y).symm))
  rw [sameCycle_swap_mul_iff_joined p hp]
  constructor <;> apply joinedOrbit_le _ _ _
  · exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (.inl (step_sameCycle p x).symm))
      (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ (.inr ⟨rfl,rfl⟩))
        (Relation.EqvGen.rel _ _ (.inl (step_sameCycle p y))))
  · exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (.inl (step_sameCycle p x)))
      (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ (.inr ⟨rfl,rfl⟩))
        (Relation.EqvGen.rel _ _ (.inl (step_sameCycle p y).symm)))

end WignerDilation.OperatorProofs

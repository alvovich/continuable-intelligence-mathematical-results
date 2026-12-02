import WignerDilation.OperatorProofs.ContourDelete

namespace WignerDilation.OperatorProofs

open Equiv

variable {D : Type*} [DecidableEq D]

omit [DecidableEq D] in
theorem equivalence_contains_perm_orbit {R : D → D → Prop} (hR : Equivalence R) (p : Perm D)
    (one : ∀ x, R x (p x)) {x y : D} (h : p.SameCycle x y) : R x y := by
  have pow_closed (q : Perm D) (hq : ∀ z, R z (q z)) (n : ℕ) : R x ((q ^ n) x) := by
    induction n with
    | zero => simpa using hR.refl x
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hR.trans ih (hq _)
  obtain ⟨n, rfl⟩ := h
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_closed p one n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    apply pow_closed p⁻¹ (fun z ↦ ?_) (n + 1)
    have hh := hR.symm (one (p⁻¹ z))
    change R (p (p.symm z)) (p.symm z) at hh
    rwa [p.apply_symm_apply] at hh

/-- Removing one dart preserves the rotation orbits of all remaining darts. -/
theorem skipDart_sameCycle_iff (sigma : Perm D) (z : D) {x y : D}
    (hx : x ≠ z) (hy : y ≠ z) :
    (skipDart sigma z).SameCycle x y ↔ sigma.SameCycle x y := by
  constructor
  · apply equivalence_contains_perm_orbit (Perm.SameCycle.equivalence sigma)
    intro w
    by_cases h : w = z
    · subst w
      rw [skipDart_fixed]
    · by_cases hs : sigma w = z
      · rw [skipDart_predecessor sigma z w hs]
        exact ⟨2, by simp [pow_two, hs]⟩
      · rw [skipDart_of_image_ne _ _ _ h hs]
        exact ⟨1, by simp⟩
  · let loc (w : D) := if w = z then sigma z else w
    let R (u v : D) := (skipDart sigma z).SameCycle (loc u) (loc v)
    have he : Equivalence R :=
      ⟨fun _ ↦ Perm.SameCycle.refl _ _, fun h ↦ Perm.SameCycle.symm h,
        fun h k ↦ Perm.SameCycle.trans h k⟩
    have hstep (w : D) : R w (sigma w) := by
      by_cases hw : w = z
      · subst w
        have hs : loc (sigma z) = sigma z := by simp [loc]
        exact show (skipDart sigma z).SameCycle (loc z) (loc (sigma z)) from by
          rw [hs]
          simpa [loc] using Perm.SameCycle.refl (skipDart sigma z) (sigma z)
      · by_cases hs : sigma w = z
        · change (skipDart sigma z).SameCycle (loc w) (loc (sigma w))
          simp only [loc, if_neg hw, if_pos hs]
          exact ⟨1, by simpa using skipDart_predecessor sigma z w hs⟩
        · change (skipDart sigma z).SameCycle (loc w) (loc (sigma w))
          simp only [loc, if_neg hw, if_neg hs]
          exact ⟨1, by simpa using skipDart_of_image_ne sigma z w hw hs⟩
    intro h
    have hh := equivalence_contains_perm_orbit he sigma hstep h
    simpa [R, loc, hx, hy] using hh

/-- Cutting any finite list of darts retains exactly the old orbit relation on survivors. -/
theorem cutDarts_sameCycle_iff (sigma : Perm D) (removed : List D) {x y : D}
    (hx : x ∉ removed) (hy : y ∉ removed) :
    (cutDarts sigma removed).SameCycle x y ↔ sigma.SameCycle x y := by
  induction removed generalizing sigma with
  | nil => rfl
  | cons a rest ih =>
    have hx' := not_or.mp (fun h ↦ hx (List.mem_cons.mpr h))
    have hy' := not_or.mp (fun h ↦ hy (List.mem_cons.mpr h))
    change (cutDarts (skipDart sigma a) rest).SameCycle x y ↔ _
    exact (ih (skipDart sigma a) hx'.2 hy'.2).trans
      (skipDart_sameCycle_iff sigma a hx'.1 hy'.1)

end WignerDilation.OperatorProofs

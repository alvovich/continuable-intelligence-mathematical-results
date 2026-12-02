import WignerDilation.OperatorProofs.WickPairCount
import WignerDilation.OperatorProofs.CycleAssignments
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace WignerDilation.OperatorProofs

open Equiv SimpleGraph

private theorem contour_involutive {D : Type*} (a : Perm D) (ha : a ^ 2 = 1) (x : D) :
    a (a x) = x := by
  have h := congrArg (fun q : Perm D ↦ q x) ha
  simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using h

/-- A vertex of the ribbon graph is a cycle of the vertex rotation permutation. -/
abbrev RotationVertex {D : Type*} (sigma : Perm D) :=
  Quotient (Perm.SameCycle.setoid sigma)

abbrev rotationVertex {D : Type*} (sigma : Perm D) (x : D) : RotationVertex sigma :=
  Quotient.mk _ x

/-- Forgetting parallel edges and loops retains enough information to choose a spanning tree. -/
def ribbonSimpleGraph {D : Type*} {a sigma : Perm D} (ha : a ^ 2 = 1) :
    SimpleGraph (RotationVertex sigma) where
  Adj v w := v ≠ w ∧ ∃ x, rotationVertex sigma x = v ∧ rotationVertex sigma (a x) = w
  symm := ⟨by
    rintro v w ⟨hne, x, hx, hy⟩
    exact ⟨hne.symm, a x, hy, by rwa [contour_involutive a ha]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem ribbonReachable_of_dart {D : Type*} {a sigma : Perm D} (ha : a ^ 2 = 1) (x : D) :
    (ribbonSimpleGraph (sigma := sigma) ha).Reachable
      (rotationVertex sigma x) (rotationVertex sigma (a x)) := by
  by_cases h : rotationVertex sigma x = rotationVertex sigma (a x)
  · exact h ▸ .rfl
  · exact ⟨.cons ⟨h, x, rfl, rfl⟩ .nil⟩

private theorem rotationVertex_apply {D : Type*} (sigma : Perm D) (x : D) :
    rotationVertex sigma (sigma x) = rotationVertex sigma x :=
  Quotient.sound ((show sigma.SameCycle x (sigma x) from ⟨1, by simp⟩).symm)

private theorem ribbonReachable_step {D : Type*} {a gamma : Perm D} (ha : a ^ 2 = 1) (x : D) :
    (ribbonSimpleGraph (sigma := gamma * a) ha).Reachable
      (rotationVertex (gamma * a) x) (rotationVertex (gamma * a) (gamma x)) := by
  have h := rotationVertex_apply (gamma * a) (a x)
  rw [Perm.mul_apply, contour_involutive a ha] at h
  rw [h]
  exact ribbonReachable_of_dart ha x

/-- A single face makes its ribbon graph connected. -/
theorem ribbonSimpleGraph_connected {D : Type*} [Nonempty D] {a gamma : Perm D}
    (ha : a ^ 2 = 1) (hone : ∀ x y, gamma.SameCycle x y) :
    (ribbonSimpleGraph (sigma := gamma * a) ha).Connected := by
  let sigma := gamma * a
  let G := ribbonSimpleGraph (sigma := sigma) ha
  let v := rotationVertex sigma
  have hstep (x : D) : G.Reachable (v x) (v (gamma x)) := ribbonReachable_step ha x
  have hpow (tau : Perm D) (ht : ∀ x, G.Reachable (v x) (v (tau x))) (x : D) (m : ℕ) :
      G.Reachable (v x) (v ((tau ^ m) x)) := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [pow_succ', Perm.mul_apply]
      exact hm.trans (ht _)
  refine { preconnected := ?_, nonempty := Nonempty.map v inferInstance }
  intro vx vy
  refine Quotient.inductionOn₂ vx vy fun x y ↦ ?_
  change G.Reachable (v x) (v y)
  obtain ⟨m, rfl⟩ := hone x y
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hpow gamma hstep x n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    apply hpow gamma⁻¹ (fun z ↦ ?_) x (n + 1)
    simpa using (hstep (gamma⁻¹ z)).symm

/-- A spanning tree on the actual rotation orbits is available for contour encoding. -/
theorem exists_ribbon_spanningTree {D : Type*} [Nonempty D] {a gamma : Perm D}
    (ha : a ^ 2 = 1) (hone : ∀ x y, gamma.SameCycle x y) :
    ∃ T ≤ ribbonSimpleGraph (sigma := gamma * a) ha, T.IsTree :=
  (ribbonSimpleGraph_connected ha hone).exists_isTree_le

end WignerDilation.OperatorProofs

import WignerDilation.OperatorProofs.CycleChart
import WignerDilation.OperatorProofs.ContourGraph
import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.List.FinRange

namespace WignerDilation.OperatorProofs

open Equiv

variable {D E : Type*}

theorem sameCycle_permCongr_iff (e : D ≃ E) (p : Perm D) (x y : D) :
    (e.permCongr p).SameCycle (e x) (e y) ↔ p.SameCycle x y := by
  constructor <;> rintro ⟨n, hn⟩
  · change (e.permCongrHom p ^ n) (e x) = e y at hn
    rw [← map_zpow e.permCongrHom, permCongrHom_coe, permCongr_apply, e.symm_apply_apply] at hn
    exact ⟨n, e.injective hn⟩
  · refine ⟨n, ?_⟩
    change (e.permCongrHom p ^ n) (e x) = e y
    rw [← map_zpow e.permCongrHom, permCongrHom_coe, permCongr_apply, e.symm_apply_apply, hn]

/-- Relabeling a permutation induces a bijection of its rotation orbits. -/
def rotationVertex_permCongr (e : D ≃ E) (p : Perm D) :
    RotationVertex p ≃ RotationVertex (e.permCongr p) :=
  Quotient.congr e (fun x y ↦ (sameCycle_permCongr_iff e p x y).symm)

theorem isWickPair_permCongr (e : D ≃ E) (p : Perm D) (hp : IsWickPair p) :
    IsWickPair (e.permCongr p) := by
  constructor
  · change (e.permCongrHom p) ^ 2 = 1
    rw [← map_pow, hp.1, map_one]
  · intro x hx
    apply hp.2 (e.symm x)
    apply e.injective
    simpa only [permCongr_apply, e.apply_symm_apply] using hx

theorem formPerm_finRange (n : ℕ) : (List.finRange n).formPerm = finRotate n := by
  apply Perm.ext
  intro x
  have h : x.val < (List.finRange n).length := by simp
  have hx : (List.finRange n)[x.val] = x := by
    apply Fin.ext
    simp
  have hn := List.nodup_finRange n
  rw [← hx, List.formPerm_apply_getElem _ hn]
  apply Fin.ext
  let : NeZero n := x.neZero
  simp [finRotate_apply, Fin.add_def]

end WignerDilation.OperatorProofs

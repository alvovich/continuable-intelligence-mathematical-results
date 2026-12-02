import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Function.Iterate
import Lean.Elab.Tactic.Omega

namespace VicinalCapacity

open Function
open scoped Function BigOperators

section Witnesses

variable {d n : ℕ}

abbrev Index (d : ℕ) := Fin d

def Reaches (next : Index d → Index d) (x y : Index d) : Prop :=
  ∃ k : ℕ, next^[k] x = y

def Cyclic (next : Index d → Index d) (x : Index d) : Prop :=
  ∃ k : ℕ, 0 < k ∧ next^[k] x = x

def Representative (next : Index d → Index d) (x : Index d) : Prop :=
  Cyclic next x ∧ next x ≠ x ∧ ∀ y, Reaches next x y → x ≤ y

theorem reaches_refl (next : Index d → Index d) (x : Index d) :
    Reaches next x x := ⟨0, rfl⟩

theorem reaches_step (next : Index d → Index d) (x : Index d) :
    Reaches next x (next x) := ⟨1, iterate_one next ▸ rfl⟩

theorem reaches_trans {next : Index d → Index d} {x y z : Index d}
    (hxy : Reaches next x y) (hyz : Reaches next y z) : Reaches next x z := by
  obtain ⟨j, rfl⟩ := hxy
  obtain ⟨k, hk⟩ := hyz
  exact ⟨k + j, by rwa [iterate_add_apply]⟩

theorem cyclic_reachable {next : Index d → Index d} {x y : Index d}
    (hx : Cyclic next x) (hxy : Reaches next x y) : Cyclic next y := by
  obtain ⟨k, hk, hx⟩ := hx
  obtain ⟨j, rfl⟩ := hxy
  refine ⟨k, hk, ?_⟩
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, hx]

theorem reaches_of_cyclic {next : Index d → Index d} {x y : Index d}
    (hx : Cyclic next x) (hxy : Reaches next x y) : Reaches next y x := by
  obtain ⟨k, hk, hx⟩ := hx
  obtain ⟨j, rfl⟩ := hxy
  have hcycle (m : ℕ) : next^[m * k] x = x := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, iterate_add_apply, hx, ih]
  refine ⟨(j + 1) * k - j, ?_⟩
  rw [← iterate_add_apply, Nat.sub_add_cancel ?_, hcycle]
  calc
    j ≤ j + 1 := Nat.le_succ _
    _ = (j + 1) * 1 := (Nat.mul_one _).symm
    _ ≤ (j + 1) * k := Nat.mul_le_mul_left _ hk

theorem reaches_fixed {next : Index d → Index d} {x y : Index d}
    (hx : next x = x) (hxy : Reaches next x y) : y = x := by
  obtain ⟨j, rfl⟩ := hxy
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply', ih, hx]

theorem reaches_cycle (next : Index d → Index d) (x : Index d) :
    ∃ y, Reaches next x y ∧ Cyclic next y := by
  have hn : ¬Injective (fun j : Fin (d + 1) => next^[j.val] x) := by
    intro h
    have := Fintype.card_le_of_injective _ h
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨i, j, heq, hne⟩ := not_injective_iff.mp hn
  wlog hij : i < j generalizing i j
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) hne.symm
    exact this j i heq.symm hne.symm hji
  refine ⟨next^[i.val] x, ⟨i.val, rfl⟩, j.val - i.val, ?_, ?_⟩
  · exact Nat.sub_pos_of_lt hij
  · rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, ← heq]

theorem reaches_representative {next : Index d → Index d} {x : Index d}
    (hx : Cyclic next x) (hne : next x ≠ x) :
    ∃ y, Reaches next x y ∧ Representative next y := by
  classical
  let orbit := Finset.univ.filter (Reaches next x)
  have hmem (z : Index d) : z ∈ orbit ↔ Reaches next x z := by simp [orbit]
  have horbit : orbit.Nonempty := ⟨x, (hmem _).mpr (reaches_refl _ _)⟩
  let y := orbit.min' horbit
  have hxy := (hmem y).mp (Finset.min'_mem orbit horbit)
  refine ⟨y, hxy, cyclic_reachable hx hxy, ?_, ?_⟩
  · intro hfix
    have hyx := reaches_of_cyclic hx hxy
    have h := reaches_fixed hfix hyx
    exact hne (by simpa only [h] using hfix)
  · intro z hyz
    exact Finset.min'_le _ _ ((hmem _).mpr (reaches_trans hxy hyz))

theorem representative_unique {next : Index d → Index d} {x y : Index d}
    (hx : Representative next x) (hy : Representative next y) (hxy : Reaches next x y) :
    x = y :=
  le_antisymm (hx.2.2 y hxy) (hy.2.2 x (reaches_of_cyclic hx.1 hxy))

abbrev Rep (next : Index d → Index d) := {x : Index d // Representative next x}

noncomputable instance repFintype (next : Index d → Index d) : Fintype (Rep next) :=
  Fintype.ofFinite _

theorem representative_count (next : Index d → Index d) :
    Fintype.card (Rep next) ≤ d / 2 := by
  let place (p : Rep next × Bool) : Index d := if p.2 then next p.1.1 else p.1.1
  have hreach (p : Rep next × Bool) : Reaches next p.1.1 (place p) := by
    rcases p with ⟨p, b⟩
    cases b
    · exact reaches_refl _ _
    · exact reaches_step _ _
  have hplace : Injective place := by
    intro p q hpq
    have hpr := hreach p
    have hqr := hreach q
    rw [hpq] at hpr
    have hreps : p.1 = q.1 := Subtype.ext
      (representative_unique p.1.2 q.1.2
        (reaches_trans hpr (reaches_of_cyclic q.1.2.1 hqr)))
    rcases p with ⟨p, b⟩
    rcases q with ⟨q, c⟩
    change p = q at hreps
    subst q
    cases b <;> cases c
    · rfl
    · exact False.elim (p.2.2.1 hpq.symm)
    · exact False.elim (p.2.2.1 hpq)
    · rfl
  have h := Fintype.card_le_of_injective _ hplace
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  omega

theorem solutions_equal_of_reaches {next : Index d → Index d}
    {rules : Index d → Fin (n + 1) → Fin (n + 1)}
    {a b : Index d → Fin (n + 1)} (ha : ∀ i, a i = rules i (a (next i)))
    (hb : ∀ i, b i = rules i (b (next i))) {x y : Index d}
    (hxy : Reaches next x y) (hy : a y = b y) : a x = b x := by
  obtain ⟨j, h⟩ := hxy
  induction j generalizing x with
  | zero =>
    have hxy : x = y := h
    simpa [hxy] using hy
  | succ j ih =>
    have h' : next^[j] (next x) = y := by simpa only [iterate_succ_apply] using h
    rw [ha x, hb x, ih (x := next x) h']

theorem solutions_equal_of_representatives {next : Index d → Index d}
    {rules : Index d → Fin (n + 1) → Fin (n + 1)}
    {u : Index d → Fin (n + 1)} {a b : Index d → Fin (n + 1)}
    (ha : ∀ i, a i = rules i (a (next i))) (hb : ∀ i, b i = rules i (b (next i)))
    (hfixed : ∀ i, next i = i → ∀ v, rules i v = u i)
    (hagree : ∀ p : Rep next, a p = b p) : a = b := by
  funext x
  obtain ⟨y, hxy, hy⟩ := reaches_cycle next x
  apply solutions_equal_of_reaches ha hb hxy
  by_cases hfix : next y = y
  · rw [ha y, hb y, hfixed _ hfix, hfixed _ hfix]
  · obtain ⟨z, hyz, hz⟩ := reaches_representative hy hfix
    exact solutions_equal_of_reaches ha hb hyz (hagree ⟨z, hz⟩)

theorem witness_code_bound {C : Type*} [Fintype C]
    (coordinates : C → (Index d → Fin (n + 1))) (hc : Injective coordinates)
    (next : C → (Index d → Index d))
    (rule : Index d → Index d → Fin (n + 1) → Fin (n + 1))
    (u : Index d → Fin (n + 1)) (hfixed : ∀ i v, rule i i v = u i)
    (tight : ∀ a i, coordinates a i = rule i (next a i) (coordinates a (next a i))) :
    Fintype.card C ≤ d ^ d * (n + 1) ^ (d / 2) := by
  classical
  let encode (a : C) : Σ f : Index d → Index d, Rep f → Fin (n + 1) :=
    ⟨next a, fun p => coordinates a p⟩
  have hi : Injective encode := by
    intro a b hab
    have hn : next a = next b := congrArg Sigma.fst hab
    have hseeds {f g : Index d → Index d} (hfg : f = g)
        (h : HEq (fun p : Rep f => coordinates a p) (fun p : Rep g => coordinates b p)) :
        ∀ p : Rep f, coordinates a p = coordinates b p := by
      subst g
      exact congrFun (eq_of_heq h)
    exact hc (solutions_equal_of_representatives (next := next a)
      (rules := fun i => rule i (next a i))
      (tight a) (by rw [hn]; exact tight b) (fun i hi v => by rw [hi, hfixed])
      (hseeds hn (Sigma.ext_iff.mp hab).2))
  calc
    Fintype.card C ≤ Fintype.card (Σ f : Index d → Index d, Rep f → Fin (n + 1)) :=
      Fintype.card_le_of_injective _ hi
    _ = ∑ f : Index d → Index d, (n + 1) ^ Fintype.card (Rep f) := by
      rw [Fintype.card_sigma]
      simp
    _ ≤ d ^ d * (n + 1) ^ (d / 2) := by
      calc
        _ ≤ ∑ _f : Index d → Index d, (n + 1) ^ (d / 2) := by
          exact Finset.sum_le_sum fun f _ =>
            Nat.pow_le_pow_right (Nat.succ_pos _) (representative_count f)
        _ = _ := by simp

end Witnesses

end VicinalCapacity

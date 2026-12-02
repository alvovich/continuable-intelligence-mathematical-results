import VertexCoverKernel.CliqueCounts
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # The original cyclic matching inside the example's head -/

namespace VertexCoverKernel.SubdividedClique

open Finset

private theorem rotate_ne_self {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    finRotate k i ≠ i := by
  cases k with
  | zero => omega
  | succ n =>
    intro e
    have he := congrArg Fin.val e
    have eq := coe_finRotate i
    simp only [Fin.ext_iff, Fin.val_last] at eq
    change (finRotate (n + 1) i).val = i.val at he
    change (finRotate (n + 1) i).val = (if i.val = n then 0 else i.val + 1) at eq
    split_ifs at eq <;> omega

private theorem rotate_twice_ne_self {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    finRotate k (finRotate k i) ≠ i := by
  cases k with
  | zero => omega
  | succ n =>
    intro e
    have he := congrArg Fin.val e
    have h₁ := coe_finRotate i
    have h₂ := coe_finRotate (finRotate (n + 1) i)
    simp only [Fin.ext_iff, Fin.val_last] at h₁ h₂
    let j := finRotate (n + 1) i
    change (finRotate (n + 1) j).val = i.val at he
    change j.val = (if i.val = n then 0 else i.val + 1) at h₁
    change (finRotate (n + 1) j).val = (if j.val = n then 0 else j.val + 1) at h₂
    split_ifs at h₁ h₂ <;> omega

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every other original vertex is matched to the subdivision of its next cycle edge. -/
theorem subdividedClique_crown (a b : V) (hab : a ≠ b) (hsize : 5 ≤ Fintype.card V) :
    Nonempty (EndpointCrown (graph V) univ (cover a) (cover b) (outside a b) (head a b)) := by
  classical
  let J : Finset V := (univ.erase a).erase b
  have hJ : J.card = Fintype.card V - 2 := by
    dsimp only [J]
    rw [card_erase_of_mem (by simp [hab.symm]), card_erase_of_mem (mem_univ a), card_univ]
    omega
  have Jsize : 3 ≤ Fintype.card J := by rw [Fintype.card_coe, hJ]; omega
  let E := Fintype.equivFin J
  let next (u : J) := E.symm (finRotate (Fintype.card J) (E u))
  have hn (u : J) : u.val ≠ (next u).val := by
    intro e
    have he := congrArg E (Subtype.ext_iff.mpr e)
    change E u = E (E.symm _) at he
    rw [Equiv.apply_symm_apply] at he
    exact rotate_ne_self Jsize (E u) he.symm
  have hnn (u : J) : u.val ≠ (next (next u)).val := by
    intro e
    have he := congrArg E (Subtype.ext_iff.mpr e)
    change E u = E (E.symm (finRotate (Fintype.card J) (E (E.symm _)))) at he
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
    exact rotate_twice_ne_self Jsize (E u) he.symm
  have headRep (u : head a b) : ∃ v : J, Sum.inl v.val = u.val := by
    obtain ⟨u, hu⟩ := u
    cases u with
    | inl v =>
      have hc := (inl_mem_head a b v).mp hu
      exact ⟨⟨v, mem_erase.mpr ⟨hc.2, mem_erase.mpr ⟨hc.1, mem_univ v⟩⟩⟩, rfl⟩
    | inr e => exact False.elim ((inr_mem_head a b e) hu)
  choose h hh using headRep
  let f (u : head a b) : Site V :=
    .inr (pairEdge (h u).val (next (h u)).val (hn (h u)))
  have hf : Function.Injective f := by
    intro u w heq
    have hEq := congrArg Subtype.val (Sum.inr.inj heq)
    let x := h u
    let y := h w
    change (pairEdge x.val (next x).val (hn x)).val =
      (pairEdge y.val (next y).val (hn y)).val at hEq
    simp only [pairEdge] at hEq
    rcases (Sym2.mk_eq_mk_iff (p := (x.val, (next x).val))
      (q := (y.val, (next y).val))).mp hEq with ea | ea
    · have eq : x = y := Subtype.ext (congrArg Prod.fst ea)
      apply Subtype.ext
      exact (hh u).symm.trans ((congrArg (fun z : J => Sum.inl z.val) eq).trans (hh w))
    · have hxy : x = next y := Subtype.ext (congrArg Prod.fst ea)
      have hyx : next x = y := Subtype.ext (congrArg Prod.snd ea)
      exact False.elim (hnn x (congrArg Subtype.val (hxy.trans (congrArg next hyx.symm))))
  have hfm (u : head a b) : f u ∈ outside a b := by
    have hx (j : J) : j.val ≠ a ∧ j.val ≠ b :=
      ⟨(mem_erase.mp (mem_erase.mp j.property).2).1, (mem_erase.mp j.property).1⟩
    apply (inr_mem_outside a b _).mpr
    simp only [pairEdge, Sym2.mem_iff]
    exact ⟨fun q => q.elim (hx (h u)).1.symm (hx (next (h u))).1.symm,
      fun q => q.elim (hx (h u)).2.symm (hx (next (h u))).2.symm⟩
  have hfadj (u : head a b) : (graph V).Adj u.val (f u) := by
    rw [← hh u]
    exact pairEdge_left _ _ _
  have hU : univ \ (cover a ∪ cover b) = outside a b := (outside_eq a b hab).symm
  refine ⟨⟨hU ▸ subset_rfl, head_subset_common a b,
    fun x y hx _ e => outside_adj_in_head a b hx e, ⟨f, hf, hfm, hfadj⟩, ?_⟩⟩
  rw [hU, sdiff_self]
  exact ⟨fun x => False.elim (notMem_empty x.val x.property),
    fun x => False.elim (notMem_empty x.val x.property),
    fun x => False.elim (notMem_empty x.val x.property),
    fun x => False.elim (notMem_empty x.val x.property)⟩

end VertexCoverKernel.SubdividedClique

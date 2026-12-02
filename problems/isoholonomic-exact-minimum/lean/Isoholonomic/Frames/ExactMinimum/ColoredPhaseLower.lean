import Isoholonomic.Frames.ExactMinimum.ResiduePairSums
import Isoholonomic.Frames.ExactMinimum.WeightedPartition

namespace Isoholonomic.ColoredPhaseLower

open scoped BigOperators
open Isoholonomic.SpectralChain Isoholonomic.ResidueChains Isoholonomic.ResiduePairSums
open IsoholonomicPartition

noncomputable section

/-- The ordered kernel sum includes the diagonal and both orientations of each pair. -/
def coloredKernelSum {I G : Type*} [Fintype I] [DecidableEq G]
    (q : I → ℝ) (color : I → G) : ℝ :=
  ∑ i, ∑ j, if color i = color j then pairKernel (q i) (q j) else 0

private theorem symmetric_sum_split {I : Type*} [Fintype I] [LinearOrder I]
    (term : I → I → ℝ) (hsymm : ∀ i j, term i j = term j i) :
    (∑ i, ∑ j, term i j) =
      2 * (∑ i, ∑ j, if i < j then term i j else 0) + ∑ i, term i i := by
  classical
  have hdecomp (i j : I) : term i j =
      (if i < j then term i j else 0) + (if j < i then term i j else 0) +
        (if i = j then term i j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.asymm]
    · simp
    · simp [h, h.ne', h.asymm]
  have hswap : (∑ i, ∑ j, if j < i then term i j else 0) =
      ∑ i, ∑ j, if i < j then term i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => by rw [hsymm j i]))
  calc
    _ = ∑ i, ∑ j, ((if i < j then term i j else 0) +
          (if j < i then term i j else 0) + (if i = j then term i j else 0)) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hdecomp i j))
    _ = _ := by simp_rw [Finset.sum_add_distrib, hswap, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, two_mul]

private theorem coloredKernelSum_eq {m : ℕ} {G : Type*} [DecidableEq G]
    (q : Fin m → ℝ) (hq : Monotone q) (f : Fin m → G) :
    coloredKernelSum q f = 2 * (∑ i, ∑ j,
      if i < j ∧ f i = f j then q i * (1 - q j) else 0) + ∑ i, q i * (1 - q i) := by
  let term := fun i j => if f i = f j then pairKernel (q i) (q j) else 0
  have hsymm (i j : Fin m) : term i j = term j i := by
    simp only [term, pairKernel, min_comm (q i), max_comm (q i), eq_comm (a := f i)]
  have hdiag (i : Fin m) : term i i = q i * (1 - q i) := by
    simp [term, pairKernel]
  have hstrict (i j : Fin m) : (if i < j then term i j else 0) =
      if i < j ∧ f i = f j then q i * (1 - q j) else 0 := by
    by_cases hij : i < j
    · simp [hij, term, pairKernel, min_eq_left (hq hij.le), max_eq_right (hq hij.le)]
    · simp [hij]
  unfold coloredKernelSum
  rw [symmetric_sum_split term hsymm]
  simp_rw [hstrict, hdiag]

private theorem finite_coloring_minimizes {m d : ℕ} (hd : 0 < d)
    (q : Fin m → ℝ) (hq : Monotone q) (hphase : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (f : Fin m → Fin d) :
    (∑ i : Fin m, ∑ j : Fin m,
      if i < j ∧ i.val % d = j.val % d then q i * (1 - q j) else 0) ≤
    ∑ i : Fin m, ∑ j : Fin m, if i < j ∧ f i = f j then q i * (1 - q j) else 0 := by
  let p : ℕ → ℝ
    | 0 => 0
    | k + 1 => if h : k < m then q ⟨k, h⟩ else 1
  let g (k : ℕ) : Fin d := if h : k < m then f ⟨k, h⟩ else roundRobin hd k
  have hq_at (i : Fin m) : p (i.val + 1) = q i := by simp [p, i.isLt]
  have hg_at (i : Fin m) : g i.val = f i := by simp [g, i.isLt]
  have h0 : p 0 = 0 := rfl
  have h1 : p (m + 1) = 1 := by simp [p]
  have hp : ∀ k ≤ m, p k ≤ p (k + 1) := by
    intro k hk
    cases k with
    | zero =>
        by_cases hm : 0 < m
        · simpa [p, hm] using (hphase ⟨0, hm⟩).1
        · simp [p, hm]
    | succ k =>
        have hk' : k < m := by omega
        by_cases hn : k + 1 < m
        · simpa [p, hk', hn] using hq (show (⟨k, hk'⟩ : Fin m) ≤ ⟨k + 1, hn⟩ by
            exact Nat.le_succ k)
        · simpa [p, hk', hn] using (hphase ⟨k, hk'⟩).2
  have h := roundRobin_minimizes_pairCost hd p hp g h0 h1
  rw [roundRobin_pairCost_eq] at h
  unfold sameClassPairCost at h
  simp only [← Fin.sum_univ_eq_sum_range, hq_at, hg_at] at h
  exact h

/-- The round-robin allocation minimizes the within-group symmetric kernel sum. -/
theorem coloredKernelSum_roundRobin_le {m d : ℕ} (hd : 0 < d)
    (q : Fin m → ℝ) (hq : Monotone q) (hphase : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (f : Fin m → Fin d) :
    coloredKernelSum q (fun i => roundRobin hd i.val) ≤ coloredKernelSum q f := by
  rw [coloredKernelSum_eq q hq, coloredKernelSum_eq q hq]
  have h := finite_coloring_minimizes hd q hq hphase f
  simp only [roundRobin, Fin.mk.injEq] at *
  linarith

private theorem pairKernel_comm (x y : ℝ) : pairKernel x y = pairKernel y x := by
  simp only [pairKernel, min_comm x y, max_comm x y]

private theorem symmetricPhaseCost_ofFn_eq_pairs {m : ℕ} (q : Fin m → ℝ) :
    symmetricPhaseCost (List.ofFn q) =
      (∑ i, q i * (1 - q i)) + ∑ i, ∑ j, if i < j then pairKernel (q i) (q j) else 0 := by
  induction m with
  | zero => simp [symmetricPhaseCost]
  | succ m ih =>
    rw [List.ofFn_succ, symmetricPhaseCost, ih]
    rw [← List.ofFn_comp', List.sum_ofFn]
    rw [Fin.sum_univ_succ (fun i => q i * (1 - q i))]
    rw [Fin.sum_univ_succ (fun i => ∑ j, if i < j then pairKernel (q i) (q j) else 0)]
    have hhead : (∑ j : Fin (m + 1), if 0 < j then pairKernel (q 0) (q j) else 0) =
        ∑ j : Fin m, pairKernel (q 0) (q j.succ) := by
      rw [Fin.sum_univ_succ]
      simp only [lt_irrefl, if_false, zero_add, Fin.succ_pos, if_true]
    have hrows : (∑ i : Fin m, ∑ j : Fin (m + 1),
        if i.succ < j then pairKernel (q i.succ) (q j) else 0) =
        ∑ i : Fin m, ∑ j : Fin m, if i < j then pairKernel (q i.succ) (q j.succ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_lt_succ_iff]
    rw [hhead, hrows]
    ring

private theorem two_mul_symmetricPhaseCost (xs : List ℝ) :
    2 * symmetricPhaseCost xs =
      (∑ i : Fin xs.length, xs[i] * (1 - xs[i])) +
        ∑ i : Fin xs.length, ∑ j : Fin xs.length, pairKernel xs[i] xs[j] := by
  let q (i : Fin xs.length) : ℝ := xs[i]
  have hlist : List.ofFn q = xs := List.ofFn_getElem
  have hpairs := symmetric_sum_split (fun i j => pairKernel (q i) (q j))
    (fun i j => pairKernel_comm (q i) (q j))
  simp only [pairKernel, min_self, max_self] at hpairs
  change 2 * symmetricPhaseCost xs =
    (∑ i, q i * (1 - q i)) + ∑ i, ∑ j, pairKernel (q i) (q j)
  have hcost := symmetricPhaseCost_ofFn_eq_pairs q
  rw [hlist] at hcost
  simp only [pairKernel] at hcost ⊢
  linarith

private theorem symmetricPhaseCost_filter_nonzero (xs : List ℝ)
    (hxs : ∀ x ∈ xs, 0 ≤ x) :
    symmetricPhaseCost (xs.filter fun x => x ≠ 0) = symmetricPhaseCost xs := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := hxs x (by simp)
    have htail (y : ℝ) (hy : y ∈ xs) := hxs y (by simp [hy])
    have hi := ih htail
    have hmap : ((xs.filter fun y => y ≠ 0).map (pairKernel x)).sum =
        (xs.map (pairKernel x)).sum := by
      clear hi ih hxs
      induction xs with
      | nil => rfl
      | cons y ys ihys =>
        have htail' (z : ℝ) (hz : z ∈ ys) := htail z (by simp [hz])
        have hy' := ihys htail'
        simp only [decide_not] at hy'
        by_cases hy : y = 0
        · subst y
          simp [pairKernel, min_eq_right hx, hy']
        · simp [hy, hy']
    simp only [decide_not] at hi hmap
    by_cases hz : x = 0
    · subst x
      have hzsum : (xs.map (pairKernel 0)).sum = 0 := by
        have hall : xs.map (pairKernel 0) = xs.map (fun _ => (0 : ℝ)) :=
          List.map_congr_left fun y hy => by simp [pairKernel, min_eq_left (htail y hy)]
        rw [hall]
        simp
      simp [symmetricPhaseCost, hi, hzsum]
    · simp [symmetricPhaseCost, hz, hi, hmap]

private theorem exists_equiv_of_multiset_eq {I J X : Type*}
    [Fintype I] [Fintype J] (f : I → X) (g : J → X)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  classical
  have hcard (x : X) : Fintype.card {i // f i = x} = Fintype.card {j // g j = x} := by
    have hc := congrArg (Multiset.count x) h
    simp only [Multiset.count_map, ← Finset.filter_val] at hc
    simpa only [Fintype.card_subtype, Finset.card, eq_comm (a := x)] using hc
  let fiberEquiv (x : X) := Fintype.equivOfCardEq (hcard x)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨e, ?_⟩
  intro i
  exact (fiberEquiv (f i) ⟨i, rfl⟩).property.symm

private theorem group_phase_multiset {G : Type*} [Fintype G] (group : G → List ℝ) :
    (Finset.univ : Finset (Σ g, Fin (group g).length)).val.map
        (fun x => (group x.1)[x.2]) = ∑ g, (group g : Multiset ℝ) := by
  rw [← Finset.univ_sigma_univ]
  change (Finset.univ.val.sigma fun g : G => (Finset.univ :
    Finset (Fin (group g).length)).val).map (fun x => (group x.1)[x.2]) = _
  rw [Multiset.sigma, Multiset.map_bind]
  simp only [Multiset.map_map, Function.comp_def]
  have hofFn (a : G) : (List.ofFn fun i : Fin (group a).length => (group a)[i]) = group a :=
    List.ofFn_getElem
  simp only [Fin.univ_val_map, hofFn]
  rfl

private theorem coloredKernelSum_equiv {I J G : Type*} [Fintype I] [Fintype J] [DecidableEq G]
    (f : I → ℝ) (g : J → ℝ) (color : J → G) (e : I ≃ J) (he : ∀ i, f i = g (e i)) :
    coloredKernelSum f (color ∘ e) = coloredKernelSum g color := by
  unfold coloredKernelSum
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv e
  intro j
  simp only [Function.comp_apply, he]

private theorem coloredKernelSum_group {G : Type*} [Fintype G] [DecidableEq G]
    (group : G → List ℝ) :
    coloredKernelSum (fun x : Σ g, Fin (group g).length => (group x.1)[x.2]) Sigma.fst =
      ∑ g, ∑ i : Fin (group g).length, ∑ j : Fin (group g).length,
        pairKernel (group g)[i] (group g)[j] := by
  unfold coloredKernelSum
  rw [Fintype.sum_sigma' (fun g i => ∑ j : Σ h, Fin (group h).length,
    if g = j.1 then pairKernel (group g)[i] (group j.1)[j.2] else 0)]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma' (fun h j =>
    if g = h then pairKernel (group g)[i] (group h)[j] else 0)]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hhg
    simp [Ne.symm hhg]
  · simp

/-- The normalized residue cost is a lower bound for any grouping of the same phases.
The grouped lists can be in arbitrary order and can contain zero phases. -/
theorem residue_cost_le_sum_group_cost {m d : ℕ} (hd : 0 < d)
    (q : Fin m → ℝ) (hq : Monotone q) (hphase : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (group : Fin d → List ℝ)
    (hgroup : (List.ofFn q : Multiset ℝ) =
      ∑ g, ((group g).filter fun x => x ≠ 0 : Multiset ℝ)) :
    (∑ r : Fin d, symmetricPhaseCost (chainPhases q r)) ≤
      ∑ g, symmetricPhaseCost (group g) := by
  classical
  let active (g : Fin d) := (group g).filter fun x => x ≠ 0
  have hnonneg (g : Fin d) (x : ℝ) (hx : x ∈ group g) : 0 ≤ x := by
    by_cases hz : x = 0
    · simp [hz]
    · have hactive : x ∈ active g := by simp [active, hx, hz]
      have hs : x ∈ ∑ g, (active g : Multiset ℝ) :=
        Multiset.mem_sum.mpr ⟨g, Finset.mem_univ _, hactive⟩
      rw [← hgroup] at hs
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
      exact (hphase i).1
  let value (x : Σ g, Fin (active g).length) : ℝ := (active x.1)[x.2]
  have hmultiset : Finset.univ.val.map q = Finset.univ.val.map value := by
    rw [Fin.univ_val_map, group_phase_multiset active]
    exact hgroup
  obtain ⟨e, he⟩ := exists_equiv_of_multiset_eq q value hmultiset
  have hcolor := coloredKernelSum_roundRobin_le hd q hq hphase (Sigma.fst ∘ e)
  rw [coloredKernelSum_equiv q value Sigma.fst e he, coloredKernelSum_group active] at hcolor
  rw [coloredKernelSum_eq q hq] at hcolor
  have hdiag : (∑ i, q i * (1 - q i)) =
      ∑ g, ∑ i : Fin (active g).length, (active g)[i] * (1 - (active g)[i]) := by
    rw [← Fintype.sum_sigma']
    apply Fintype.sum_equiv e
    intro i
    change q i * (1 - q i) = value (e i) * (1 - value (e i))
    rw [he]
  have hcost : 2 * (∑ g, symmetricPhaseCost (group g)) =
      (∑ i, q i * (1 - q i)) +
        ∑ g, ∑ i : Fin (active g).length, ∑ j : Fin (active g).length,
          pairKernel (active g)[i] (active g)[j] := by
    rw [hdiag, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    rw [← symmetricPhaseCost_filter_nonzero (group g) (hnonneg g)]
    exact two_mul_symmetricPhaseCost (active g)
  rw [sum_symmetricPhaseCost_chainPhases hd q hq]
  simp only [roundRobin, Fin.mk.injEq] at hcolor
  linarith

/-- The same lower bound with a finite group index type of the prescribed cardinality. -/
theorem residue_cost_le_sum_group_cost_of_card {G : Type*} [Fintype G] {m d : ℕ}
    (hcard : Fintype.card G = d) (hd : 0 < d)
    (q : Fin m → ℝ) (hq : Monotone q) (hphase : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (group : G → List ℝ)
    (hgroup : (List.ofFn q : Multiset ℝ) =
      ∑ g, ((group g).filter fun x => x ≠ 0 : Multiset ℝ)) :
    (∑ r : Fin d, symmetricPhaseCost (chainPhases q r)) ≤
      ∑ g, symmetricPhaseCost (group g) := by
  let e : Fin d ≃ G := (Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin d).symm)).symm
  have h := residue_cost_le_sum_group_cost hd q hq hphase (group ∘ e) (by
      rw [show (∑ g : Fin d, (((group ∘ e) g).filter fun x => x ≠ 0 : Multiset ℝ)) =
        ∑ g : G, ((group g).filter fun x => x ≠ 0 : Multiset ℝ) from
          e.sum_comp (fun g => ((group g).filter fun x => x ≠ 0 : Multiset ℝ))]
      exact hgroup)
  exact (e.sum_comp (fun g => symmetricPhaseCost (group g))) ▸ h

end
end Isoholonomic.ColoredPhaseLower

#print axioms Isoholonomic.ColoredPhaseLower.coloredKernelSum_roundRobin_le

#print axioms Isoholonomic.ColoredPhaseLower.residue_cost_le_sum_group_cost

#print axioms Isoholonomic.ColoredPhaseLower.residue_cost_le_sum_group_cost_of_card

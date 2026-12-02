import DoubleTreeMinors.GoodSeparation

/-! # Pulling a terminal bag back along disjoint paths -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.Separation

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A well-linked smaller separation inherits a width bound with the exact terminal bag. -/
theorem good_pullback {S T : Separation G} {w : ℕ} (ord : S.Before T) (large : T.Good w)
    (L : Linkage S T S.middle.card) : S.Good w := by
  classical
  obtain ⟨n, D, size, last⟩ := large
  let index (v : V) (hv : v ∈ S.middle) := Classical.choose (L.src_exhausts le_rfl hv)
  have indexed (v : V) (hv : v ∈ S.middle) : L.src (index v hv) = v :=
    Classical.choose_spec (L.src_exhausts le_rfl hv)
  let fiber (v : V) : Set V :=
    if hv : v ∈ S.middle then vertices (L.path (index v hv)) else {v}
  have center (v : V) (_ : v ∈ S.left) : v ∈ fiber v := by
    by_cases hv : v ∈ S.middle
    · simp only [fiber, dif_pos hv]
      exact Eq.mp (congrArg (fun x => x ∈ (L.path (index v hv)).support) (indexed v hv))
        (L.path (index v hv)).start_mem_support
    · simp [fiber, hv]
  have inside (v : V) (hv : v ∈ S.left) (u : V) (hu : u ∈ fiber v) : u ∈ T.left := by
    by_cases mid : v ∈ S.middle
    · simp only [fiber, dif_pos mid] at hu
      exact (L.inside _ _ hu).1
    · simp only [fiber, dif_neg mid, Set.mem_singleton_iff] at hu
      exact hu.symm ▸ ord.1 hv
  have conn (v : V) (_ : v ∈ S.left) : (G.induce (fiber v)).Connected := by
    by_cases middle : v ∈ S.middle
    · rw [show fiber v = vertices (L.path (index v middle)) from dif_pos middle]
      exact (L.path (index v middle)).connected_induce_support
    · rw [show fiber v = {v} from dif_neg middle]
      have he : {x | x ∈ (Walk.nil : G.Walk v v).support} = ({v} : Set V) := by
        ext x
        simp
      rw [← he]
      exact (Walk.nil : G.Walk v v).connected_induce_support
  have disj (v : V) (hv : v ∈ S.left) (u : V) (hu : u ∈ S.left) (hne : v ≠ u) :
      Disjoint (fiber v) (fiber u) := by
    by_cases midV : v ∈ S.middle <;> by_cases midU : u ∈ S.middle
    · simp only [fiber, dif_pos midV, dif_pos midU]
      apply L.disjoint
      intro he
      exact hne ((indexed v midV).symm.trans ((congrArg L.src he).trans (indexed u midU)))
    · simp only [fiber, dif_pos midV, dif_neg midU]
      refine Set.disjoint_left.mpr (fun z hz hsing => ?_)
      obtain rfl := Set.mem_singleton_iff.mp hsing
      exact hne ((L.left_only _ _ hz hu).trans (indexed v midV)).symm
    · simp only [fiber, dif_neg midV, dif_pos midU]
      refine Set.disjoint_left.mpr (fun z hsing hz => ?_)
      obtain rfl := Set.mem_singleton_iff.mp hsing
      exact hne ((L.left_only _ _ hz hv).trans (indexed u midU))
    · simp [fiber, midV, midU, hne]
  let D' := D.contract center inside conn
  refine ⟨n, D', fun i => (RegionalBags.card_contractedBag_le disj).trans (size i), ?_⟩
  ext v
  change v ∈ RegionalBags.contractedBag S.left fiber (D.bag (Fin.last n)) ↔ v ∈ S.middle
  rw [RegionalBags.mem_contractedBag, last]
  constructor
  · rintro ⟨hv, u, hu, hf⟩
    by_contra hm
    simp only [fiber, dif_neg hm, Set.mem_singleton_iff] at hf
    subst u
    exact hm (mem_inter.mpr ⟨hv, ord.2 (mem_inter.mp hu).2⟩)
  · intro hv
    refine ⟨(mem_inter.mp hv).1, L.dst (index v hv), L.dst_mem _, ?_⟩
    simp only [fiber, dif_pos hv]
    exact (L.path (index v hv)).end_mem_support

end DoubleTreeMinors.Separation

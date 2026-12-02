import TokenSlidingDistances.Shortest.EndpointWord
import TokenSlidingDistances.Shortest.RawLabels
import TokenSlidingDistances.Shortest.DownBlockOptimal
open scoped List
namespace TokenSlidingDistances

theorem upDemand_eq_descending {l r : ℕ} (hl : 0 < l) (hr : l ≤ r) :
    upDemand l r = descendingEdges (l-1) (r-(l-1)) := by
  by_cases he : l=r
  · subst r
    rw [upDemand,if_pos rfl,show l-(l-1)=1 by omega]
    simp [descendingEdges,show l-1+1=l by omega]
  · have hs := descendingEdges_interval (a:=l-1) (b:=r)
      (by omega : l-1 < l) (by omega : l < r) le_rfl
    have hz : l-1-(l-1)=0 := Nat.sub_self _
    simpa [upDemand,he,descendingEdges,hz,List.append_assoc] using hs.symm

theorem mem_upDemand {l r i : ℕ} (hl : 0 < l) (hr : l ≤ r) :
    i ∈ upDemand l r ↔ l ≤ i ∧ i ≤ r := by
  rw [upDemand_eq_descending hl hr,mem_descendingEdges]
  omega

private theorem descendingEdges_pairwise (a n : ℕ) :
    (descendingEdges a n).Pairwise (· > ·) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [descendingEdges,List.pairwise_cons]
    exact ⟨fun i hi => (mem_descendingEdges.mp hi).2.trans_lt (Nat.lt_succ_self _),ih⟩

theorem upDemand_pairwise {l r : ℕ} (hl : 0 < l) (hr : l ≤ r) :
    (upDemand l r).Pairwise (· > ·) := by
  rw [upDemand_eq_descending hl hr]
  exact descendingEdges_pairwise _ _

theorem map_pending_interval {k : ℕ} (S : Finset (Fin k)) {l r : ℕ}
    (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ k)
    (h : ∀ i : Fin k, i ∈ S ↔ l ≤ i.val+1 ∧ i.val+1 ≤ r) :
    (descendingWord S).map (fun i => i.val+1) = upDemand l r := by
  have hp : ((descendingWord S).map (fun i => i.val+1)).Pairwise (· > ·) := by
    have hs := Finset.sortedGT_sort S
    exact hs.pairwise.map _ (fun a b hab => by
      change b.val < a.val at hab
      omega)
  have hq := upDemand_pairwise hl hlr
  have hm : ∀ i, i ∈ (descendingWord S).map (fun j => j.val+1) ↔ i ∈ upDemand l r := by
    intro i
    rw [mem_upDemand hl hlr]
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact (h j).mp ((Finset.mem_sort _).mp hj)
    · rintro ⟨hlo,hhi⟩
      let j : Fin k := ⟨i-1,by omega⟩
      have he : j.val+1=i := by change i-1+1=i; omega
      have hj : j ∈ S := (h j).mpr (by rw [he]; exact ⟨hlo,hhi⟩)
      exact List.mem_map.mpr ⟨j,(Finset.mem_sort _).mpr hj,he⟩
  have hperm := (List.perm_ext_iff_of_nodup
    (hp.imp (fun h => ne_of_gt h)) (hq.imp (fun h => ne_of_gt h))).mpr hm
  exact hperm.eq_of_pairwise (fun a b _ _ (hab : b ≤ a) (hba : a ≤ b) => le_antisymm hba hab)
    (hp.imp le_of_lt) (hq.imp le_of_lt)

def levelPending {k : ℕ} (u v : Fin k → ℕ) (c : ℕ) : Finset (Fin k) :=
  pendingUp (increasingSlots u v) v u c

theorem levelPending_mem {k : ℕ} {u v : Fin k → ℕ} {c : ℕ} {i : Fin k} :
    i ∈ levelPending u v c ↔ u i < c ∧ c ≤ v i :=
  upward_demand_mem

theorem levelPending_range {k : ℕ} {u v : Fin k → ℕ} {c : ℕ}
    (hu : Monotone u) (hv : Monotone v) {ht : (levelPending u v c).Nonempty} (i : Fin k) :
    i ∈ levelPending u v c ↔
      (levelPending u v c).min' ht ≤ i ∧ i ≤ (levelPending u v c).max' ht := by
  constructor
  · intro hi
    exact ⟨Finset.min'_le _ _ hi,Finset.le_max' _ _ hi⟩
  · rintro ⟨hl,hr⟩
    have hlo := levelPending_mem.mp (Finset.min'_mem _ ht)
    have hhi := levelPending_mem.mp (Finset.max'_mem _ ht)
    exact levelPending_mem.mpr ⟨(hu hr).trans_lt hhi.1,hlo.2.trans (hv hl)⟩

theorem endpointWord_natural_interval {k : ℕ} {u v : Fin k → ℕ} {c : ℕ}
    (hu : Monotone u) (hv : Monotone v) (ht : (levelPending u v c).Nonempty) :
    ∃ l r : ℕ, 0 < l ∧ l ≤ r ∧ r ≤ k ∧
      ((endpointWord u v c).map (fun i => i.val+1) = upDemand l r) ∧
      ∀ i : Fin k, (l ≤ i.val+1 ∧ i.val+1 ≤ r) ↔ u i < c ∧ c ≤ v i := by
  let S := levelPending u v c
  let low := S.min' ht
  let high := S.max' ht
  have hle : low ≤ high := Finset.min'_le _ _ (Finset.max'_mem _ ht)
  have hle' : low.val+1 ≤ high.val+1 := Nat.succ_le_succ hle
  have hpos : 0 < low.val+1 := Nat.succ_pos _
  have high_le : high.val+1 ≤ k := high.isLt
  have hinterval (i : Fin k) : i ∈ S ↔ low.val+1 ≤ i.val+1 ∧ i.val+1 ≤ high.val+1 := by
    rw [levelPending_range hu hv]
    change low.val ≤ i.val ∧ i.val ≤ high.val ↔ _
    omega
  exact ⟨low.val+1,high.val+1,hpos,hle',high_le,
    map_pending_interval S hpos hle' high_le hinterval,
    fun i => (hinterval i).symm.trans levelPending_mem⟩

/-- Finite numerical intervals of the upward levels. -/
noncomputable def upDemandSet {k : ℕ} (top : ℕ) (u v : Fin k → ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 k).product (Finset.Icc 1 k)).filter
    (fun d => d.1 ≤ d.2 ∧ ∃ c ≤ top,
      ∀ i : Fin k, (d.1 ≤ i.val+1 ∧ i.val+1 ≤ d.2) ↔ u i < c ∧ c ≤ v i)

theorem upDemandSet_spec {k top : ℕ} {u v : Fin k → ℕ} {d : ℕ × ℕ} :
    d ∈ upDemandSet top u v ↔ 0 < d.1 ∧ d.1 ≤ d.2 ∧ d.2 ≤ k ∧ ∃ c ≤ top,
      ∀ i : Fin k, (d.1 ≤ i.val+1 ∧ i.val+1 ≤ d.2) ↔ u i < c ∧ c ≤ v i := by
  classical
  rw [upDemandSet,Finset.mem_filter]
  constructor
  · rintro ⟨hd,hm,c,hc,hs⟩
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hd
    exact ⟨(Finset.mem_Icc.mp h₁).1,hm,(Finset.mem_Icc.mp h₂).2,c,hc,hs⟩
  · rintro ⟨hl,hm,hr,c,hc,hs⟩
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hm.trans hr⟩,
      Finset.mem_Icc.mpr ⟨hl.trans_le hm,hr⟩⟩,hm,c,hc,hs⟩

private theorem sublist_iff_map_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {x y : List α} :
    x.map f <+ y.map f ↔ x <+ y := by
  constructor
  · intro h
    obtain ⟨z,hzy,hmap⟩ := List.sublist_map_iff.mp h
    have hzx : z = x := List.map_injective_iff.mpr hf hmap.symm
    exact hzx ▸ hzy
  · exact List.Sublist.map _

private theorem edgeIndex_injective {k : ℕ} :
    Function.Injective (fun i : Fin k => i.val + 1) := by
  intro a b h
  change a.val+1=b.val+1 at h
  exact Fin.ext (by omega)

theorem servesUp_naturalTag_iff {k top : ℕ} {u v : Fin k → ℕ}
    (hu : Monotone u) (hv : Monotone v) (hb : ∀ i, v i ≤ top)
    (trace : List (Bool × Fin k)) :
    servesUpBlock (upDemandSet top u v) (trace.map naturalTag) ↔
      ∀ c, endpointWord u v c <+ upIndices trace := by
  constructor
  · intro h c
    by_cases hS : (levelPending u v c).Nonempty
    · obtain ⟨l,r,hlo,hm,hhi,he,hmem⟩ := endpointWord_natural_interval hu hv hS
      obtain ⟨i,hi⟩ := hS
      have htop : c ≤ top := (levelPending_mem.mp hi).2.trans (hb i)
      have hmem' : (l,r) ∈ upDemandSet top u v :=
        upDemandSet_spec.mpr ⟨hlo,hm,hhi,c,htop,hmem⟩
      have hs := h (l,r) hmem'
      rw [upEdges_naturalTag, ← he] at hs
      exact (sublist_iff_map_injective edgeIndex_injective).mp hs
    · have he : levelPending u v c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      change descendingWord (levelPending u v c) <+ upIndices trace
      simp [he,descendingWord]
  · intro h d hmem
    obtain ⟨hlo,hm,hhi,c,_,hs⟩ := upDemandSet_spec.mp hmem
    have he := map_pending_interval (levelPending u v c) hlo hm hhi
      (fun i => levelPending_mem.trans (hs i).symm)
    change (endpointWord u v c).map (fun i => i.val+1) = upDemand d.1 d.2 at he
    rw [← he,upEdges_naturalTag]
    exact (h c).map _

end TokenSlidingDistances

import TokenSlidingDistances.Shortest.NumericDemands
import TokenSlidingDistances.Shortest.Partition
open scoped List
namespace TokenSlidingDistances

def mirrorEdge (k i : ℕ) : ℕ := k + 1 - i

def mirrorDemand (k : ℕ) (d : ℕ × ℕ) : ℕ × ℕ :=
  (mirrorEdge k d.2,mirrorEdge k d.1)

theorem mirror_upDemand {k l r : ℕ} (hp : 0 < l) (hm : l ≤ r) (hb : r ≤ k) :
    (upDemand l r).map (mirrorEdge k) =
      (upDemand (mirrorEdge k r) (mirrorEdge k l)).reverse := by
  have hp' : 0 < mirrorEdge k r := by unfold mirrorEdge; omega
  have hm' : mirrorEdge k r ≤ mirrorEdge k l := by unfold mirrorEdge; omega
  have hx : ((upDemand l r).map (mirrorEdge k)).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    apply (upDemand_pairwise hp hm).imp_of_mem
    intro a b ha hb' hab
    have h₁ := (mem_upDemand hp hm).mp ha
    have h₂ := (mem_upDemand hp hm).mp hb'
    change b < a at hab
    unfold mirrorEdge
    omega
  have hy : ((upDemand (mirrorEdge k r) (mirrorEdge k l)).reverse).Pairwise (· < ·) := by
    rw [List.pairwise_reverse]
    exact upDemand_pairwise hp' hm'
  have hmem : ∀ i, i ∈ (upDemand l r).map (mirrorEdge k) ↔
      i ∈ (upDemand (mirrorEdge k r) (mirrorEdge k l)).reverse := by
    intro i
    rw [List.mem_reverse, mem_upDemand hp' hm']
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      have hj' := (mem_upDemand hp hm).mp hj
      unfold mirrorEdge
      omega
    · rintro ⟨hlo,hhi⟩
      let j := mirrorEdge k i
      have hj : j ∈ upDemand l r :=
        (mem_upDemand hp hm).mpr (by unfold j mirrorEdge at *; omega)
      have he : mirrorEdge k j = i := by unfold j mirrorEdge at *; omega
      exact List.mem_map.mpr ⟨j,hj,he⟩
  have hperm := (List.perm_ext_iff_of_nodup
    (hx.imp (fun h => ne_of_lt h)) (hy.imp (fun h => ne_of_lt h))).mpr hmem
  exact hperm.eq_of_pairwise
    (fun a b _ _ (hab : a ≤ b) (hba : b ≤ a) => le_antisymm hab hba)
    (hx.imp le_of_lt) (hy.imp le_of_lt)

theorem rev_edgeIndex {k : ℕ} (i : Fin k) :
    i.rev.val+1 = mirrorEdge k (i.val+1) := by
  unfold mirrorEdge
  rw [Fin.val_rev]
  have h := i.isLt
  omega

theorem reflected_raw_up {k : ℕ} (trace : List (Bool × Fin k)) :
    upEdges ((reflectEvents trace).map naturalTag) =
      (downEdges (trace.map naturalTag)).map (mirrorEdge k) := by
  induction trace with
  | nil => rfl
  | cons head trace ih =>
    obtain ⟨dir,i⟩ := head
    cases dir
    · change (i.rev.val+1) :: upEdges ((reflectEvents trace).map naturalTag) =
        (mirrorEdge k (i.val+1)) :: (downEdges (trace.map naturalTag)).map (mirrorEdge k)
      rw [rev_edgeIndex,ih]
    · exact ih

theorem bounded_down_raw {k : ℕ} {trace : List (Bool × Fin k)} {i : ℕ}
    (hi : i ∈ downEdges (trace.map naturalTag)) : i ≤ k+1 := by
  induction trace with
  | nil => simp [downEdges] at hi
  | cons e trace ih =>
    obtain ⟨d,j⟩ := e
    cases d
    · change i ∈ (j.val+1) :: downEdges (trace.map naturalTag) at hi
      rcases List.mem_cons.mp hi with rfl | ht
      · have hh := j.isLt
        omega
      · exact ih ht
    · exact ih hi

private theorem mirror_map_twice (k : ℕ) (w : List ℕ) (h : ∀ i ∈ w, i ≤ k + 1) :
    (w.map (mirrorEdge k)).map (mirrorEdge k) = w := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id w]
  apply List.map_congr_left
  intro i hi
  change k+1-(k+1-i)=i
  exact Nat.sub_sub_self (h i hi)

noncomputable def downDemandSet {k : ℕ} (top : ℕ) (u v : Fin k → ℕ) : Finset (ℕ × ℕ) :=
  (upDemandSet top (reflectValues top u) (reflectValues top v)).image (mirrorDemand k)

theorem servesDown_naturalTag_iff {k top : ℕ} {u v : Fin k → ℕ}
    (hu : Monotone u) (hv : Monotone v) (trace : List (Bool × Fin k)) :
    servesDownBlock (downDemandSet top u v) (trace.map naturalTag) ↔
      ∀ c, endpointWord (reflectValues top u) (reflectValues top v) c <+
        upIndices (reflectEvents trace) := by
  rw [← servesUp_naturalTag_iff (reflectValues_monotone hu) (reflectValues_monotone hv)
    (fun i => Nat.sub_le _ _) (reflectEvents trace)]
  constructor
  · intro h d hd
    have ht := h (mirrorDemand k d) (Finset.mem_image_of_mem _ hd)
    obtain ⟨hl,hm,hr,_,_⟩ := upDemandSet_spec.mp hd
    change (upDemand (mirrorEdge k d.2) (mirrorEdge k d.1)).reverse <+
      downEdges (trace.map naturalTag) at ht
    rw [← mirror_upDemand hl hm hr] at ht
    have hw := ht.map (mirrorEdge k)
    rw [mirror_map_twice k _
      (fun i hi => ((mem_upDemand hl hm).mp hi).2.trans (hr.trans (Nat.le_succ _)))] at hw
    change upDemand d.1 d.2 <+ upEdges ((reflectEvents trace).map naturalTag)
    rw [reflected_raw_up]
    exact hw
  · intro h e he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hl,hm,hr,_,_⟩ := upDemandSet_spec.mp hd
    have ht := h d hd
    change upDemand d.1 d.2 <+ upEdges ((reflectEvents trace).map naturalTag) at ht
    rw [reflected_raw_up] at ht
    have hw := ht.map (mirrorEdge k)
    rw [mirror_map_twice k _ (fun _ hi => bounded_down_raw hi),mirror_upDemand hl hm hr] at hw
    exact hw

theorem downDemandSet_bounds {k top : ℕ} {u v : Fin k → ℕ} {d : ℕ × ℕ}
    (hd : d ∈ downDemandSet top u v) : 0 < d.1 ∧ d.1 ≤ d.2 ∧ d.2 ≤ k := by
  obtain ⟨d',hd',rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hl,hm,hr,_,_⟩ := upDemandSet_spec.mp hd'
  dsimp [mirrorDemand,mirrorEdge]
  omega

theorem opposite_numeric_demands {k top : ℕ} {u v : Fin k → ℕ}
    (bu : ∀ i, u i ≤ top) (bv : ∀ i, v i ≤ top) :
    OppositeDisjoint (upDemandSet top u v) (downDemandSet top u v) := by
  intro p hp q hq
  obtain ⟨hp0,hpm,hpk,c,_,hc⟩ := upDemandSet_spec.mp hp
  obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hq0,hqm,hqk,d,_,hd⟩ := upDemandSet_spec.mp hq'
  by_contra! hn
  change mirrorEdge k q'.2 ≤ p.2 ∧ p.1 ≤ mirrorEdge k q'.1 at hn
  let j := max p.1 (mirrorEdge k q'.2)
  have hj0 : 0 < j := hp0.trans_le (le_max_left _ _)
  have hjp : j ≤ p.2 := max_le hpm hn.1
  have hjq : j ≤ mirrorEdge k q'.1 := max_le hn.2 (by unfold mirrorEdge; omega)
  let i : Fin k := ⟨j-1,by omega⟩
  have hi : i.val+1 = j := by change j-1+1=j; omega
  have hU := (hc i).mp ⟨hi ▸ le_max_left _ _, hi ▸ hjp⟩
  have hI := rev_edgeIndex i
  have hQ : q'.1 ≤ i.rev.val+1 ∧ i.rev.val+1 ≤ q'.2 := by
    rw [hI,hi]
    have ham : mirrorEdge k q'.2 ≤ j := le_max_right _ _
    unfold mirrorEdge at *
    omega
  have hD := (hd i.rev).mp hQ
  simp only [reflectValues,Fin.rev_rev] at hD
  have hu := bu i
  have hv := bv i
  omega

theorem numeric_demands_service_iff {k top : ℕ} {u v : Fin k → ℕ}
    (hu : Monotone u) (hv : Monotone v) (bv : ∀ i, v i ≤ top)
    (trace : List (Bool × Fin k)) :
    serviceRequirements top u v trace ↔
      servesUpBlock (upDemandSet top u v) (trace.map naturalTag) ∧
      servesDownBlock (downDemandSet top u v) (trace.map naturalTag) := by
  rw [servesUp_naturalTag_iff hu hv bv, servesDown_naturalTag_iff hu hv]
  rfl

end TokenSlidingDistances

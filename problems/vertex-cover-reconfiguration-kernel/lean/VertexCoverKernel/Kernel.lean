import VertexCoverKernel.Crown

/-!
# One induced kernel for both reconfiguration metrics
-/

namespace VertexCoverKernel

open Finset

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {V₀ S T W H : Finset V}

/-- The vertices remaining after removing the crown and its head. -/
def remainder (V₀ W H : Finset V) : Finset V := V₀ \ (W ∪ H)

theorem EndpointCrown.head_subset_left (c : EndpointCrown G V₀ S T W H) : H ⊆ S :=
  c.common.trans inter_subset_left

theorem EndpointCrown.head_subset_right (c : EndpointCrown G V₀ S T W H) : H ⊆ T :=
  c.common.trans inter_subset_right

theorem EndpointCrown.body_disjoint (c : EndpointCrown G V₀ S T W H) :
    Disjoint H W := by
  rw [disjoint_left]
  intro v hvH hvW
  exact (mem_sdiff.mp (c.outside hvW)).2 (mem_union_left T (c.head_subset_left hvH))

theorem remainder_subset (V₀ W H : Finset V) : remainder V₀ W H ⊆ V₀ :=
  sdiff_subset

theorem remainder_disjoint_head (V₀ W H : Finset V) :
    Disjoint (remainder V₀ W H) H := by
  rw [disjoint_left]
  intro v hv hvH
  exact (mem_sdiff.mp hv).2 (mem_union_right W hvH)

/-- Distinct matching edges force one deleted token per head vertex. -/
theorem EndpointCrown.project_card (c : EndpointCrown G V₀ S T W H)
    (hS : CoverOn G V₀ S) {X : Finset V} (hx : CoverOn G V₀ X) :
    (X ∩ remainder V₀ W H).card + H.card ≤ X.card := by
  classical
  let f (h : H) := if h.val ∈ X then h.val else c.headMatching.partner h
  have hf (h : H) : f h ∈ X ∩ (W ∪ H) := by
    by_cases hhX : h.val ∈ X
    · rw [show f h = h.val by simp [f, hhX]]
      exact mem_inter.mpr ⟨hhX, mem_union_right W h.property⟩
    · rw [show f h = c.headMatching.partner h by simp [f, hhX]]
      have hw := c.headMatching.mem_right h
      exact mem_inter.mpr ⟨(hx.2 (hS.1 (c.head_subset_left h.property))
        (mem_sdiff.mp (c.outside hw)).1 (c.headMatching.adjacent h)).resolve_left hhX,
        mem_union_left H hw⟩
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.val ∈ X <;> by_cases hb : b.val ∈ X
    · exact Subtype.ext (by simpa [f, ha, hb] using hab)
    · have heq : a.val = c.headMatching.partner b := by simpa [f, ha, hb] using hab
      have hwb : a.val ∈ W := heq ▸ c.headMatching.mem_right b
      exact False.elim ((disjoint_left.mp c.body_disjoint) a.property hwb)
    · have heq : c.headMatching.partner a = b.val := by simpa [f, ha, hb] using hab
      have hwa : b.val ∈ W := heq ▸ c.headMatching.mem_right a
      exact False.elim ((disjoint_left.mp c.body_disjoint) b.property hwa)
    · exact c.headMatching.injective (by simpa [f, ha, hb] using hab)
  have hcard := card_le_card_of_injective (f := fun h : H =>
    (⟨f h, hf h⟩ : (X ∩ (W ∪ H) : Finset V))) (fun _ _ h => hinj (congrArg Subtype.val h))
  have hdiff : X ∩ remainder V₀ W H = X \ (W ∪ H) := by
    ext v
    simp only [mem_inter, remainder, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hx.1 h.1, h.2⟩⟩
  rw [hdiff]
  exact (Nat.add_le_add_left hcard _).trans_eq (card_sdiff_add_card_inter X (W ∪ H))

theorem EndpointCrown.lift_cover (c : EndpointCrown G V₀ S T W H)
    (hS : CoverOn G V₀ S) {X : Finset V} (hx : CoverOn G (remainder V₀ W H) X) :
    CoverOn G V₀ (X ∪ H) := by
  refine ⟨union_subset (hx.1.trans (remainder_subset _ _ _))
    (c.head_subset_left.trans hS.1), ?_⟩
  intro a b ha hb hab
  by_cases haH : a ∈ H
  · exact Or.inl (mem_union_right X haH)
  by_cases hbH : b ∈ H
  · exact Or.inr (mem_union_right X hbH)
  have haW : a ∉ W := fun h => hbH (c.neighborhood h hb hab)
  have hbW : b ∉ W := fun h => haH (c.neighborhood h ha hab.symm)
  exact (hx.2 (mem_sdiff.mpr ⟨ha, fun h => (mem_union.mp h).elim haW haH⟩)
    (mem_sdiff.mpr ⟨hb, fun h => (mem_union.mp h).elim hbW hbH⟩) hab).imp
    (fun h => mem_union_left H h) (fun h => mem_union_left H h)

theorem lift_card {V₀ W H X : Finset V} (hX : X ⊆ remainder V₀ W H) :
    (X ∪ H).card = X.card + H.card :=
  card_union_of_disjoint ((remainder_disjoint_head V₀ W H).mono_left hX)

theorem project_endpoint {X : Finset V} (hX : X ⊆ V₀)
    (hH : H ⊆ X) (hW : Disjoint X W) :
    (X ∩ remainder V₀ W H) ∪ H = X := by
  ext v
  simp only [mem_union, mem_inter, remainder, mem_sdiff, not_or]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact hH h
  · intro h
    by_cases hh : v ∈ H
    · exact Or.inr hh
    · exact Or.inl ⟨h, hX h, fun hw => disjoint_left.mp hW h hw, hh⟩

theorem EndpointCrown.endpoint_disjoint (c : EndpointCrown G V₀ S T W H) :
    Disjoint S W ∧ Disjoint T W := by
  constructor <;> rw [disjoint_left]
  · intro v hvS hvW
    exact (mem_sdiff.mp (c.outside hvW)).2 (mem_union_left T hvS)
  · intro v hvT hvW
    exact (mem_sdiff.mp (c.outside hvW)).2 (mem_union_right S hvT)

theorem EndpointCrown.endpoints_lift (c : EndpointCrown G V₀ S T W H)
    (hS : CoverOn G V₀ S) (hT : CoverOn G V₀ T) :
    (S ∩ remainder V₀ W H) ∪ H = S ∧ (T ∩ remainder V₀ W H) ∪ H = T :=
  ⟨project_endpoint hS.1 c.head_subset_left c.endpoint_disjoint.1,
    project_endpoint hT.1 c.head_subset_right c.endpoint_disjoint.2⟩

theorem EndpointCrown.remainder_card (c : EndpointCrown G V₀ S T W H)
    (hS : S ⊆ V₀) (hT : T ⊆ V₀) :
    (remainder V₀ W H).card + 2 * H.card ≤ S.card + T.card := by
  let B := S ∪ T
  let D := S ∩ T
  let U := V₀ \ B
  have hHD : H ⊆ D := c.common
  have hHB : H ⊆ B := hHD.trans (inter_subset_left.trans subset_union_left)
  have hBU : Disjoint (B \ H) (U \ W) := by
    rw [disjoint_left]
    intro v hvB hvU
    exact (mem_sdiff.mp (mem_sdiff.mp hvU).1).2 (mem_sdiff.mp hvB).1
  have hpartition : remainder V₀ W H = (B \ H) ∪ (U \ W) := by
    have hB : B ⊆ V₀ := union_subset hS hT
    ext v
    by_cases hvB : v ∈ B
    · have hvV := hB hvB
      have hvW : v ∉ W := fun h => (mem_sdiff.mp (c.outside h)).2 hvB
      have hvU : v ∉ U := fun h => (mem_sdiff.mp h).2 hvB
      simp [remainder, hvV, hvW, hvU, hvB]
    · have hvH : v ∉ H := fun h => hvB (hHB h)
      simp [remainder, U, hvB, hvH]
  have hmatch := c.remainderMatching.card_le
  change (U \ W).card ≤ (D \ H).card at hmatch
  rw [hpartition, card_union_of_disjoint hBU]
  have hB := card_sdiff_add_card_eq_card hHB
  have hD := card_sdiff_add_card_eq_card hHD
  have hBD := card_union_add_card_inter S T
  change B.card + D.card = S.card + T.card at hBD
  omega

theorem EndpointCrown.tar_iff (c : EndpointCrown G V₀ S T W H)
    (hS : CoverOn G V₀ S) (hT : CoverOn G V₀ T) (q n : ℕ) :
    Within (CapCover G V₀ (q + H.card)) TAR n S T ↔
      Within (CapCover G (remainder V₀ W H) q) TAR n
        (S ∩ remainder V₀ W H) (T ∩ remainder V₀ W H) := by
  constructor
  · intro p
    apply p.map (fun X => X ∩ remainder V₀ W H)
    · intro X hx
      refine ⟨hx.1.inter (remainder_subset _ _ _), ?_⟩
      exact Nat.le_of_add_le_add_right ((c.project_card hS hx.1).trans hx.2)
    · intro X Y _ _ h
      exact h.inter _
  · intro p
    have pp := p.map (fun X => X ∪ H)
      (LegalB := CapCover G V₀ (q + H.card)) (StepB := TAR)
      (fun {_} hx => ⟨c.lift_cover hS hx.1, (lift_card hx.1.1).trans_le
        (Nat.add_le_add_right hx.2 _)⟩)
      (fun {_ _} _ _ h => h.union H)
    rw [(c.endpoints_lift hS hT).1, (c.endpoints_lift hS hT).2] at pp
    exact pp

theorem Within.pad {G : SimpleGraph V} {R P Q A : Finset V} {k n : ℕ}
    (p : Within (CapCover G R k) TJ n P Q) (ha : FixedCover G R k A) (hPA : P ⊆ A) :
    ∃ B, Q ⊆ B ∧ Within (FixedCover G R k) TJ n A B := by
  induction p with
  | refl n _ => exact ⟨A, hPA, .refl n ha⟩
  | snoc _ hQ hp ih =>
    obtain ⟨B, hPB, hAB⟩ := ih hPA
    obtain ⟨C, hQC, hc, hBC⟩ := pad_jump hPB hAB.last hQ hp
    exact ⟨C, hQC, hAB.snoc hc hBC⟩

theorem EndpointCrown.tj_iff {k : ℕ} (c : EndpointCrown G V₀ S T W H)
    (hS : FixedCover G V₀ (k + H.card) S) (hT : FixedCover G V₀ (k + H.card) T)
    (n : ℕ) :
    Within (FixedCover G V₀ (k + H.card)) TJ n S T ↔
      Within (FixedCover G (remainder V₀ W H) k) TJ n
        (S ∩ remainder V₀ W H) (T ∩ remainder V₀ W H) := by
  obtain ⟨hlS, hlT⟩ := c.endpoints_lift hS.1 hT.1
  constructor
  · intro p
    have project (X : Finset V) (hx : FixedCover G V₀ (k + H.card) X) :
        CapCover G (remainder V₀ W H) k (X ∩ remainder V₀ W H) :=
      ⟨hx.1.inter (remainder_subset _ _ _),
        Nat.le_of_add_le_add_right ((c.project_card hS.1 hx.1).trans_eq hx.2)⟩
    have hpS := (project S hS).1
    have hpT := (project T hT).1
    have hcS := lift_card hpS.1
    have hcT := lift_card hpT.1
    rw [hlS, hS.2] at hcS
    rw [hlT, hT.2] at hcT
    have pp := p.map (fun X => X ∩ remainder V₀ W H) (fun {X} => project X)
      (fun {_ _} _ _ h => h.inter _)
    obtain ⟨B, hTB, hPB⟩ := pp.pad ⟨hpS, Nat.add_right_cancel hcS.symm⟩ (Subset.refl _)
    have heq := eq_of_subset_of_card_le hTB
      (hPB.last.2.le.trans (Nat.add_right_cancel hcT.symm).ge)
    exact heq ▸ hPB
  · intro p
    have pp := p.map (fun X => X ∪ H)
      (LegalB := FixedCover G V₀ (k + H.card)) (StepB := TJ)
      (fun {_} hx => ⟨c.lift_cover hS.1 hx.1, (lift_card hx.1.1).trans
        (congrArg (· + H.card) hx.2)⟩)
      (fun {_ _} _ _ h => h.union H)
    simpa only [hlS, hlT] using pp

/-- The same remainder and shift work for every capacity and every length
bound, and also for fixed-size jumping when the endpoint sizes agree. -/
theorem EndpointCrown.joint_kernel (c : EndpointCrown G V₀ S T W H)
    (hS : CoverOn G V₀ S) (hT : CoverOn G V₀ T) :
    let R := remainder V₀ W H
    let h := H.card
    R ⊆ V₀ ∧
      CoverOn G R (S ∩ R) ∧ CoverOn G R (T ∩ R) ∧
      (S ∩ R).card + h = S.card ∧ (T ∩ R).card + h = T.card ∧
      R.card ≤ (S ∩ R).card + (T ∩ R).card ∧
      (∀ K n, h ≤ K →
        (Within (CapCover G V₀ K) TAR n S T ↔
          Within (CapCover G R (K - h)) TAR n (S ∩ R) (T ∩ R))) ∧
      (∀ k n, S.card = k → T.card = k →
        (Within (FixedCover G V₀ k) TJ n S T ↔
          Within (FixedCover G R (k - h)) TJ n (S ∩ R) (T ∩ R))) := by
  let R := remainder V₀ W H
  have hsub : R ⊆ V₀ := remainder_subset V₀ W H
  have hpS := hS.inter hsub
  have hpT := hT.inter hsub
  have hcS := lift_card hpS.1
  have hcT := lift_card hpT.1
  obtain ⟨hlS, hlT⟩ := c.endpoints_lift hS hT
  rw [hlS] at hcS
  rw [hlT] at hcT
  have hR := c.remainder_card hS.1 hT.1
  change R.card + 2 * H.card ≤ S.card + T.card at hR
  refine ⟨hsub, hpS, hpT, hcS.symm, hcT.symm, ?_, ?_, ?_⟩
  · change R.card ≤ (S ∩ R).card + (T ∩ R).card
    omega
  · intro K n hHK
    have eqK := Nat.sub_add_cancel hHK
    simpa only [eqK] using c.tar_iff hS hT (K - H.card) n
  · intro k n hkS hkT
    have hHk : H.card ≤ k := (card_le_card c.head_subset_left).trans_eq hkS
    have eqk := Nat.sub_add_cancel hHk
    simpa only [eqk] using c.tj_iff ⟨hS, hkS.trans eqk.symm⟩ ⟨hT, hkT.trans eqk.symm⟩ n

theorem joint_kernel (G : SimpleGraph V) (V₀ S T : Finset V)
    (hS : CoverOn G V₀ S) (hT : CoverOn G V₀ T) :
    ∃ (R : Finset V) (h : ℕ), R ⊆ V₀ ∧
      CoverOn G R (S ∩ R) ∧ CoverOn G R (T ∩ R) ∧
      (S ∩ R).card + h = S.card ∧ (T ∩ R).card + h = T.card ∧
      R.card ≤ (S ∩ R).card + (T ∩ R).card ∧
      (∀ K n, h ≤ K →
        (Within (CapCover G V₀ K) TAR n S T ↔
          Within (CapCover G R (K - h)) TAR n (S ∩ R) (T ∩ R))) ∧
      (∀ k n, S.card = k → T.card = k →
        (Within (FixedCover G V₀ k) TJ n S T ↔
          Within (FixedCover G R (k - h)) TJ n (S ∩ R) (T ∩ R))) := by
  obtain ⟨W, H, ⟨c⟩⟩ := exists_endpoint_crown hS hT
  let R := remainder V₀ W H
  have hsub : R ⊆ V₀ := remainder_subset V₀ W H
  have hpS := hS.inter hsub
  have hpT := hT.inter hsub
  have hcS := lift_card hpS.1
  have hcT := lift_card hpT.1
  obtain ⟨hlS, hlT⟩ := c.endpoints_lift hS hT
  rw [hlS] at hcS
  rw [hlT] at hcT
  have hR := c.remainder_card hS.1 hT.1
  change R.card + 2 * H.card ≤ S.card + T.card at hR
  refine ⟨R, H.card, hsub, hpS, hpT, hcS.symm, hcT.symm, by omega, ?_, ?_⟩
  · intro K n hHK
    have eqK := Nat.sub_add_cancel hHK
    simpa only [eqK] using c.tar_iff hS hT (K - H.card) n
  · intro k n hkS hkT
    have hHk : H.card ≤ k := (card_le_card c.head_subset_left).trans_eq hkS
    have eqk := Nat.sub_add_cancel hHk
    simpa only [eqk] using c.tj_iff ⟨hS, hkS.trans eqk.symm⟩ ⟨hT, hkT.trans eqk.symm⟩ n

/-- With possibly unequal endpoint sizes, the same induced reduction
preserves every upper bound on the number of additions and removals. -/
theorem tar_kernel (G : SimpleGraph V) (V₀ S T : Finset V) (K : ℕ)
    (hS : CapCover G V₀ K S) (hT : CapCover G V₀ K T) :
    ∃ (R : Finset V) (K' : ℕ), R ⊆ V₀ ∧ K' ≤ K ∧
      R.card ≤ (S ∩ R).card + (T ∩ R).card ∧ R.card ≤ 2 * K' ∧
      CapCover G R K' (S ∩ R) ∧ CapCover G R K' (T ∩ R) ∧
      ∀ n, Within (CapCover G V₀ K) TAR n S T ↔
        Within (CapCover G R K') TAR n (S ∩ R) (T ∩ R) := by
  obtain ⟨W, H, ⟨c⟩⟩ := exists_endpoint_crown hS.1 hT.1
  let R := remainder V₀ W H
  let K' := K - H.card
  have hH := (card_le_card c.head_subset_left).trans hS.2
  have hK : K' + H.card = K := Nat.sub_add_cancel hH
  have hR := c.remainder_card hS.1.1 hT.1.1
  change R.card + 2 * H.card ≤ S.card + T.card at hR
  have hpS := hS.1.inter (remainder_subset V₀ W H)
  have hpT := hT.1.inter (remainder_subset V₀ W H)
  have hcS := lift_card hpS.1
  have hcT := lift_card hpT.1
  obtain ⟨hlS, hlT⟩ := c.endpoints_lift hS.1 hT.1
  rw [hlS] at hcS
  rw [hlT] at hcT
  change S.card = (S ∩ R).card + H.card at hcS
  change T.card = (T ∩ R).card + H.card at hcT
  have hSK := hS.2
  have hTK := hT.2
  have hcapS : (S ∩ R).card ≤ K' := by omega
  have hcapT : (T ∩ R).card ≤ K' := by omega
  refine ⟨R, K', remainder_subset _ _ _, Nat.sub_le _ _, by omega, by omega,
    ⟨hpS, hcapS⟩, ⟨hpT, hcapT⟩, ?_⟩
  intro n
  exact hK ▸ c.tar_iff hS.1 hT.1 K' n

/-- The induced kernel keeps both endpoints at one common reduced size
and preserves all upper bounds on the number of jumps. -/
theorem two_k_kernel (G : SimpleGraph V) (V₀ S T : Finset V) (k : ℕ)
    (hS : FixedCover G V₀ k S) (hT : FixedCover G V₀ k T) :
    ∃ (R : Finset V) (k' : ℕ), R ⊆ V₀ ∧ k' ≤ k ∧ R.card ≤ 2 * k' ∧
      FixedCover G R k' (S ∩ R) ∧ FixedCover G R k' (T ∩ R) ∧
      ∀ n, Within (FixedCover G V₀ k) TJ n S T ↔
        Within (FixedCover G R k') TJ n (S ∩ R) (T ∩ R) := by
  obtain ⟨W, H, ⟨c⟩⟩ := exists_endpoint_crown hS.1 hT.1
  let R := remainder V₀ W H
  let k' := k - H.card
  have hH : H.card ≤ k := (card_le_card c.head_subset_left).trans_eq hS.2
  have hk : k' + H.card = k := Nat.sub_add_cancel hH
  have hR := c.remainder_card hS.1.1 hT.1.1
  rw [hS.2, hT.2] at hR
  change R.card + 2 * H.card ≤ k + k at hR
  have hpS := hS.1.inter (remainder_subset V₀ W H)
  have hpT := hT.1.inter (remainder_subset V₀ W H)
  have hcS := lift_card hpS.1
  have hcT := lift_card hpT.1
  obtain ⟨hlS, hlT⟩ := c.endpoints_lift hS.1 hT.1
  rw [hlS, hS.2, ← hk] at hcS
  rw [hlT, hT.2, ← hk] at hcT
  refine ⟨R, k', remainder_subset _ _ _, Nat.sub_le _ _, by omega,
    ⟨hpS, Nat.add_right_cancel hcS.symm⟩, ⟨hpT, Nat.add_right_cancel hcT.symm⟩, ?_⟩
  intro n
  exact hk ▸ c.tj_iff (hk.symm ▸ hS) (hk.symm ▸ hT) n

end VertexCoverKernel

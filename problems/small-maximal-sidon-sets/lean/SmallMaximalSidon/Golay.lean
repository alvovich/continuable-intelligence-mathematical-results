import SmallMaximalSidon.Weight

set_option autoImplicit false

namespace SmallMaximalSidon

variable {V : Type*} [AddCommGroup V]

/-- Sums over symmetric differences. -/
theorem sum_symm {ι : Type*} [DecidableEq ι] (htwo : ∀ g : V, g + g = 0) (h : ι → V)
    (S T : Finset ι) :
    ∑ i ∈ (S \ T) ∪ (T \ S), h i = ∑ i ∈ S, h i + ∑ i ∈ T, h i := by
  rw [Finset.sum_union (Finset.disjoint_left.2 fun i hi hi' =>
    (Finset.mem_sdiff.1 hi).2 (Finset.mem_sdiff.1 hi').1)]
  have h1 : ∑ i ∈ S, h i = ∑ i ∈ S \ T, h i + ∑ i ∈ S ∩ T, h i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have h2 : ∑ i ∈ T, h i = ∑ i ∈ T \ S, h i + ∑ i ∈ S ∩ T, h i := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter T S),
      Finset.sdiff_union_inter]
  have h3 := htwo (∑ i ∈ S ∩ T, h i)
  calc _ = (∑ i ∈ S \ T, h i + ∑ i ∈ T \ S, h i) +
        (∑ i ∈ S ∩ T, h i + ∑ i ∈ S ∩ T, h i) := by rw [h3, add_zero]
    _ = _ := by rw [h1, h2]; abel

/-- Every sum of three elements of `A` is a sum over at most three nonzero elements of `A`. -/
theorem exists_subset_sum [DecidableEq V] (htwo : ∀ g : V, g + g = 0) {A : Finset V} {a b c : V}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    ∃ T : Finset V, T ⊆ A.erase 0 ∧ T.card ≤ 3 ∧ ∑ x ∈ T, x = a + b + c := by
  have hone : ∀ a ∈ A, ∃ T : Finset V, T ⊆ A.erase 0 ∧ T.card ≤ 1 ∧ ∑ x ∈ T, x = a :=
    fun a ha => by
      by_cases ha0 : a = 0
      · exact ⟨∅, by simp, by simp, by simp [ha0]⟩
      · exact ⟨{a}, by simpa using ⟨ha0, ha⟩, by simp, by simp⟩
  have hadd : ∀ S T : Finset V, S ⊆ A.erase 0 → T ⊆ A.erase 0 → ∃ U : Finset V,
      U ⊆ A.erase 0 ∧ U.card ≤ S.card + T.card ∧
        ∑ i ∈ U, i = ∑ i ∈ S, i + ∑ i ∈ T, i := fun S T hS hT =>
    ⟨(S \ T) ∪ (T \ S),
      Finset.union_subset (Finset.sdiff_subset.trans hS) (Finset.sdiff_subset.trans hT),
      (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
        (Finset.card_le_card Finset.sdiff_subset)), sum_symm htwo (fun x => x) S T⟩
  obtain ⟨Ta, ha0, ha1, rfl⟩ := hone a ha
  obtain ⟨Tb, hb0, hb1, rfl⟩ := hone b hb
  obtain ⟨Tc, hc0, hc1, rfl⟩ := hone c hc
  obtain ⟨U, hU0, hU, hU'⟩ := hadd Ta Tb ha0 hb0
  obtain ⟨W, hW0, hW, hW'⟩ := hadd U Tc hU0 hc0
  exact ⟨W, hW0, by omega, by rw [hW', hU']⟩

/-- Twenty-three nonzero vectors whose sums of at most three cover a space with `2 ^ 11` elements
have no vanishing sum with one to six terms. -/
theorem no_short_word [Finite V] (htwo : ∀ g : V, g + g = 0) {B : Finset V}
    (hB : B.card = 23) (hV : Nat.card V = 2048)
    (hcov : ∀ x : V, ∃ T : Finset V, T ⊆ B ∧ T.card ≤ 3 ∧ ∑ y ∈ T, y = x) (T : Finset V)
    (hT : T ⊆ B) (hne : T.Nonempty) (h6 : T.card ≤ 6) : ∑ x ∈ T, x ≠ 0 := by
  classical
  have := Fintype.ofFinite V
  let D : Finset (Finset V) := (Finset.range 4).biUnion fun k => Finset.powersetCard k B
  have hD : ∀ S : Finset V, S ∈ D ↔ S ⊆ B ∧ S.card ≤ 3 := fun S => by
    simp only [D, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨k, hk, hS, rfl⟩
      exact ⟨hS, by omega⟩
    · rintro ⟨hS, h⟩
      exact ⟨S.card, by omega, hS, rfl⟩
  have hcardD : D.card ≤ 2048 := by
    refine Finset.card_biUnion_le.trans ?_
    simp only [Finset.card_powersetCard, hB]
    decide
  have himg : D.image (fun S => ∑ x ∈ S, x) = Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    obtain ⟨S, hS, h3, hx⟩ := hcov x
    exact ⟨S, (hD S).2 ⟨hS, h3⟩, hx⟩
  have hinj : Set.InjOn (fun S : Finset V => ∑ x ∈ S, x) (D : Set (Finset V)) := by
    rw [← Finset.card_image_iff]
    refine le_antisymm Finset.card_image_le ?_
    rw [himg, Finset.card_univ, ← Nat.card_eq_fintype_card, hV]
    exact hcardD
  intro hs
  obtain ⟨S, hST, hSc⟩ := Finset.exists_subset_card_eq (Nat.min_le_left T.card 3)
  have hpos := hne.card_pos
  have h1 : S ∈ D := (hD S).2 ⟨hST.trans hT, by omega⟩
  have hc2 : (T \ S).card = T.card - S.card := Finset.card_sdiff_of_subset hST
  have h2 : T \ S ∈ D := (hD _).2 ⟨Finset.sdiff_subset.trans hT, by omega⟩
  have hsum : ∑ x ∈ T \ S, x + ∑ x ∈ S, x = 0 := by
    rw [Finset.sum_sdiff hST, hs]
  have heq : ∑ x ∈ S, x = ∑ x ∈ T \ S, x := by
    calc ∑ x ∈ S, x = (∑ x ∈ T \ S, x + ∑ x ∈ T \ S, x) + ∑ x ∈ S, x := by rw [htwo, zero_add]
      _ = ∑ x ∈ T \ S, x := by rw [add_assoc, hsum, add_zero]
  have hSS : S = T \ S := hinj h1 h2 heq
  have hempty : S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hx' := hx
    rw [hSS] at hx'
    exact (Finset.mem_sdiff.1 hx').2 hx
  rw [hempty, Finset.card_empty] at hSc
  omega

/-- The quotient of the Golay configuration by a sum of two columns. -/
theorem golay_quotient [Module (ZMod 2) V] [Finite V] {A : Finset V} (h0 : (0 : V) ∈ A)
    (hA : A.card = 24) (hV : Module.finrank (ZMod 2) V = 11)
    (hcov : ∀ x : V, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x = a + b + c) :
    LinearCodeExists 22 10 5 3 := by
  classical
  have htwo : ∀ g : V, g + g = 0 := fun g => by
    rw [← two_smul (ZMod 2) g]
    have : (2 : ZMod 2) = 0 := by decide
    rw [this, zero_smul]
  have hcardV : Nat.card V = 2048 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hV, Nat.card_zmod]
    norm_num
  set B := A.erase 0 with hBdef
  have hB : B.card = 23 := by rw [Finset.card_erase_of_mem h0, hA]
  have hcov' : ∀ x : V, ∃ T : Finset V, T ⊆ B ∧ T.card ≤ 3 ∧ ∑ y ∈ T, y = x := fun x => by
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hcov x
    exact exists_subset_sum htwo ha hb hc
  have hP := no_short_word htwo hB hcardV hcov'
  obtain ⟨Q, hQB, hQ⟩ := Finset.exists_subset_card_eq (show 4 ≤ B.card by omega)
  obtain ⟨a, Q', haQ, rfl, hQ'⟩ := Finset.card_eq_succ.1 hQ
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.1 hQ'
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at haQ
  obtain ⟨hab, hac, had⟩ := haQ
  have haB : a ∈ B := hQB (by simp)
  have hbB : b ∈ B := hQB (by simp)
  have hcB : c ∈ B := hQB (by simp)
  have hdB : d ∈ B := hQB (by simp)
  set v := a + b with hv
  have hv0 : v ≠ 0 := by
    have := hP {a, b} (by simp [Finset.insert_subset_iff, haB, hbB]) (by simp)
      (Finset.card_le_two.trans (by norm_num))
    rwa [Finset.sum_pair hab] at this
  let W : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {v}
  have hker : ∀ x : V, W.mkQ x = 0 ↔ x = 0 ∨ x = v := fun x => by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      have : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
      rcases this k with rfl | rfl
      · left; simp
      · right; simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have hfinite : Finite (V ⧸ W) := Finite.of_surjective _ W.mkQ_surjective
  have hfin : Module.finrank (ZMod 2) (V ⧸ W) = 10 := by
    have h1 := W.finrank_quotient_add_finrank
    rw [finrank_span_singleton hv0, hV] at h1
    omega
  have hcardQ : Nat.card (V ⧸ W) = 1024 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hfin, Nat.card_zmod]
    norm_num
  have hC : (B.erase a).card = 22 := by rw [Finset.card_erase_of_mem haB, hB]
  let e := (B.erase a).equivFinOfCardEq hC
  let h : Fin 22 → V := fun i => (e.symm i : V)
  have hmem : ∀ i, h i ∈ B.erase a := fun i => (e.symm i).2
  have hinj : Function.Injective h := fun i j hij => e.symm.injective (Subtype.ext hij)
  have hsur : ∀ x ∈ B.erase a, ∃ i, h i = x := fun x hx => ⟨e ⟨x, hx⟩, by simp [h]⟩
  have hpre : ∀ T : Finset V, T ⊆ B.erase a → ∃ U : Finset (Fin 22), U.card = T.card ∧
      ∑ i ∈ U, W.mkQ (h i) = W.mkQ (∑ x ∈ T, x) := fun T hT => by
    have himg : (Finset.univ.filter fun i => h i ∈ T).image h = T := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        obtain ⟨i, rfl⟩ := hsur x (hT hx)
        exact ⟨i, hx, rfl⟩
    refine ⟨Finset.univ.filter fun i => h i ∈ T, ?_, ?_⟩
    · conv_rhs => rw [← himg]
      rw [Finset.card_image_of_injective _ hinj]
    · conv_rhs => rw [← himg]
      rw [Finset.sum_image fun i _ j _ hij => hinj hij, map_sum]
  have hcode := code_of_columns (V := V ⧸ W) (fun i => W.mkQ (h i)) ?_ ?_ ?_ ?_
  · rwa [hfin] at hcode
  · intro T hT h4 hs
    rw [← map_sum, hker] at hs
    have hsum : ∑ x ∈ T.image h, x = ∑ i ∈ T, h i :=
      Finset.sum_image fun i _ j _ hij => hinj hij
    rw [← hsum] at hs
    have hTc : (T.image h).card = T.card := Finset.card_image_of_injective _ hinj
    have hTB : T.image h ⊆ B.erase a := fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hmem i
    have hTn : (T.image h).Nonempty := hT.image h
    generalize T.image h = S at hs hTc hTB hTn
    have hSB : S ⊆ B := hTB.trans (Finset.erase_subset _ _)
    have haS : a ∉ S := fun h => (Finset.mem_erase.1 (hTB h)).1 rfl
    rcases hs with hs | hs
    · exact hP S hSB hTn (by omega) hs
    · by_cases hbS : b ∈ S
      · have h1 : a ∉ S.erase b := fun h => haS (Finset.mem_of_mem_erase h)
        refine hP (insert a (S.erase b)) (Finset.insert_subset haB
          ((Finset.erase_subset _ _).trans hSB)) (by simp) ?_ ?_
        · rw [Finset.card_insert_of_notMem h1, Finset.card_erase_of_mem hbS]
          omega
        · rw [Finset.sum_insert h1]
          have h2 := Finset.sum_erase_add S (fun x => x) hbS
          have h3 : ∑ x ∈ S.erase b, x = v + b := by
            rw [← hs, ← h2, add_assoc, htwo, add_zero]
          rw [h3, hv]
          calc a + (a + b + b) = (a + a) + (b + b) := by abel
            _ = 0 := by rw [htwo, htwo, add_zero]
      · refine hP (insert a (insert b S)) (Finset.insert_subset haB
          (Finset.insert_subset hbB hSB)) (by simp) ?_ ?_
        · refine (Finset.card_insert_le _ _).trans ?_
          have := Finset.card_insert_le b S
          omega
        · rw [Finset.sum_insert (by simp [hab, haS]), Finset.sum_insert hbS, hs, ← add_assoc,
            ← hv, htwo]
  · intro x
    obtain ⟨y, rfl⟩ := W.mkQ_surjective x
    obtain ⟨T, hTB, hT3, hTy⟩ := hcov' y
    have hshift : ∀ z : V, W.mkQ (z + v) = W.mkQ z := fun z => by
      rw [map_add, (hker v).2 (Or.inr rfl), add_zero]
    have key : ∃ S : Finset V, S ⊆ B.erase a ∧ S.card ≤ 3 ∧ W.mkQ (∑ x ∈ S, x) = W.mkQ y := by
      by_cases haT : a ∈ T
      · have h1 := Finset.sum_erase_add T (fun x => x) haT
        by_cases hbT : b ∈ T
        · have hbT' : b ∈ T.erase a := Finset.mem_erase.2 ⟨fun h => hab h.symm, hbT⟩
          have h2 := Finset.sum_erase_add (T.erase a) (fun x => x) hbT'
          refine ⟨(T.erase a).erase b, (Finset.erase_subset _ _).trans
            (Finset.erase_subset_erase _ hTB), ?_, ?_⟩
          · exact (Finset.card_le_card ((Finset.erase_subset _ _).trans
              (Finset.erase_subset _ _))).trans hT3
          · rw [← hshift, ← hTy, ← h1, ← h2, hv]
            congr 1
            abel
        · have hbT' : b ∉ T.erase a := fun h => hbT (Finset.mem_of_mem_erase h)
          refine ⟨insert b (T.erase a), Finset.insert_subset
            (Finset.mem_erase.2 ⟨fun h => hab h.symm, hbB⟩)
            (Finset.erase_subset_erase _ hTB), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hbT', Finset.card_erase_of_mem haT]
            omega
          · rw [← hshift, Finset.sum_insert hbT', ← hTy, ← h1, hv]
            congr 1
            calc b + ∑ x ∈ T.erase a, x + (a + b) =
                (∑ x ∈ T.erase a, x + a) + (b + b) := by abel
              _ = ∑ x ∈ T.erase a, x + a := by rw [htwo, add_zero]
      · exact ⟨T, fun x hx => Finset.mem_erase.2 ⟨fun h => haT (h ▸ hx), hTB hx⟩, hT3,
          by rw [hTy]⟩
    obtain ⟨S, hS, hS3, hSy⟩ := key
    obtain ⟨U, hU, hU'⟩ := hpre S hS
    exact ⟨U, by omega, by rw [hU', hSy]⟩
  · obtain ⟨T, hTB, hT3, hTy⟩ := hcov' (a + b + c + d)
    let Q : Finset V := {a, b, c, d}
    have hQc : Q.card = 4 := hQ
    have hQs : ∑ x ∈ Q, x = a + b + c + d := by
      rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_pair hcd]
      abel
    have hU : ∑ x ∈ (Q \ T) ∪ (T \ Q), x = 0 := by
      rw [sum_symm htwo (fun x => x), hTy, hQs, htwo]
    have hdisj : Disjoint (Q \ T) (T \ Q) := Finset.disjoint_left.2 fun i hi hi' =>
      (Finset.mem_sdiff.1 hi).2 (Finset.mem_sdiff.1 hi').1
    have hcU : ((Q \ T) ∪ (T \ Q)).card = (Q \ T).card + (T \ Q).card :=
      Finset.card_union_of_disjoint hdisj
    have hc1 := Finset.card_sdiff_add_card_inter Q T
    have hc2 := Finset.card_sdiff_add_card_inter T Q
    rw [Finset.inter_comm T Q] at hc2
    have hUB : (Q \ T) ∪ (T \ Q) ⊆ B :=
      Finset.union_subset (Finset.sdiff_subset.trans hQB) (Finset.sdiff_subset.trans hTB)
    have h7 : ¬ ((Q \ T) ∪ (T \ Q)).card ≤ 6 := fun h => by
      refine hP _ hUB ?_ h hU
      rw [← Finset.card_pos, hcU]
      omega
    have hTc : T.card = 3 ∧ (Q ∩ T).card = 0 := by omega
    have hQT : Disjoint Q T := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      exact hTc.2
    have hn : ∀ x ∈ Q, x ∉ T := fun x hx => Finset.disjoint_left.1 hQT hx
    have haT := hn a (by simp [Q])
    have hcT := hn c (by simp [Q])
    have hdT := hn d (by simp [Q])
    obtain ⟨U, hU1, hU2⟩ := hpre (insert c (insert d T)) (by
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact Finset.mem_erase.2 ⟨fun h => hac h.symm, hcB⟩
      · exact Finset.mem_erase.2 ⟨fun h => had h.symm, hdB⟩
      · exact Finset.mem_erase.2 ⟨fun h => haT (h ▸ hx), hTB hx⟩)
    refine ⟨U, ?_, ?_⟩
    · rw [hU1, Finset.card_insert_of_notMem (by simp [hcd, hcT]),
        Finset.card_insert_of_notMem hdT, hTc.1]
    · rw [hU2, hker]
      right
      rw [Finset.sum_insert (by simp [hcd, hcT]), Finset.sum_insert hdT, hTy, hv]
      calc c + (d + (a + b + c + d)) = (a + b) + (c + c) + (d + d) := by abel
        _ = a + b := by rw [htwo, htwo, add_zero, add_zero]
  · rw [hcardQ]
    norm_num

end SmallMaximalSidon

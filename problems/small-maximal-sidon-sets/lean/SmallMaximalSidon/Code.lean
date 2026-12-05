import SmallMaximalSidon.General

set_option autoImplicit false

namespace SmallMaximalSidon

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {n : ℕ}

/-- The word with support `T`. -/
def ind (T : Finset (Fin n)) : Fin n → ZMod 2 := fun i => if i ∈ T then 1 else 0

theorem exists_ind (c : Fin n → ZMod 2) :
    ∃ T : Finset (Fin n), c = ind T ∧ T.card = hammingNorm c := by
  classical
  refine ⟨Finset.univ.filter fun i => c i ≠ 0, ?_, rfl⟩
  funext i
  have : ∀ a : ZMod 2, a = if a ≠ 0 then 1 else 0 := by decide
  simpa [ind] using this (c i)

theorem hammingNorm_ind (T : Finset (Fin n)) : hammingNorm (ind T) = T.card := by
  classical
  unfold hammingNorm ind
  congr 1
  ext i
  simp

theorem dist_eq (v c : Fin n → ZMod 2) : hammingDist v c = hammingNorm (v - c) := by
  unfold hammingDist hammingNorm
  congr 1
  ext i
  simp [sub_eq_zero]

/-- The syndrome map with columns `h`. -/
noncomputable def syndrome (h : Fin n → V) : (Fin n → ZMod 2) →ₗ[ZMod 2] V :=
  Fintype.linearCombination (ZMod 2) h

theorem syndrome_ind (h : Fin n → V) (T : Finset (Fin n)) :
    syndrome h (ind T) = ∑ i ∈ T, h i := by
  classical
  simp [syndrome, Fintype.linearCombination_apply, ind, ite_smul]

/-- A code with distance five and covering radius three from its columns. -/
theorem code_of_columns [Finite V] (h : Fin n → V)
    (H1 : ∀ T : Finset (Fin n), T.Nonempty → T.card ≤ 4 → ∑ i ∈ T, h i ≠ 0)
    (H2 : ∀ x : V, ∃ T : Finset (Fin n), T.card ≤ 3 ∧ ∑ i ∈ T, h i = x)
    (H3 : ∃ T : Finset (Fin n), T.card = 5 ∧ ∑ i ∈ T, h i = 0)
    (H4 : (n + 1) ^ 2 < Nat.card V) :
    LinearCodeExists n (Module.finrank (ZMod 2) V) 5 3 := by
  classical
  have hsurj : Function.Surjective (syndrome h) := fun x => by
    obtain ⟨T, -, hT⟩ := H2 x
    exact ⟨ind T, by rw [syndrome_ind, hT]⟩
  refine ⟨LinearMap.ker (syndrome h), ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker (syndrome h)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun] at h1
    omega
  · intro c hc hc0
    obtain ⟨T, rfl, hT⟩ := exists_ind c
    by_contra hlt
    rw [LinearMap.mem_ker, syndrome_ind] at hc
    have hne : T.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hc0 (by funext i; simp [ind])
    exact H1 T hne (by omega) hc
  · obtain ⟨T, hT, hs⟩ := H3
    refine ⟨ind T, by rw [LinearMap.mem_ker, syndrome_ind, hs], ?_, by rw [hammingNorm_ind, hT]⟩
    intro h0
    have := hammingNorm_ind T
    rw [h0, hammingNorm_zero] at this
    omega
  · intro v
    obtain ⟨T, hT, hs⟩ := H2 (syndrome h v)
    refine ⟨v - ind T, by rw [LinearMap.mem_ker, map_sub, syndrome_ind, hs, sub_self], ?_⟩
    rw [dist_eq, sub_sub_cancel, hammingNorm_ind]
    exact hT
  · by_contra hno
    push Not at hno
    let g : Option (Fin n) → V := fun o => o.elim 0 h
    have hg : Function.Surjective fun p : Option (Fin n) × Option (Fin n) => g p.1 + g p.2 := by
      intro x
      obtain ⟨v, rfl⟩ := hsurj x
      obtain ⟨c, hc, hd⟩ := hno v
      obtain ⟨T, hT, hcard⟩ := exists_ind (v - c)
      have hx : syndrome h v = ∑ i ∈ T, h i := by
        rw [← syndrome_ind, ← hT, map_sub, LinearMap.mem_ker.1 hc, sub_zero]
      rw [dist_eq, ← hcard] at hd
      rw [hx]
      rcases Nat.lt_or_ge T.card 1 with h0 | h0
      · have : T = ∅ := Finset.card_eq_zero.1 (by omega)
        exact ⟨(none, none), by simp [g, this]⟩
      · rcases Nat.lt_or_ge T.card 2 with h1 | h1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (by omega : T.card = 1)
          exact ⟨(some a, none), by simp [g]⟩
        · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (by omega : T.card = 2)
          exact ⟨(some a, some b), by simp [g, Finset.sum_pair hab]⟩
    have h1 := Nat.card_le_card_of_surjective _ hg
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Option (Fin n)), Fintype.card_option,
      Fintype.card_fin] at h1
    nlinarith

/-- The same for the nonzero elements of a Sidon set that contains zero and covers the space by
sums of three elements. -/
theorem code_of_sidon [Finite V] (A : Finset V) (h0 : (0 : V) ∈ A) (hA : IsSidon (A : Set V))
    (hc : ∀ x : V, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x = a + b + c)
    (h5 : ∃ T : Finset V, T ⊆ A ∧ (0 : V) ∉ T ∧ T.card = 5 ∧ ∑ x ∈ T, x = 0)
    (hn : A.card = n + 1) (hcard : (n + 1) ^ 2 < Nat.card V) :
    LinearCodeExists n (Module.finrank (ZMod 2) V) 5 3 := by
  classical
  have htwo : ∀ g : V, g + g = 0 := fun g => by
    rw [← two_smul (ZMod 2) g]
    have : (2 : ZMod 2) = 0 := by decide
    rw [this, zero_smul]
  have hB : (A.erase 0).card = n := by rw [Finset.card_erase_of_mem h0, hn]; rfl
  let e := ((A.erase 0).equivFinOfCardEq hB)
  let h : Fin n → V := fun i => (e.symm i : V)
  have hmem : ∀ i, h i ∈ A := fun i => (Finset.mem_erase.1 (e.symm i).2).2
  have hne : ∀ i, h i ≠ 0 := fun i => (Finset.mem_erase.1 (e.symm i).2).1
  have hinj : Function.Injective h := fun i j hij => e.symm.injective (Subtype.ext hij)
  have hsur : ∀ a ∈ A, a ≠ 0 → ∃ i, h i = a := fun a ha ha0 =>
    ⟨e ⟨a, Finset.mem_erase.2 ⟨ha0, ha⟩⟩, by simp [h]⟩
  refine code_of_columns h ?_ ?_ ?_ hcard
  · intro T hT h4 hs
    have hcases : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 := by
      have := hT.card_pos
      omega
    rcases hcases with h1 | h2 | h3 | h4
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
      exact hne a (by simpa using hs)
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
      rw [Finset.sum_pair hab] at hs
      refine hab (hinj ?_)
      calc h a = h a + (h b + h b) := by rw [htwo, add_zero]
        _ = h b := by rw [← add_assoc, hs, zero_add]
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
      have hs' : h a + h b = h c + 0 := by
        have h' : h a + h b + h c = 0 := by
          rw [← hs, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
        calc h a + h b = (h a + h b + h c) + h c := by rw [add_assoc, htwo, add_zero]
          _ = h c + 0 := by rw [h', zero_add, add_zero]
      rcases hA _ (hmem a) _ (hmem b) _ (hmem c) 0 h0 (fun h => hab (hinj h)) (hne c) hs' with
        h | h
      · exact hne b h.2
      · exact hne a h.1
    · obtain ⟨a, T', ha, rfl, hT'⟩ := Finset.card_eq_succ.1 h4
      obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.1 hT'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      have hs' : h a + h b = h c + h d := by
        have h' : h a + h b + (h c + h d) = 0 := by
          rw [← hs, Finset.sum_insert (by simp [ha]), Finset.sum_insert (by simp [hbc, hbd]),
            Finset.sum_pair hcd, add_assoc]
        calc h a + h b = (h a + h b + (h c + h d)) + (h c + h d) := by
              rw [add_assoc, htwo, add_zero]
          _ = h c + h d := by rw [h', zero_add]
      rcases hA _ (hmem a) _ (hmem b) _ (hmem c) _ (hmem d) (fun h => ha.1 (hinj h))
        (fun h => hcd (hinj h)) hs' with h | h
      · exact ha.2.1 (hinj h.1)
      · exact ha.2.2 (hinj h.1)
  · intro x
    have hone : ∀ a ∈ A, ∃ T : Finset (Fin n), T.card ≤ 1 ∧ ∑ i ∈ T, h i = a := fun a ha => by
      by_cases ha0 : a = 0
      · exact ⟨∅, by simp, by simp [ha0]⟩
      · obtain ⟨i, hi⟩ := hsur a ha ha0
        exact ⟨{i}, by simp, by simp [hi]⟩
    have hadd : ∀ S T : Finset (Fin n), ∃ U : Finset (Fin n), U.card ≤ S.card + T.card ∧
        ∑ i ∈ U, h i = ∑ i ∈ S, h i + ∑ i ∈ T, h i := fun S T => by
      refine ⟨(S \ T) ∪ (T \ S), (Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
          (Finset.card_le_card Finset.sdiff_subset)), ?_⟩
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
    obtain ⟨a, ha, b, hb, c, hcA, rfl⟩ := hc x
    obtain ⟨Ta, ha1, rfl⟩ := hone a ha
    obtain ⟨Tb, hb1, rfl⟩ := hone b hb
    obtain ⟨Tc, hc1, rfl⟩ := hone c hcA
    obtain ⟨U, hU, hU'⟩ := hadd Ta Tb
    obtain ⟨W, hW, hW'⟩ := hadd U Tc
    exact ⟨W, by omega, by rw [hW', hU']⟩
  · obtain ⟨T, hT, hT0, hT5, hs⟩ := h5
    have himg : (Finset.univ.filter fun i => h i ∈ T).image h = T := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        obtain ⟨i, rfl⟩ := hsur x (hT hx) (fun h => hT0 (h ▸ hx))
        exact ⟨i, hx, rfl⟩
    refine ⟨Finset.univ.filter fun i => h i ∈ T, ?_, ?_⟩
    · rw [← hT5]
      conv_rhs => rw [← himg]
      rw [Finset.card_image_of_injective _ hinj]
    · rw [← hs]
      conv_rhs => rw [← himg]
      rw [Finset.sum_image fun i _ j _ hij => hinj hij]

end SmallMaximalSidon

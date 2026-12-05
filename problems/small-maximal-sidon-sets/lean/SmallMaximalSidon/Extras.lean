import SmallMaximalSidon.Families

set_option autoImplicit false

namespace SmallMaximalSidon

section Order

variable {G : Type*} [AddCommGroup G]

/-- In a group of exponent two every point outside a maximal Sidon set is a sum of three of its
points. -/
theorem IsMaximalSidon.exists_sum (htwo : ∀ g : G, g + g = 0) {A : Set G} (hA : IsMaximalSidon A)
    {x : G} (hx : x ∉ A) : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x = a + b + c := by
  by_contra hno
  push Not at hno
  have key : ∀ y z w : G, y ∈ A → z ∈ A → w ∈ A → x + y = z + w → False := by
    intro y z w hy hz hw h
    refine hno z hz w hw y hy ?_
    rw [← h, add_assoc, htwo, add_zero]
  have hS : IsSidon (insert x A) := by
    intro a ha b hb c hc d hd hab hcd h
    rcases Set.mem_insert_iff.1 ha with ea | ha'
    · have hb' : b ∈ A := by
        rcases Set.mem_insert_iff.1 hb with eb | hb'
        · exact absurd (ea.trans eb.symm) hab
        · exact hb'
      rcases Set.mem_insert_iff.1 hc with ec | hc'
      · rw [ea, ec] at h
        exact Or.inl ⟨ea.trans ec.symm, add_left_cancel h⟩
      · rcases Set.mem_insert_iff.1 hd with ed | hd'
        · rw [ea, ed] at h
          exact Or.inr ⟨ea.trans ed.symm, add_left_cancel (h.trans (add_comm c x))⟩
        · rw [ea] at h
          exact (key b c d hb' hc' hd' h).elim
    · rcases Set.mem_insert_iff.1 hb with eb | hb'
      · rcases Set.mem_insert_iff.1 hc with ec | hc'
        · rw [eb, ec] at h
          exact Or.inr ⟨add_left_cancel ((add_comm x a).trans h), eb.trans ec.symm⟩
        · rcases Set.mem_insert_iff.1 hd with ed | hd'
          · rw [eb, ed] at h
            exact Or.inl ⟨add_right_cancel h, eb.trans ed.symm⟩
          · rw [eb] at h
            exact (key a c d ha' hc' hd' ((add_comm x a).trans h)).elim
      · rcases Set.mem_insert_iff.1 hc with ec | hc'
        · have hd' : d ∈ A := by
            rcases Set.mem_insert_iff.1 hd with ed | hd'
            · exact absurd (ec.trans ed.symm) hcd
            · exact hd'
          rw [ec] at h
          exact (key d a b hd' ha' hb' h.symm).elim
        · rcases Set.mem_insert_iff.1 hd with ed | hd'
          · rw [ed] at h
            exact (key c a b hc' ha' hb' ((add_comm x c).trans h.symm)).elim
          · exact hA.1 a ha' b hb' c hc' d hd' hab hcd h
  have hmem : x ∈ insert x A := Set.mem_insert x A
  rw [hA.2 _ hS (Set.subset_insert x A)] at hmem
  exact hx hmem

/-- The size of a maximal Sidon set is at least the cube root of the size of the group. -/
theorem IsMaximalSidon.card_le [Finite G] (htwo : ∀ g : G, g + g = 0) {A : Set G}
    (hA : IsMaximalSidon A) : Nat.card G ≤ A.ncard ^ 3 := by
  have hsurj : Function.Surjective fun p : A × A × A => (p.1 : G) + p.2.1 + p.2.2 := by
    intro x
    by_cases hx : x ∈ A
    · exact ⟨(⟨x, hx⟩, ⟨x, hx⟩, ⟨x, hx⟩), by simp only [htwo, zero_add]⟩
    · obtain ⟨a, ha, b, hb, c, hc, h⟩ := hA.exists_sum htwo hx
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), h.symm⟩
  have h := Nat.card_le_card_of_surjective _ hsurj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_coe_set_eq] at h
  calc Nat.card G ≤ A.ncard * (A.ncard * A.ncard) := h
    _ = A.ncard ^ 3 := by ring

end Order

section Sets

variable {F : Type*} [Field F] [CharP F 2] [Finite F]

/-- The union of the three curves without labels is a maximal Sidon set with `3 q - 2` points. -/
theorem curves_zero (hcube : Function.Bijective fun x : F => x ^ 3) :
    IsMaximalSidon (curves F (0 : Fin 0 → ZMod 2) 0 0) ∧
      (curves F (0 : Fin 0 → ZMod 2) 0 0).ncard + 2 = 3 * Nat.card F := by
  refine ⟨curves_maximal hcube htwo_label 0 0 0 fun g => Or.inl (Subsingleton.elim _ _), ?_⟩
  have h := ncard_curves (F := F) (0 : Fin 0 → ZMod 2) 0 0
  rwa [inter₁_eq (Or.inl rfl), inter₂₃_eq, Set.ncard_singleton, Set.ncard_singleton] at h

/-- With one label bit the union is a maximal Sidon set with `3 q - 1` points. -/
theorem curves_one (hcube : Function.Bijective fun x : F => x ^ 3) {t : F} (ht : t ≠ 0 ∧ t ≠ 1) :
    IsMaximalSidon (curves F (0 : Fin 1 → ZMod 2) 0 1) ∧
      (curves F (0 : Fin 1 → ZMod 2) 0 1).ncard + 1 = 3 * Nat.card F := by
  have hlab : ∀ g : Fin 1 → ZMod 2, g = 0 + 0 + 1 ∨ (g = 0 ∨ g = 0 ∨ g = 1) := by decide
  refine ⟨curves_maximal hcube htwo_label 0 0 1 fun g => (hlab g).imp id fun h => ⟨h, t, ht⟩, ?_⟩
  have h := ncard_curves (F := F) (0 : Fin 1 → ZMod 2) 0 1
  rwa [inter₁_eq (Or.inl rfl), inter₂₃_ne (by decide), Set.ncard_empty, Set.ncard_singleton,
    add_zero] at h

/-- With two label bits the union is a maximal Sidon set with `3 q` points. -/
theorem curves_two (hcube : Function.Bijective fun x : F => x ^ 3) {t : F} (ht : t ≠ 0 ∧ t ≠ 1) :
    IsMaximalSidon (curves F (0 : Fin 2 → ZMod 2) ![1, 0] ![0, 1]) ∧
      (curves F (0 : Fin 2 → ZMod 2) ![1, 0] ![0, 1]).ncard = 3 * Nat.card F := by
  have hlab : ∀ g : Fin 2 → ZMod 2, g = 0 + ![1, 0] + ![0, 1] ∨
      (g = 0 ∨ g = ![1, 0] ∨ g = ![0, 1]) := by decide
  refine ⟨curves_maximal hcube htwo_label 0 _ _ fun g => (hlab g).imp id fun h => ⟨h, t, ht⟩, ?_⟩
  have h := ncard_curves (F := F) (0 : Fin 2 → ZMod 2) ![1, 0] ![0, 1]
  rwa [inter₁_ne (by decide) (by decide), inter₂₃_ne (by decide), Set.ncard_empty, add_zero,
    add_zero] at h

end Sets

/-- For eight elements and two label bits no sum of one to six nonzero points vanishes. -/
theorem golay_configuration {T : Finset
    ((Fin 2 → ZMod 2) × GaloisField 2 3 × GaloisField 2 3 × GaloisField 2 3)}
    (hT : ∀ x ∈ T, x ≠ 0 ∧ x ∈ curves (GaloisField 2 3) (0 : Fin 2 → ZMod 2) ![1, 0] ![0, 1])
    (hne : T.Nonempty) (h6 : T.card ≤ 6) : ∑ x ∈ T, x ≠ 0 := by
  classical
  have hcard : Nat.card (GaloisField 2 3) = 2 ^ 3 := GaloisField.card 2 3 (by norm_num)
  have hcube := cube_bijective (F := GaloisField 2 3) 1 hcard
  obtain ⟨t, ht⟩ := exists_ne_zero_one (le_refl 3)
  have hlab : ∀ g : Fin 2 → ZMod 2, g = 0 + ![1, 0] + ![0, 1] ∨
      (g = 0 ∨ g = ![1, 0] ∨ g = ![0, 1]) := by decide
  have hfin : (curves (GaloisField 2 3) (0 : Fin 2 → ZMod 2) ![1, 0] ![0, 1]).Finite :=
    Set.toFinite _
  have htwo : ∀ g : (Fin 2 → ZMod 2) × GaloisField 2 3 × GaloisField 2 3 × GaloisField 2 3,
      g + g = 0 := fun g => by
    obtain ⟨a, b, c, d⟩ := g
    simp only [Prod.mk_add_mk, htwo_label, add_self', Prod.mk_zero_zero]
  have hA : hfin.toFinset.card = 24 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, (curves_two hcube ht).2, hcard]
    norm_num
  have hB : (hfin.toFinset.erase 0).card = 23 := by
    rw [Finset.card_erase_of_mem, hA]
    rw [Set.Finite.mem_toFinset, zero_eq]
    exact mem₁ 0 _ _ 0
  refine no_short_word htwo hB ?_ (fun x => ?_) T (fun x hx => Finset.mem_erase.2
    ⟨(hT x hx).1, hfin.mem_toFinset.2 (hT x hx).2⟩) hne h6
  · rw [card_space (by norm_num)]
    norm_num
  · obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := curves_cover hcube htwo_label 0 _ _
      (fun g => (hlab g).imp id fun h => ⟨h, t, ht⟩) x
    exact exists_subset_sum htwo (hfin.mem_toFinset.2 ha) (hfin.mem_toFinset.2 hb)
      (hfin.mem_toFinset.2 hc)

/-- The number of vectors in a ball of radius three. -/
def ball (n : ℕ) : ℕ := ∑ i ∈ Finset.range 4, n.choose i

theorem ball_eq (n : ℕ) : 6 * ball (n + 2) = (n + 2) ^ 3 + 5 * (n + 2) + 6 := by
  have h3 : 3 * (n + 2).choose 3 = n * (n + 2).choose 2 := by
    have := Nat.choose_succ_right_eq (n + 2) 2
    rw [Nat.add_sub_cancel] at this
    linarith
  have h4 : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
    have := Nat.choose_succ_right_eq (n + 2) 1
    rw [Nat.choose_one_right, show n + 2 - 1 = n + 1 from rfl] at this
    linarith
  simp only [ball, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right]
  nlinarith

theorem ball_cast (n : ℕ) : (ball (n + 2) : ℝ) =
    (((n : ℝ) + 2) ^ 3 + 5 * ((n : ℝ) + 2) + 6) / 6 := by
  have h : ((6 * ball (n + 2) : ℕ) : ℝ) = (((n + 2) ^ 3 + 5 * (n + 2) + 6 : ℕ) : ℝ) := by
    rw [ball_eq]
  push_cast at h
  linarith

/-- The densities of the form `β(3 q - c) / (d q³)` tend to `27 / (6 d)`. -/
theorem tendsto_density (c : ℕ) (hc : c ≤ 3) (d : ℝ) (hd : 0 < d) :
    Filter.Tendsto (fun q : ℕ => (ball (3 * q - c) : ℝ) / (d * (q : ℝ) ^ 3)) Filter.atTop
      (nhds (27 / (6 * d))) := by
  have hinv : Filter.Tendsto (fun q : ℕ => ((q : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have hlim : Filter.Tendsto (fun q : ℕ => ((3 - c * ((q : ℝ))⁻¹) ^ 3 +
      5 * (3 - c * ((q : ℝ))⁻¹) * ((q : ℝ))⁻¹ ^ 2 + 6 * ((q : ℝ))⁻¹ ^ 3) / (6 * d)) Filter.atTop
      (nhds (((3 - c * 0) ^ 3 + 5 * (3 - c * 0) * 0 ^ 2 + 6 * 0 ^ 3) / (6 * d))) := by
    refine Filter.Tendsto.div_const ?_ _
    have h1 : Filter.Tendsto (fun q : ℕ => 3 - (c : ℝ) * ((q : ℝ))⁻¹) Filter.atTop
        (nhds (3 - c * 0)) := tendsto_const_nhds.sub (hinv.const_mul _)
    exact ((h1.pow 3).add ((h1.const_mul 5).mul (hinv.pow 2))).add ((hinv.pow 3).const_mul 6)
  have hval : ((3 - (c : ℝ) * 0) ^ 3 + 5 * (3 - (c : ℝ) * 0) * 0 ^ 2 + 6 * 0 ^ 3) / (6 * d) =
      27 / (6 * d) := by norm_num
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with q hq
  obtain ⟨n, hn⟩ : ∃ n, 3 * q - c = n + 2 := ⟨3 * q - c - 2, by omega⟩
  have hn' : (n : ℝ) + 2 = 3 * q - c := by
    have : n + 2 + c = 3 * q := by omega
    have h' : ((n + 2 + c : ℕ) : ℝ) = ((3 * q : ℕ) : ℝ) := by rw [this]
    push_cast at h'
    linarith
  have hq0 : (q : ℝ) ≠ 0 := by
    have : q ≠ 0 := by omega
    exact_mod_cast this
  rw [hn, ball_cast, hn']
  field_simp

/-- The limits along the powers of two. -/
theorem tendsto_density_pow (c : ℕ) (hc : c ≤ 3) (s : ℕ) :
    Filter.Tendsto (fun k : ℕ => (ball (3 * 2 ^ k - c) : ℝ) / 2 ^ (3 * k + s)) Filter.atTop
      (nhds (27 / (6 * 2 ^ s))) := by
  have h := (tendsto_density c hc (2 ^ s) (by positivity)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ)))
  refine h.congr fun k => ?_
  have h2 : (2 : ℝ) ^ (3 * k + s) = 2 ^ s * (2 ^ k) ^ 3 := by
    rw [pow_add, mul_comm 3 k, pow_mul, mul_comm]
  simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat, h2]

/-- The covering density of the codes of `StatementStruik`, `m = k + 1`. -/
theorem density_struik : Filter.Tendsto
    (fun k : ℕ => (ball (3 * 2 ^ k - 2) : ℝ) / 2 ^ (3 * k + 1)) Filter.atTop (nhds (9 / 4)) := by
  have := tendsto_density_pow 2 (by norm_num) 1
  norm_num at this ⊢
  exact this

/-- The covering density of the codes of `StatementThree`. -/
theorem density_three : Filter.Tendsto
    (fun k : ℕ => (ball (3 * 2 ^ k - 3) : ℝ) / 2 ^ (3 * k + 0)) Filter.atTop (nhds (9 / 2)) := by
  have := tendsto_density_pow 3 (by norm_num) 0
  norm_num at this ⊢
  exact this

/-- The covering density of the codes of `StatementFive`. -/
theorem density_five : Filter.Tendsto
    (fun k : ℕ => (ball (3 * 2 ^ k - 1) : ℝ) / 2 ^ (3 * k + 2)) Filter.atTop (nhds (9 / 8)) := by
  have := tendsto_density_pow 1 (by norm_num) 2
  norm_num at this ⊢
  exact this

/-- The length of `StatementFive` for `m = k + 8`, that is redundancy `3 k + 26`. -/
theorem length_five (k : ℕ) : 3 * 2 ^ (k + 8) - 1 = 768 * 2 ^ k - 1 := by
  rw [pow_add]
  congr 1
  ring

end SmallMaximalSidon

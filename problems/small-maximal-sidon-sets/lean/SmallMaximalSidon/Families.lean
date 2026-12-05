import SmallMaximalSidon.Golay
import SmallMaximalSidon.Main

set_option autoImplicit false

namespace SmallMaximalSidon

section Cardinality

variable {F : Type*} [Field F] {L : Type*}

theorem inter₂₃_eq (l : L) :
    Set.range (p₂ (F := F) l) ∩ Set.range (p₃ (F := F) l) = {p₂ l 0} := by
  ext a
  constructor
  · rintro ⟨⟨x, rfl⟩, y, hy⟩
    rw [((eq₃₂ _ _ _ _).1 hy).2.2]
    rfl
  · rintro rfl
    exact ⟨⟨0, rfl⟩, 0, (eq₃₂ _ _ _ _).2 ⟨rfl, rfl, rfl⟩⟩

theorem inter₂₃_ne {l₂ l₃ : L} (h : l₂ ≠ l₃) :
    Set.range (p₂ (F := F) l₂) ∩ Set.range (p₃ (F := F) l₃) = ∅ := by
  ext a
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨x, rfl⟩ ⟨y, hy⟩
  exact h ((eq₃₂ _ _ _ _).1 hy).1.symm

theorem inter₁_eq {l₁ l₂ l₃ : L} (h : l₁ = l₂ ∨ l₁ = l₃) :
    Set.range (p₁ (F := F) l₁) ∩ (Set.range (p₂ (F := F) l₂) ∪ Set.range (p₃ (F := F) l₃)) =
      {p₁ l₁ 0} := by
  ext a
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩ | ⟨y, hy⟩⟩
    · rw [((eq₂₁ _ _ _ _).1 hy).2.2]
      rfl
    · rw [((eq₃₁ _ _ _ _).1 hy).2.2]
      rfl
  · rintro rfl
    refine ⟨⟨0, rfl⟩, ?_⟩
    rcases h with rfl | rfl
    · exact Or.inl ⟨0, (eq₂₁ _ _ _ _).2 ⟨rfl, rfl, rfl⟩⟩
    · exact Or.inr ⟨0, (eq₃₁ _ _ _ _).2 ⟨rfl, rfl, rfl⟩⟩

theorem inter₁_ne {l₁ l₂ l₃ : L} (h₂ : l₁ ≠ l₂) (h₃ : l₁ ≠ l₃) :
    Set.range (p₁ (F := F) l₁) ∩ (Set.range (p₂ (F := F) l₂) ∪ Set.range (p₃ (F := F) l₃)) =
      ∅ := by
  ext a
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_range, Set.mem_empty_iff_false, iff_false,
    not_and]
  rintro ⟨x, rfl⟩ (⟨y, hy⟩ | ⟨y, hy⟩)
  · exact h₂ ((eq₂₁ _ _ _ _).1 hy).1.symm
  · exact h₃ ((eq₃₁ _ _ _ _).1 hy).1.symm

omit [Field F] in
theorem ncard_range [Finite F] {f : F → L × F × F × F} (hf : Function.Injective f) :
    (Set.range f).ncard = Nat.card F := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ]

theorem ncard_curves [Finite F] [Finite L] (l₁ l₂ l₃ : L) :
    (curves F l₁ l₂ l₃).ncard +
      (Set.range (p₁ (F := F) l₁) ∩
        (Set.range (p₂ (F := F) l₂) ∪ Set.range (p₃ (F := F) l₃))).ncard +
      (Set.range (p₂ (F := F) l₂) ∩ Set.range (p₃ (F := F) l₃)).ncard = 3 * Nat.card F := by
  have h1 := Set.ncard_union_add_ncard_inter (Set.range (p₁ (F := F) l₁))
    (Set.range (p₂ (F := F) l₂) ∪ Set.range (p₃ (F := F) l₃)) (Set.toFinite _) (Set.toFinite _)
  have h2 := Set.ncard_union_add_ncard_inter (Set.range (p₂ (F := F) l₂))
    (Set.range (p₃ (F := F) l₃)) (Set.toFinite _) (Set.toFinite _)
  rw [ncard_range fun x y h => ((eq₁₁ _ _ _ _).1 h).2] at h1
  rw [ncard_range fun x y h => ((eq₂₂ _ _ _ _).1 h).2,
    ncard_range fun x y h => ((eq₃₃ _ _ _ _).1 h).2] at h2
  unfold curves
  omega

theorem zero_eq [AddCommGroup L] : (0 : L × F × F × F) = p₁ 0 0 := by
  unfold p₁
  rw [zero_pow (by norm_num)]
  rfl

theorem two_pow (m s : ℕ) : 2 ^ (3 * m + s) = 2 ^ s * (2 ^ m) ^ 3 := by
  rw [pow_add, mul_comm 3 m, pow_mul, mul_comm]

end Cardinality

section Code

variable {F : Type*} [Field F] [CharP F 2] [Finite F] [Module (ZMod 2) F] {s : ℕ}

theorem htwo_label (g : Fin s → ZMod 2) : g + g = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero _

/-- The code whose columns are the nonzero points of the three curves. -/
theorem code_of_curves (hcube : Function.Bijective fun x : F => x ^ 3) (l₂ l₃ : Fin s → ZMod 2)
    (hl : ∀ g : Fin s → ZMod 2, g = 0 + l₂ + l₃ ∨
      ((g = 0 ∨ g = l₂ ∨ g = l₃) ∧ ∃ t : F, t ≠ 0 ∧ t ≠ 1)) {n : ℕ}
    (l : List ((Fin s → ZMod 2) × F × F × F)) (hn : l.Nodup) (h5 : l.length = 5)
    (ha : ∀ x ∈ l, x ∈ curves F 0 l₂ l₃) (h0 : (0 : (Fin s → ZMod 2) × F × F × F) ∉ l)
    (hs : l.sum = 0) (hc : (curves F (0 : Fin s → ZMod 2) l₂ l₃).ncard = n + 1)
    (hcard : (n + 1) ^ 2 < Nat.card ((Fin s → ZMod 2) × F × F × F)) :
    LinearCodeExists n (Module.finrank (ZMod 2) ((Fin s → ZMod 2) × F × F × F)) 5 3 := by
  classical
  have hfin : (curves F (0 : Fin s → ZMod 2) l₂ l₃).Finite := Set.toFinite _
  refine code_of_sidon hfin.toFinset ?_ ?_ ?_ ?_ ?_ hcard
  · rw [Set.Finite.mem_toFinset]
    rw [zero_eq]
    exact mem₁ 0 l₂ l₃ 0
  · rw [Set.Finite.coe_toFinset]
    exact curves_sidon hcube.1 0 l₂ l₃
  · intro x
    simp only [Set.Finite.mem_toFinset]
    exact curves_cover hcube htwo_label 0 l₂ l₃ hl x
  · exact five_points l hn h5 (fun x hx => hfin.mem_toFinset.2 (ha x hx)) h0 hs
  · rw [← Set.ncard_eq_toFinset_card _ hfin, hc]

end Code

/-- The field, its cardinality and the labels. -/
theorem finrank_space {m s : ℕ} (hm : m ≠ 0) : Module.finrank (ZMod 2)
    ((Fin s → ZMod 2) × GaloisField 2 m × GaloisField 2 m × GaloisField 2 m) = 3 * m + s := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    GaloisField.finrank 2 hm, Module.finrank_fin_fun]
  ring

theorem card_space {m s : ℕ} (hm : m ≠ 0) :
    Nat.card ((Fin s → ZMod 2) × GaloisField 2 m × GaloisField 2 m × GaloisField 2 m) =
      2 ^ (3 * m + s) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_space hm, Nat.card_zmod]

theorem exists_ne_zero_one {m : ℕ} (hm : 3 ≤ m) : ∃ t : GaloisField 2 m, t ≠ 0 ∧ t ≠ 1 := by
  by_contra hno
  push Not at hno
  have hsub : (Set.univ : Set (GaloisField 2 m)) ⊆ {0, 1} := fun t _ => by
    by_cases h : t = 0
    · exact Or.inl h
    · exact Or.inr (hno t h)
  have h1 := Set.ncard_le_ncard hsub
  rw [Set.ncard_univ, GaloisField.card 2 m (by omega), Set.ncard_pair zero_ne_one] at h1
  have h2 : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

/-- Five distinct nonzero points of the three curves with equal labels and vanishing sum. -/
theorem mixed_list {F : Type*} [Field F] [CharP F 2] {L : Type*} [AddCommGroup L]
    (hcube : Function.Bijective fun x : F => x ^ 3) {t : F} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    ∃ l : List (L × F × F × F), l.Nodup ∧ l.length = 5 ∧ (∀ x ∈ l, x ∈ curves F (0 : L) 0 0) ∧
      0 ∉ l ∧ l.sum = 0 := by
  obtain ⟨p, q, hp, hq, hpq, hp1, hq1, hpq1, hprod⟩ :=
    five_mixed hcube.2 (no_root hcube.1) h0 h1
  refine ⟨[p₁ 0 (1 + q), p₁ 0 (1 + p + q), p₁ 0 (1 + p), p₂ 0 1, p₃ 0 1], ?_, rfl, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true, eq₁₁, eq₁₂, eq₁₃, eq₂₃, true_and, one_ne_zero,
      and_false]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> clear hprod <;> grind
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact mem₁ 0 0 0 _
    · exact mem₁ 0 0 0 _
    · exact mem₁ 0 0 0 _
    · exact mem₂ 0 0 0 _
    · exact mem₃ 0 0 0 _
  · rw [zero_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, eq₁₁, eq₁₂, eq₁₃, true_and,
      one_ne_zero, and_false]
    refine ⟨?_, ?_, ?_⟩ <;> clear hprod <;> grind
  · simp only [List.sum_cons, List.sum_nil, p₁, p₂, p₃, Prod.mk_add_mk, add_zero, zero_add,
      Prod.mk_eq_zero]
    refine ⟨trivial, ?_, ?_, ?_⟩
    · clear hprod; grind
    · clear hprod; grind
    · grind

/-- Redundancy `3 m`. -/
theorem main_three : StatementThree := by
  rintro m hm3 ⟨j, rfl⟩
  have hm : 2 * j + 1 ≠ 0 := by omega
  have hcard : Nat.card (GaloisField 2 (2 * j + 1)) = 2 ^ (2 * j + 1) := GaloisField.card 2 _ hm
  have hcube := cube_bijective j hcard
  obtain ⟨t, h0, h1⟩ := exists_ne_zero_one hm3
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ (2 * j + 1) = 8 + k :=
    Nat.exists_eq_add_of_le (Nat.pow_le_pow_right (by norm_num) hm3 : 2 ^ 3 ≤ _)
  obtain ⟨l, hn, h5, ha, hz, hs⟩ := mixed_list (L := Fin 0 → ZMod 2) hcube h0 h1
  have h := code_of_curves (s := 0) hcube 0 0 (fun g => Or.inl (Subsingleton.elim _ _))
    (n := 3 * 2 ^ (2 * j + 1) - 3) l hn h5 ha hz hs ?_ ?_
  · rwa [finrank_space hm, add_zero] at h
  · have h1 := ncard_curves (F := GaloisField 2 (2 * j + 1)) (0 : Fin 0 → ZMod 2) 0 0
    rw [inter₁_eq (Or.inl rfl), inter₂₃_eq, Set.ncard_singleton, Set.ncard_singleton, hcard,
      hk] at h1
    rw [hk]
    omega
  · rw [card_space hm, two_pow, hk]
    have : 3 * (8 + k) - 3 + 1 = 22 + 3 * k := by omega
    rw [this]
    nlinarith [sq_nonneg k, Nat.zero_le (k ^ 3)]

/-- Points of the first curve give words of weight five over a field with more than eight
elements. -/
theorem single_list {m s : ℕ} (hm : 5 ≤ m)
    (hcube : Function.Bijective fun x : GaloisField 2 m => x ^ 3) (l₂ l₃ : Fin s → ZMod 2) :
    ∃ l : List ((Fin s → ZMod 2) × GaloisField 2 m × GaloisField 2 m × GaloisField 2 m),
      l.Nodup ∧ l.length = 5 ∧ (∀ x ∈ l, x ∈ curves (GaloisField 2 m) 0 l₂ l₃) ∧ 0 ∉ l ∧
        l.sum = 0 := by
  have hcard : 8 < Nat.card (GaloisField 2 m) := by
    rw [GaloisField.card 2 m (by omega)]
    have : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  obtain ⟨l, hn, h5, h0, hs, hc⟩ := five_single hcube.2 hcard
  refine ⟨l.map (p₁ 0), hn.map fun x y h => ((eq₁₁ _ _ _ _).1 h).2, by rw [List.length_map, h5],
    ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact mem₁ 0 l₂ l₃ y
  · intro h
    obtain ⟨y, hy, hy'⟩ := List.mem_map.1 h
    rw [zero_eq] at hy'
    exact h0 (((eq₁₁ _ _ _ _).1 hy').2 ▸ hy)
  · rw [sum_map_p₁, hs, hc]
    rfl

/-- Redundancy `3 m + 2`. -/
theorem main_five : StatementFive := by
  rintro m hm5 ⟨j, rfl⟩
  have hm : 2 * j + 1 ≠ 0 := by omega
  have hcard : Nat.card (GaloisField 2 (2 * j + 1)) = 2 ^ (2 * j + 1) := GaloisField.card 2 _ hm
  have hcube := cube_bijective j hcard
  obtain ⟨t, ht⟩ := exists_ne_zero_one (by omega : 3 ≤ 2 * j + 1)
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ (2 * j + 1) = 8 + k :=
    Nat.exists_eq_add_of_le (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 3 ≤ _)
  obtain ⟨l, hn, h5, ha, h0, hs⟩ := single_list hm5 hcube ![1, 0] ![0, 1]
  have hlab : ∀ g : Fin 2 → ZMod 2, g = 0 + ![1, 0] + ![0, 1] ∨
      (g = 0 ∨ g = ![1, 0] ∨ g = ![0, 1]) := by decide
  have h := code_of_curves (s := 2) hcube ![1, 0] ![0, 1]
    (fun g => (hlab g).imp id fun h => ⟨h, t, ht⟩) (n := 3 * 2 ^ (2 * j + 1) - 1)
    l hn h5 ha h0 hs ?_ ?_
  · rwa [finrank_space hm] at h
  · have h1 := ncard_curves (F := GaloisField 2 (2 * j + 1)) (0 : Fin 2 → ZMod 2) ![1, 0] ![0, 1]
    rw [inter₁_ne (by decide) (by decide), inter₂₃_ne (by decide), Set.ncard_empty, hcard,
      hk] at h1
    rw [hk]
    omega
  · rw [card_space hm, two_pow, hk]
    have : 3 * (8 + k) - 1 + 1 = 24 + 3 * k := by omega
    rw [this]
    nlinarith [sq_nonneg k, Nat.zero_le (k ^ 3)]

/-- The linear codes of Struik's remark. -/
theorem main_struik : StatementStruik := by
  intro m hm4 hme
  by_cases hm : m = 4
  · subst hm
    have hcard : Nat.card (GaloisField 2 3) = 2 ^ 3 := GaloisField.card 2 3 (by norm_num)
    have hcube := cube_bijective (F := GaloisField 2 3) 1 hcard
    obtain ⟨t, ht⟩ := exists_ne_zero_one (le_refl 3)
    have hlab : ∀ g : Fin 2 → ZMod 2, g = 0 + ![1, 0] + ![0, 1] ∨
        (g = 0 ∨ g = ![1, 0] ∨ g = ![0, 1]) := by decide
    have hfin : (curves (GaloisField 2 3) (0 : Fin 2 → ZMod 2) ![1, 0] ![0, 1]).Finite :=
      Set.toFinite _
    have h := golay_quotient (A := hfin.toFinset) ?_ ?_ (finrank_space (by norm_num)) ?_
    · exact h
    · rw [Set.Finite.mem_toFinset]
      rw [zero_eq]
      exact mem₁ 0 _ _ 0
    · rw [← Set.ncard_eq_toFinset_card _ hfin]
      have h1 := ncard_curves (F := GaloisField 2 3) (0 : Fin 2 → ZMod 2) ![1, 0] ![0, 1]
      rw [inter₁_ne (by decide) (by decide), inter₂₃_ne (by decide), Set.ncard_empty,
        hcard] at h1
      omega
    · intro x
      simp only [Set.Finite.mem_toFinset]
      exact curves_cover hcube htwo_label 0 _ _ (fun g => (hlab g).imp id fun h => ⟨h, t, ht⟩) x
  · obtain ⟨i, hi⟩ := hme
    obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 + 1 := ⟨i - 1, by omega⟩
    have hm0 : 2 * j + 1 ≠ 0 := by omega
    have hcard : Nat.card (GaloisField 2 (2 * j + 1)) = 2 ^ (2 * j + 1) :=
      GaloisField.card 2 _ hm0
    have hcube := cube_bijective j hcard
    obtain ⟨t, ht⟩ := exists_ne_zero_one (by omega : 3 ≤ 2 * j + 1)
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ (2 * j + 1) = 8 + k :=
      Nat.exists_eq_add_of_le (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 3 ≤ _)
    obtain ⟨l, hn, h5, ha, h0, hs⟩ := single_list (by omega : 5 ≤ 2 * j + 1) hcube
      (0 : Fin 1 → ZMod 2) 1
    have hlab : ∀ g : Fin 1 → ZMod 2, g = 0 + 0 + 1 ∨ (g = 0 ∨ g = 0 ∨ g = 1) := by decide
    have hlen : 2 ^ (2 * j + 1 + 1) + 2 ^ (2 * j + 1 + 1 - 1) - 2 = 3 * 2 ^ (2 * j + 1) - 2 := by
      rw [Nat.add_sub_cancel, pow_succ 2 (2 * j + 1)]
      omega
    have hred : 3 * (2 * j + 1 + 1) - 2 = 3 * (2 * j + 1) + 1 := by omega
    rw [hlen, hred, ← finrank_space (s := 1) hm0]
    refine code_of_curves (s := 1) hcube 0 1
      (fun g => (hlab g).imp id fun h => ⟨h, t, ht⟩) l hn h5 ha h0 hs ?_ ?_
    · have h1 := ncard_curves (F := GaloisField 2 (2 * j + 1)) (0 : Fin 1 → ZMod 2) 0 1
      rw [inter₁_eq (Or.inl rfl), inter₂₃_ne (by decide), Set.ncard_empty, Set.ncard_singleton,
        hcard, hk] at h1
      rw [hk]
      omega
    · rw [card_space hm0, two_pow, hk]
      have : 3 * (8 + k) - 2 + 1 = 23 + 3 * k := by omega
      rw [this]
      nlinarith [sq_nonneg k, Nat.zero_le (k ^ 3)]

end SmallMaximalSidon

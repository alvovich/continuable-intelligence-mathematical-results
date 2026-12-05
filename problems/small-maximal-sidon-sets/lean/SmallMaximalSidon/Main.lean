import SmallMaximalSidon.Cover

set_option autoImplicit false

namespace SmallMaximalSidon

section Counting

variable {G : Type*} [AddCommGroup G]

/-- A Sidon set with `n` elements satisfies `n (n - 1) ≤ 2 |G|`. -/
theorem IsSidon.card_mul_le [Fintype G] {A : Finset G}
    (hA : IsSidon (A : Set G)) : A.card * A.card - A.card ≤ 2 * Fintype.card G := by
  classical
  have h1 : A.offDiag.card ≤ 2 * (A.offDiag.image fun p => p.1 + p.2).card := by
    refine Finset.card_le_mul_card_image _ 2 fun g hg => ?_
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := Finset.mem_image.1 hg
    rw [Finset.mem_offDiag] at hcd
    have hsub : (A.offDiag.filter fun p => p.1 + p.2 = c + d) ⊆ {(c, d), (d, c)} := by
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_filter, Finset.mem_offDiag] at hab
      obtain ⟨⟨ha, hb, hne⟩, hsum⟩ := hab
      rcases hA a ha b hb c hcd.1 d hcd.2.1 hne hcd.2.2 hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have h2 : (A.offDiag.image fun p => p.1 + p.2).card ≤ Fintype.card G := Finset.card_le_univ _
  rw [Finset.offDiag_card] at h1
  omega

/-- A finite group has a maximal Sidon set. -/
theorem exists_isMaximalSidon [Finite G] : ∃ A : Set G, IsMaximalSidon A := by
  have h0 : IsSidon (∅ : Set G) := fun a ha => ha.elim
  obtain ⟨A, -, hA⟩ := (Set.toFinite {S : Set G | IsSidon S}).exists_le_maximal h0
  exact ⟨A, hA.1, fun B hB hAB => Set.Subset.antisymm (hA.2 hB hAB) hAB⟩

end Counting

/-- Cubing is bijective on a field with `2 ^ (2 j + 1)` elements. -/
theorem cube_bijective {F : Type*} [Field F] [Finite F] (j : ℕ)
    (h : Nat.card F = 2 ^ (2 * j + 1)) : Function.Bijective fun x : F => x ^ 3 := by
  classical
  have := Fintype.ofFinite F
  refine Finite.injective_iff_bijective.1 fun a b hab => ?_
  have hab' : a ^ 3 = b ^ 3 := hab
  by_cases hb : b = 0
  · subst hb
    simpa using hab'
  · have h1 : (a / b) ^ 3 = 1 := by
      rw [div_pow, hab', div_self (pow_ne_zero 3 hb)]
    have ha : a / b ≠ 0 := by
      intro h0
      rw [h0] at h1
      norm_num at h1
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 ^ (2 * j + 1) = 3 * k + 2 := by
      induction j with
      | zero => exact ⟨0, rfl⟩
      | succ j ih =>
        refine ⟨(2 ^ (2 * (j + 1) + 1) - 2) / 3, ?_⟩
        have h4 : 2 ^ (2 * (j + 1) + 1) % 3 = 2 := by
          rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
          norm_num
        omega
    have h2 : (a / b) ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one _ ha
    rw [← Nat.card_eq_fintype_card, h, hk] at h2
    have h3 : 3 * k + 2 - 1 = 3 * k + 1 := rfl
    rw [h3, pow_succ, pow_mul, h1, one_pow, one_mul] at h2
    exact (div_eq_one_iff_eq hb).1 h2

/-- The curves have at most `3 |F|` points. -/
theorem ncard_curves_le {F : Type*} [Field F] [Finite F] {L : Type*} [AddCommGroup L]
    (l₁ l₂ l₃ : L) : (curves F l₁ l₂ l₃).ncard ≤ 3 * Nat.card F := by
  have hr : ∀ f : F → L × F × F × F, (Set.range f).ncard ≤ Nat.card F := fun f => by
    rw [← Set.image_univ, ← Set.ncard_univ]
    exact Set.ncard_image_le
  have h1 := Set.ncard_union_le (Set.range (p₁ (F := F) l₁))
    (Set.range (p₂ (F := F) l₂) ∪ Set.range (p₃ (F := F) l₃))
  have h2 := Set.ncard_union_le (Set.range (p₂ (F := F) l₂)) (Set.range (p₃ (F := F) l₃))
  have h3 := hr (p₁ l₁)
  have h4 := hr (p₂ l₂)
  have h5 := hr (p₃ l₃)
  unfold curves
  omega

/-- Transport to coordinates. -/
theorem transfer {m s : ℕ} (hm : m ≠ 0)
    {S : Set ((Fin s → ZMod 2) × GaloisField 2 m × GaloisField 2 m × GaloisField 2 m)}
    (hS : IsMaximalSidon S) :
    ∃ A : Finset (Fin (3 * m + s) → ZMod 2),
      IsMaximalSidon (A : Set (Fin (3 * m + s) → ZMod 2)) ∧ A.card = S.ncard := by
  have hf : Module.finrank (ZMod 2)
      ((Fin s → ZMod 2) × GaloisField 2 m × GaloisField 2 m × GaloisField 2 m) =
      Module.finrank (ZMod 2) (Fin (3 * m + s) → ZMod 2) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      GaloisField.finrank 2 hm, Module.finrank_fin_fun, Module.finrank_fin_fun]
    ring
  let e := LinearEquiv.ofFinrankEq _ _ hf
  have hfin : (e.toAddEquiv '' S).Finite := Set.toFinite _
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact hS.image e.toAddEquiv
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact Set.ncard_image_of_injective S e.toAddEquiv.injective

/-- The main case: `r = 3 m + s` with `m` odd and `s ≤ 2`, `m ≠ 1` if `s ≠ 0`. -/
theorem odd_case (j s : ℕ) (hs : s < 3) (hj : s = 0 ∨ j ≠ 0) :
    ∃ A : Finset (Fin (3 * (2 * j + 1) + s) → ZMod 2),
      IsMaximalSidon (A : Set (Fin (3 * (2 * j + 1) + s) → ZMod 2)) ∧
        A.card ≤ 3 * 2 ^ (2 * j + 1) := by
  have hm : 2 * j + 1 ≠ 0 := by omega
  let F := GaloisField 2 (2 * j + 1)
  have hcard : Nat.card F = 2 ^ (2 * j + 1) := GaloisField.card 2 _ hm
  have hcube : Function.Bijective fun x : F => x ^ 3 := cube_bijective j hcard
  have htwo : ∀ g : Fin s → ZMod 2, g + g = 0 := fun g => by
    ext i
    exact CharTwo.add_self_eq_zero _
  have ht : s ≠ 0 → ∃ t : F, t ≠ 0 ∧ t ≠ 1 := by
    intro h0
    by_contra hno
    push Not at hno
    have hsub : (Set.univ : Set F) ⊆ {0, 1} := fun t _ => by
      by_cases h : t = 0
      · exact Or.inl h
      · exact Or.inr (hno t h)
    have h1 := Set.ncard_le_ncard hsub
    rw [Set.ncard_univ, hcard, Set.ncard_pair zero_ne_one] at h1
    have h2 : 2 ^ (1 + 1) ≤ 2 ^ (2 * j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have key : ∃ l₁ l₂ l₃ : Fin s → ZMod 2, ∀ g : Fin s → ZMod 2, g = l₁ + l₂ + l₃ ∨
      ((g = l₁ ∨ g = l₂ ∨ g = l₃) ∧ s ≠ 0) := by
    interval_cases s
    · exact ⟨0, 0, 0, fun g => Or.inl (Subsingleton.elim _ _)⟩
    · exact ⟨0, 0, 1, by decide⟩
    · exact ⟨0, ![1, 0], ![0, 1], by decide⟩
  obtain ⟨l₁, l₂, l₃, hl⟩ := key
  obtain ⟨A, hA, hc⟩ := transfer hm (curves_maximal (F := F) hcube htwo l₁ l₂ l₃ fun g =>
    (hl g).imp id fun h => ⟨h.1, ht h.2⟩)
  refine ⟨A, hA, ?_⟩
  rw [hc, ← hcard]
  exact ncard_curves_le l₁ l₂ l₃

/-- The two remaining small dimensions, where every maximal Sidon set is small enough. -/
theorem small_case (r : ℕ) (hr : r = 4 ∨ r = 5) :
    ∃ A : Finset (Fin r → ZMod 2),
      IsMaximalSidon (A : Set (Fin r → ZMod 2)) ∧ A.card ^ 3 ≤ 27 * 2 ^ r := by
  classical
  obtain ⟨S, hS⟩ := exists_isMaximalSidon (G := Fin r → ZMod 2)
  have hfin : S.Finite := Set.toFinite S
  refine ⟨hfin.toFinset, by rwa [Set.Finite.coe_toFinset], ?_⟩
  have h := IsSidon.card_mul_le (A := hfin.toFinset) (by
    rw [Set.Finite.coe_toFinset]
    exact hS.1)
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  generalize hfin.toFinset.card = n at h ⊢
  have hn : n ≤ 9 := by
    by_contra hn
    have h1 : 10 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    rcases hr with rfl | rfl <;> omega
  rcases hr with rfl | rfl <;> interval_cases n <;> omega

/-- For `r` congruent to 3, 4 or 5 modulo 6 there is a maximal Sidon set of size at most
`3 · 2^(r/3)` in `F₂ʳ`. -/
theorem main_sidon : StatementSidon := by
  intro r hr
  by_cases hsmall : r = 4 ∨ r = 5
  · exact small_case r hsmall
  · obtain ⟨j, s, hs, rfl, hj⟩ : ∃ j s : ℕ, s < 3 ∧ r = 3 * (2 * j + 1) + s ∧ (s = 0 ∨ j ≠ 0) :=
      ⟨r / 6, r % 6 - 3, by omega, by omega, by omega⟩
    obtain ⟨A, hA, hc⟩ := odd_case j s hs hj
    refine ⟨A, hA, ?_⟩
    calc A.card ^ 3 ≤ (3 * 2 ^ (2 * j + 1)) ^ 3 := Nat.pow_le_pow_left hc 3
      _ = 27 * 2 ^ (3 * (2 * j + 1)) := by
        rw [mul_pow, ← pow_mul, mul_comm (2 * j + 1) 3]
        norm_num
      _ ≤ 27 * 2 ^ (3 * (2 * j + 1) + s) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

end SmallMaximalSidon

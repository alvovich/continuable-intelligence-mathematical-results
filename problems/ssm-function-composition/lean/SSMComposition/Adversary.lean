import Mathlib

set_option autoImplicit false

/-!
# The adversary of popular summaries

Blocks `0, …, K` carry tables `f i : Fin N → Fin N`; layer `ℓ` has on block `i` a summary
`σ ℓ i f` that depends only on `f i` and on the summaries of lower layers on earlier blocks, and
takes values in a set of at most `2 ^ c` elements. With at most `K` layers two families of tables
with the same summaries have different final pointers, as soon as `2 (c L + 1) ≤ N`.
-/

namespace SSMComposition

namespace Adversary

open Finset

variable {N : ℕ}

/-- The values at `x` of the tables of a set. -/
def vals (G : Finset (Fin N → Fin N)) (x : Fin N) : Finset (Fin N) := G.image fun f => f x

/-- The arguments at which a set of tables takes at most half of the `n` admissible values. -/
def bad (G : Finset (Fin N → Fin N)) (n : ℕ) : Finset (Fin N) :=
  univ.filter fun x => 2 * (vals G x).card ≤ n

/-- A set of tables with many bad arguments is small. -/
theorem two_pow_bad_mul_card_le (G : Finset (Fin N → Fin N)) (A : Finset (Fin N))
    (hA : ∀ f ∈ G, ∀ x, f x ∈ A) : 2 ^ (bad G A.card).card * G.card ≤ A.card ^ N := by
  have h1 : G.card ≤ ∏ x, (vals G x).card := by
    rw [← Fintype.card_piFinset]
    refine card_le_card fun f hf => ?_
    rw [Fintype.mem_piFinset]
    exact fun x => mem_image_of_mem _ hf
  have h2 : 2 ^ (bad G A.card).card = ∏ x, if x ∈ bad G A.card then 2 else 1 := by
    rw [prod_ite_mem, univ_inter, prod_const]
  calc 2 ^ (bad G A.card).card * G.card
      ≤ (∏ x, if x ∈ bad G A.card then 2 else 1) * ∏ x, (vals G x).card := by
        rw [h2]; exact Nat.mul_le_mul le_rfl h1
    _ = ∏ x, (if x ∈ bad G A.card then 2 else 1) * (vals G x).card := prod_mul_distrib.symm
    _ ≤ ∏ _x : Fin N, A.card := by
        refine prod_le_prod' fun x _ => ?_
        split_ifs with hx
        · exact (mem_filter.mp hx).2
        · rw [one_mul]
          refine card_le_card fun v hv => ?_
          obtain ⟨f, hf, rfl⟩ := mem_image.mp hv
          exact hA f hf x
    _ = A.card ^ N := by simp

/-- The pointer before block `i`, from a start `o`. -/
def walk (o : Fin N) (f : ℕ → Fin N → Fin N) : ℕ → Fin N
  | 0 => o
  | i + 1 => f i (walk o f i)

theorem walk_congr (o : Fin N) {f f' : ℕ → Fin N → Fin N} {m : ℕ} (h : ∀ i < m, f i = f' i) :
    walk o f m = walk o f' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [walk]
    rw [ih fun i hi => h i (by omega), h m (by omega)]

variable {R : Type*}

/-- A popular value: some fiber of a map into a set of at most `M` elements has at least the
`M`-th part of the domain. -/
theorem exists_popular {T : Type*} (G : Finset T) (hG : G.Nonempty) (φ : T → R)
    (V : Finset R) (hV : ∀ t ∈ G, φ t ∈ V) (M : ℕ) (hM : V.card ≤ M) :
    ∃ H ⊆ G, H.Nonempty ∧ G.card ≤ H.card * M ∧ ∀ t ∈ H, ∀ t' ∈ H, φ t = φ t' := by
  classical
  obtain ⟨t₀, ht₀⟩ := hG
  obtain ⟨r, -, hmax⟩ := exists_max_image V (fun r => (G.filter fun t => φ t = r).card)
    ⟨_, hV t₀ ht₀⟩
  have h := card_le_mul_card_image_of_maps_to hV _ hmax
  have h' : G.card ≤ (G.filter fun t => φ t = r).card * M := h.trans (Nat.mul_le_mul le_rfl hM)
  refine ⟨_, filter_subset _ _, ?_, h', fun t ht t' ht' => ?_⟩
  · rw [← card_pos]
    by_contra h0
    have h1 : (G.filter fun t => φ t = r).card = 0 := by omega
    rw [h1, Nat.zero_mul] at h'
    have := card_pos.mpr ⟨t₀, ht₀⟩
    omega
  · rw [(mem_filter.mp ht).2, (mem_filter.mp ht').2]

/-- The invariant after `m` blocks are fixed: the surviving sets `G` of tables. -/
structure Stage (σ : ℕ → ℕ → (ℕ → Fin N → Fin N) → R) (F : ℕ → Finset (Fin N → Fin N))
    (n : ℕ → ℕ) (L K c : ℕ) (o : Fin N) (m : ℕ) (G : ℕ → Finset (Fin N → Fin N)) : Prop where
  sub : ∀ j, G j ⊆ F j
  ne : ∀ j, (G j).Nonempty
  fixed : ∀ j < m, ∀ t ∈ G j, ∀ t' ∈ G j, t = t'
  card : ∀ j, m ≤ j → (F j).card ≤ (G j).card * 2 ^ (c * min m L)
  const : ∀ f f', (∀ j, f j ∈ G j) → (∀ j, f' j ∈ G j) → ∀ ℓ < m, ℓ < L → ∀ j ≤ K,
    σ ℓ j f = σ ℓ j f'
  large : ∀ f, (∀ j, f j ∈ G j) → n m < 2 * (vals (G m) (walk o f m)).card

theorem Stage.step (σ : ℕ → ℕ → (ℕ → Fin N → Fin N) → R) (F : ℕ → Finset (Fin N → Fin N))
    (A : ℕ → Finset (Fin N)) (L K c : ℕ) (o : Fin N)
    (dep : ∀ ℓ, ∀ i ≤ K, ∀ f f', f i = f' i → (∀ ℓ' < ℓ, ∀ i' < i, σ ℓ' i' f = σ ℓ' i' f') →
      σ ℓ i f = σ ℓ i f')
    (V : Finset R) (hV : ∀ ℓ < L, ∀ i ≤ K, ∀ f, σ ℓ i f ∈ V) (hc : V.card ≤ 2 ^ c)
    (hA : ∀ j, 1 ≤ j → ∀ f ∈ F j, ∀ x, f x ∈ A j)
    (hF : ∀ j, 1 ≤ j → (A j).card ^ N ≤ 2 * (F j).card)
    (hfull : ∀ j < K, (A j).card = N) (hN : 2 * (c * L + 1) ≤ N)
    {m : ℕ} (hm : m < K) {G : ℕ → Finset (Fin N → Fin N)}
    (hG : Stage σ F (fun j => (A j).card) L K c o m G) :
    ∃ G', Stage σ F (fun j => (A j).card) L K c o (m + 1) G' := by
  choose f₀ hf₀ using hG.ne
  -- popular summaries of layer `m`
  have hpop : ∀ j, ∃ H ⊆ G j, H.Nonempty ∧ (G j).card * 2 ^ (c * min m L) ≤
      H.card * 2 ^ (c * min (m + 1) L) ∧ (m < L → j ≤ K → ∀ t ∈ H, ∀ t' ∈ H,
        σ m j (Function.update f₀ j t) = σ m j (Function.update f₀ j t')) := by
    intro j
    by_cases hmL : m < L ∧ j ≤ K
    · obtain ⟨H, h1, h2, h3, h4⟩ := exists_popular (G j) (hG.ne j)
        (fun t => σ m j (Function.update f₀ j t)) V (fun t _ => hV m hmL.1 j hmL.2 _) _ hc
      refine ⟨H, h1, h2, ?_, fun _ _ => h4⟩
      rw [min_eq_left (by omega), min_eq_left (by omega), Nat.mul_add, pow_add, Nat.mul_one,
        mul_comm (2 ^ (c * m)), ← mul_assoc]
      exact Nat.mul_le_mul h3 le_rfl
    · refine ⟨G j, Subset.rfl, hG.ne j, Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul le_rfl (by omega))), fun h h' => absurd ⟨h, h'⟩ hmL⟩
  choose H hHG hHne hHcard hHconst using hpop
  have hsigma : ∀ f, (∀ j, f j ∈ G j) → ∀ j, j ≤ K → m < L →
      σ m j f = σ m j (Function.update f₀ j (f j)) := by
    intro f hf j hj hmL
    refine dep m j hj _ _ (by simp) fun ℓ' hℓ' i' hi' => ?_
    refine hG.const _ _ hf (fun i => ?_) ℓ' hℓ' (by omega) i' (by omega)
    by_cases hij : i = j
    · subst hij; simpa using hf i
    · simpa [Function.update_of_ne hij] using hf₀ i
  -- few bad arguments for the next block
  have hbad : (bad (H (m + 1)) (A (m + 1)).card).card ≤ c * L + 1 := by
    have h1 := two_pow_bad_mul_card_le (H (m + 1)) (A (m + 1)) fun f hf =>
      hA _ (by omega) f (hG.sub _ (hHG _ hf))
    have h2 := hF (m + 1) (by omega)
    have h3 := (hG.card (m + 1) (by omega)).trans (hHcard (m + 1))
    have h4 : 2 ^ (c * min (m + 1) L) ≤ 2 ^ (c * L) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul le_rfl (by omega))
    have h5 : 0 < (H (m + 1)).card := card_pos.mpr (hHne _)
    have h6 : 2 ^ (bad (H (m + 1)) (A (m + 1)).card).card * (H (m + 1)).card ≤
        2 ^ (c * L + 1) * (H (m + 1)).card := by
      calc _ ≤ 2 * (F (m + 1)).card := h1.trans h2
        _ ≤ 2 * ((H (m + 1)).card * 2 ^ (c * L)) :=
          Nat.mul_le_mul le_rfl (h3.trans (Nat.mul_le_mul le_rfl h4))
        _ = _ := by ring
    exact (Nat.pow_le_pow_iff_right (by omega)).mp (Nat.le_of_mul_le_mul_right h6 h5)
  obtain ⟨t, htG, htbad⟩ : ∃ t ∈ G m, t (walk o f₀ m) ∉ bad (H (m + 1)) (A (m + 1)).card := by
    by_contra hno
    push Not at hno
    have h1 : vals (G m) (walk o f₀ m) ⊆ bad (H (m + 1)) (A (m + 1)).card := by
      intro v hv
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
      exact hno t ht
    have h2 := card_le_card h1
    have h3 := hG.large f₀ hf₀
    have h4 := hfull m hm
    simp only [h4] at h3
    omega
  -- the next stage
  let G' : ℕ → Finset (Fin N → Fin N) := fun j => if j = m then {t} else if j < m then G j else H j
  have hG'G : ∀ j, G' j ⊆ G j := by
    intro j
    simp only [G']
    split_ifs with h1 h2
    · subst h1; simpa using htG
    · exact Subset.rfl
    · exact hHG j
  have hG'm : G' (m + 1) = H (m + 1) := by simp [G']
  have hfix : ∀ j < m + 1, ∀ t ∈ G' j, ∀ t' ∈ G' j, t = t' := by
    intro j hj u hu u' hu'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hG.fixed j hj u (hG'G j hu) u' (hG'G j hu')
    · simp only [G', if_true, mem_singleton] at hu hu'
      rw [hu, hu']
  refine ⟨G', fun j => (hG'G j).trans (hG.sub j), ?_, hfix, ?_, ?_, ?_⟩
  · intro j
    simp only [G']
    split_ifs
    · exact singleton_nonempty t
    · exact hG.ne j
    · exact hHne j
  · intro j hj
    simp only [G', if_neg (show ¬ j = m by omega), if_neg (show ¬ j < m by omega)]
    exact (hG.card j (by omega)).trans (hHcard j)
  · -- constancy of the summaries
    intro f f' hf hf' ℓ hℓ hℓL
    have hfG : ∀ j, f j ∈ G j := fun j => hG'G j (hf j)
    have hfG' : ∀ j, f' j ∈ G j := fun j => hG'G j (hf' j)
    have key : ∀ j, j < m + 1 → j ≤ K → ∀ ℓ, σ ℓ j f = σ ℓ j f' := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj hjK ℓ
        refine dep ℓ j hjK f f' (hfix j hj _ (hf j) _ (hf' j)) fun ℓ' _ i' hi' => ?_
        exact ih i' hi' (by omega) (by omega) ℓ'
    intro j hj
    by_cases hjm : j < m + 1
    · exact key j hjm hj ℓ
    rcases Nat.lt_succ_iff_lt_or_eq.mp hℓ with hℓ | rfl
    · exact hG.const f f' hfG hfG' ℓ hℓ hℓL j hj
    · rw [hsigma f hfG j hj hℓL, hsigma f' hfG' j hj hℓL]
      have hin : ∀ g : ℕ → Fin N → Fin N, (∀ j, g j ∈ G' j) → g j ∈ H j := by
        intro g hg
        have := hg j
        simpa only [G', if_neg (show ¬ j = ℓ by omega), if_neg (show ¬ j < ℓ by omega)] using this
      exact hHconst j hℓL hj _ (hin f hf) _ (hin f' hf')
  · intro f hf
    have hw : walk o f (m + 1) = t (walk o f₀ m) := by
      have h1 : f m = t := by
        have := hf m
        simpa only [G', if_true, mem_singleton] using this
      have h2 : walk o f m = walk o f₀ m := walk_congr o fun i hi =>
        hG.fixed i hi _ (hG'G i (hf i)) _ (hf₀ i)
      simp only [walk, h1, h2]
    rw [hw, hG'm]
    simpa [bad] using htbad

/-- Initial sets: constant tables in block `0`, all tables in the blocks `1, …, K - 1`, and in the
blocks from `K` on the tables with values in `{z, u}` that have the value `z` at `e`. -/
def initial (K : ℕ) (z u e : Fin N) (j : ℕ) : Finset (Fin N → Fin N) :=
  if j = 0 then univ.image fun a _ => a
  else if j < K then univ
  else Fintype.piFinset fun x => if x = e then {z} else {z, u}

/-- The adversary. -/
theorem exists_confusion (σ : ℕ → ℕ → (ℕ → Fin N → Fin N) → R) (L K c : ℕ) (hL : 1 ≤ L)
    (hLK : L ≤ K)
    (dep : ∀ ℓ, ∀ i ≤ K, ∀ f f', f i = f' i → (∀ ℓ' < ℓ, ∀ i' < i, σ ℓ' i' f = σ ℓ' i' f') →
      σ ℓ i f = σ ℓ i f')
    (V : Finset R) (hV : ∀ ℓ < L, ∀ i ≤ K, ∀ f, σ ℓ i f ∈ V) (hc : V.card ≤ 2 ^ c)
    (hN : 2 * (c * L + 1) ≤ N) (z u e o : Fin N) (hzu : z ≠ u) :
    ∃ f f' : ℕ → Fin N → Fin N, (∀ ℓ < L, ∀ i ≤ K, σ ℓ i f = σ ℓ i f') ∧
      (∀ x y, f 0 x = f 0 y) ∧ (∀ i < K, f i = f' i) ∧ (∀ x, f K x = z ∨ f K x = u) ∧
      (∀ x, f' K x = z ∨ f' K x = u) ∧ f K e = f' K e ∧
      f K (walk o f K) ≠ f' K (walk o f K) := by
  set A : ℕ → Finset (Fin N) := fun j => if j < K then univ else {z, u} with hAdef
  set F := initial K z u e with hFdef
  have hAK : (A K).card = 2 := by simp [hAdef, card_pair hzu]
  have hFK : ∀ f ∈ F K, (∀ x, f x = z ∨ f x = u) ∧ f e = z := by
    intro f hf
    simp only [hFdef, initial, if_neg (show ¬ K = 0 by omega), lt_irrefl, if_false,
      Fintype.mem_piFinset] at hf
    refine ⟨fun x => ?_, by simpa using hf e⟩
    have := hf x
    split_ifs at this
    · exact Or.inl (by simpa using this)
    · simpa using this
  have hstage : ∀ m ≤ K, ∃ G, Stage σ F (fun j => (A j).card) L K c o m G := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨F, fun _ => Subset.rfl, fun j => ?_, fun j hj => absurd hj (by omega),
        fun j _ => by simp, fun _ _ _ _ ℓ hℓ => absurd hℓ (by omega), fun f _ => ?_⟩
      · simp only [hFdef, initial]
        split_ifs
        · exact ⟨fun _ => z, mem_image_of_mem _ (mem_univ z)⟩
        · exact ⟨fun _ => z, mem_univ _⟩
        · exact ⟨fun _ => z, by simp [Fintype.mem_piFinset, apply_ite (z ∈ ·)]⟩
      · have h1 : vals (F 0) (walk o f 0) = univ := by
          ext v
          simp [vals, hFdef, initial]
        rw [h1]
        simp only [hAdef, if_pos (show 0 < K by omega), card_univ, Fintype.card_fin]
        omega
    | succ m ih =>
      intro hm
      obtain ⟨G, hG⟩ := ih (by omega)
      refine Stage.step σ F A L K c o dep V hV hc ?_ ?_ ?_ hN (by omega) hG
      · intro j hj f hf x
        simp only [hAdef]
        split_ifs with hjK
        · exact mem_univ _
        · simp only [hFdef, initial, if_neg (show ¬ j = 0 by omega), if_neg hjK,
            Fintype.mem_piFinset] at hf
          have := hf x
          split_ifs at this
          · simp only [mem_singleton] at this
            simp [this]
          · exact this
      · intro j hj
        simp only [hAdef, hFdef, initial, if_neg (show ¬ j = 0 by omega)]
        split_ifs with hjK
        · simp only [card_univ, Fintype.card_fin, Fintype.card_fun]
          omega
        · rw [Fintype.card_piFinset, card_pair hzu]
          have h1 : ∀ x : Fin N, (if x = e then ({z} : Finset (Fin N)) else {z, u}).card =
              if x = e then 1 else 2 := by
            intro x
            split_ifs
            · simp
            · exact card_pair hzu
          have h2 : (∏ x : Fin N, if x = e then 1 else 2) * 2 = 2 ^ N := by
            rw [← mul_prod_erase univ _ (mem_univ e), if_pos rfl, one_mul]
            rw [prod_congr rfl fun x hx => if_neg (ne_of_mem_erase hx), prod_const,
              card_erase_of_mem (mem_univ e), card_univ, Fintype.card_fin, ← pow_succ]
            congr 1
            omega
          rw [prod_congr rfl fun x _ => h1 x, mul_comm 2, h2]
      · intro j hj
        simp [hAdef, hj]
  obtain ⟨G, hG⟩ := hstage K le_rfl
  choose f hf using hG.ne
  have hlarge := hG.large f hf
  simp only [hAK] at hlarge
  have h1 : 1 < (vals (G K) (walk o f K)).card := by omega
  obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp h1
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
  obtain ⟨t', ht', rfl⟩ := mem_image.mp hw
  have hmem : ∀ s ∈ G K, ∀ j, Function.update f K s j ∈ G j := by
    intro s hs j
    by_cases hj : j = K
    · subst hj; simpa using hs
    · simpa [Function.update_of_ne hj] using hf j
  have hwalk : ∀ s, walk o (Function.update f K s) K = walk o f K := fun s =>
    walk_congr o fun i hi => by simp [Function.update_of_ne (show i ≠ K by omega)]
  have h0 : f 0 ∈ F 0 := hG.sub 0 (hf 0)
  refine ⟨Function.update f K t, Function.update f K t', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun ℓ hℓ i hi => hG.const _ _ (hmem t ht) (hmem t' ht') ℓ (by omega) hℓ i hi
  · intro x y
    rw [Function.update_of_ne (show 0 ≠ K by omega)]
    simp only [hFdef, initial, if_true, mem_image, mem_univ, true_and] at h0
    obtain ⟨a, ha⟩ := h0
    rw [← ha]
  · exact fun i hi => by simp [Function.update_of_ne (show i ≠ K by omega)]
  · simpa using (hFK t (hG.sub K ht)).1
  · simpa using (hFK t' (hG.sub K ht')).1
  · simp [(hFK t (hG.sub K ht)).2, (hFK t' (hG.sub K ht')).2]
  · simpa [hwalk] using hvw

end Adversary

end SSMComposition

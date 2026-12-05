import EightBound.Lattice
import EightBound.Labels

/-! # The upper bound for the values `-1, 0, 1` -/

set_option autoImplicit false

namespace EightBound

open Matrix

/-- The exceptional vectors of values. -/
def Special (u : Fin 120 → ℤ) : Prop :=
  (∀ l, u l = 0 → p u l = 0) ∧ (∀ l, u l ≠ 0 → 8 ≤ u l * p u l) ∧
    ((g u = 7676 ∧ B (tau u) (tau u) % 4 = 0 ∧ ∃ l, p u l % 2 = 1) ∨
      (g u = 7670 ∧ B (tau u) (tau u) % 4 = 2))

/-- The claim. -/
def Good (u : Fin 120 → ℤ) : Prop := g u ≤ 7664 ∨ Special u

theorem act_act (i : Fin 8) (u : Fin 120 → ℤ) : act i (act i u) = u := by
  funext l
  unfold act
  rw [perm_perm, eps_perm, ← mul_assoc, eps_mul, one_mul]

theorem eps_or (i : Fin 8) (l : Fin 120) : eps i l = 1 ∨ eps i l = -1 := by
  unfold eps
  split_ifs <;> simp

theorem Special.act {u : Fin 120 → ℤ} (h : Special u) (i : Fin 8) : Special (act i u) := by
  obtain ⟨h0, h1, h2⟩ := h
  have heps := eps_or i
  refine ⟨fun l hl => ?_, fun l hl => ?_, ?_⟩
  · rw [p_act, h0 (perm i l), mul_zero]
    unfold EightBound.act at hl
    rcases heps l with h | h <;> rw [h] at hl <;> omega
  · rw [p_act]
    unfold EightBound.act at hl ⊢
    have hne : u (perm i l) ≠ 0 := fun h => hl (by rw [h, mul_zero])
    have := h1 _ hne
    have e : eps i l * u (perm i l) * (eps i l * p u (perm i l)) =
        (eps i l * eps i l) * (u (perm i l) * p u (perm i l)) := by ring
    rw [e, eps_mul, one_mul]
    exact this
  · rw [g_act, norm_act]
    refine h2.imp (fun h => ⟨h.1, h.2.1, ?_⟩) id
    obtain ⟨l, hl⟩ := h.2.2
    refine ⟨perm i l, ?_⟩
    rw [p_act, perm_perm, eps_perm]
    rcases heps l with h | h <;> rw [h] <;> omega

theorem Good.of_act {u : Fin 120 → ℤ} {i : Fin 8} (h : Good (act i u)) : Good u := by
  rcases h with h | h
  · left
    rwa [g_act] at h
  · right
    have := h.act i
    rwa [act_act] at this

theorem finite_isT : {u : Fin 120 → ℤ | IsT u}.Finite := by
  have h : {u : Fin 120 → ℤ | IsT u} = Set.univ.pi fun _ => ({-1, 0, 1} : Set ℤ) := by
    ext u
    simp [IsT, Set.mem_pi]
  rw [h]
  exact Set.Finite.pi fun _ => Set.toFinite _

/-! ### Flips at a vector of the largest value among the bad ones -/

section

variable {u : Fin 120 → ℤ}

/-- A flip of a bad vector of largest value does not increase the value. -/
theorem flip_le (hu : IsT u) (hbad : ¬ Good u)
    (hmax : ∀ v, IsT v → ¬ Good v → g v ≤ g u) (l : Fin 120) {e : ℤ}
    (he : (u l = 0 ∧ (e = 1 ∨ e = -1)) ∨ (u l ≠ 0 ∧ e = 0)) :
    g (Function.update u l e) ≤ g u := by
  by_contra hlt
  push Not at hlt
  have hT : IsT (Function.update u l e) := hu.update l (by omega)
  have hgood : Good (Function.update u l e) := by
    by_contra h
    exact absurd (hmax _ hT h) (not_le.2 hlt)
  have hbig : 7664 < g u := by
    by_contra h
    exact hbad (Or.inl (not_lt.1 h))
  rcases hgood with h | ⟨h0, h1, h2⟩
  · omega
  · have hg : g (Function.update u l e) ≤ 7676 := by
      rcases h2 with h | h <;> omega
    have hup := g_update u l e
    have hp := p_update u l e
    rcases he with ⟨hul, he⟩ | ⟨hul, rfl⟩
    · have h3 := h1 l (by rw [Function.update_self]; omega)
      rw [Function.update_self, hp, hul] at h3
      rw [hul] at hup
      rcases he with rfl | rfl <;> omega
    · have h3 := h0 l (by rw [Function.update_self])
      rw [hp] at h3
      rcases hu l with h | h | h
      · rw [h] at hup h3
        omega
      · exact hul h
      · rw [h] at hup h3
        omega

theorem flip_zero (hu : IsT u) (hbad : ¬ Good u) (hmax : ∀ v, IsT v → ¬ Good v → g v ≤ g u)
    {l : Fin 120} (hl : u l = 0) : -3 ≤ p u l ∧ p u l ≤ 3 := by
  have h1 := flip_le hu hbad hmax l (e := 1) (Or.inl ⟨hl, Or.inl rfl⟩)
  have h2 := flip_le hu hbad hmax l (e := -1) (Or.inl ⟨hl, Or.inr rfl⟩)
  rw [g_update, hl] at h1 h2
  omega

theorem flip_one (hu : IsT u) (hbad : ¬ Good u) (hmax : ∀ v, IsT v → ¬ Good v → g v ≤ g u)
    {l : Fin 120} (hl : u l ≠ 0) : 6 ≤ u l * p u l := by
  have h1 := flip_le hu hbad hmax l (e := 0) (Or.inr ⟨hl, rfl⟩)
  rw [g_update] at h1
  rcases hu l with h | h | h
  · rw [h] at h1 ⊢
    omega
  · exact absurd h hl
  · rw [h] at h1 ⊢
    omega

end

/-! ### Dominant vectors -/

theorem p_eq (u : Fin 120 → ℤ) (l : Fin 120) : p u l = ∑ i, cz l i * pr (tau u) i := rfl

theorem p_sig (u : Fin 120 → ℤ) (i : Fin 8) : p u (sig i) = pr (tau u) i := by
  rw [p_eq]
  simp only [cz_sig, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem pr_tau (u : Fin 120 → ℤ) (i : Fin 8) : pr (tau u) i = ∑ l, u l * lab l i := by
  rw [tau, pr, Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rfl

theorem p_perm (u : Fin 120 → ℤ) (i : Fin 8) (l : Fin 120) (hl : l ≠ sig i) :
    p u (perm i l) = p u l - lab l i * pr (tau u) i := by
  have h : cz (perm i l) = cz l - lab l i • Pi.single i 1 := by
    funext j
    rw [(cz_perm i l).resolve_left hl j, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> ring
  rw [p, h, B_sub_left, B_smul_left, B_single]
  rfl

/-- The label of a node through the pairs of lines of its reflection. -/
theorem two_pr (u : Fin 120 → ℤ) (i : Fin 8) (hi : u (sig i) = 0) :
    ∑ l, lab l i * (u l - u (perm i l)) = 2 * pr (tau u) i := by
  have h1 : ∑ l, u (perm i l) * lab (perm i l) i = ∑ l, u l * lab l i :=
    Equiv.sum_comp (permE i) fun l => u l * lab l i
  have h2 : ∀ l, u (perm i l) * lab (perm i l) i = -(u (perm i l) * lab l i) := by
    intro l
    by_cases hl : l = sig i
    · rw [hl, perm_sig, hi]
      ring
    · rw [lab_perm i l hl]
      ring
  rw [two_mul]
  nth_rewrite 2 [pr_tau]
  rw [← h1, pr_tau, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h2]
  ring

/-- **Nodes.** -/
theorem node {u : Fin 120 → ℤ} (h01 : ∀ l, (u l = 0 ∧ p u l ≤ 3) ∨ (u l = 1 ∧ 6 ≤ p u l))
    (i : Fin 8) (hi : u (sig i) = 0) (hpos : 0 < pr (tau u) i) : pr (tau u) i = 3 := by
  have hle : pr (tau u) i ≤ 3 := by
    have := h01 (sig i)
    rw [p_sig] at this
    omega
  by_contra hne
  have key : ∀ l, lab l i * (u l - u (perm i l)) ≤ 0 := by
    intro l
    by_cases hl : l = sig i
    · rw [hl, perm_sig, sub_self, mul_zero]
    · have h1 := p_perm u i l hl
      have h2 := h01 l
      have h3 := h01 (perm i l)
      rcases (lab_values i l).resolve_left hl with h | h | h
      · rw [h] at h1 ⊢
        omega
      · rw [h, zero_mul]
      · rw [h] at h1 ⊢
        omega
  have h3 := two_pr u i hi
  have h4 := Finset.sum_nonpos fun l (_ : l ∈ Finset.univ) => key l
  omega

/-- The sum of the positive roots is twice the half sum: its products are twice the heights. -/
theorem B_sum_roots (l : Fin 120) : B (cz l) (∑ m, cz m) = 2 * ht l := by
  have h : ∀ i, pr (∑ m, cz m) i = 2 := by
    intro i
    rw [pr, Matrix.mulVec_sum, Finset.sum_apply]
    exact sum_lab i
  rw [B_eq]
  simp only [h]
  rw [← Finset.sum_mul, ← ht_eq, mul_comm]

/-- The value of a dominant vector of values `0, 1`. -/
theorem g_dominant {u : Fin 120 → ℤ} (h01 : ∀ l, u l = 0 ∨ u l = 1) :
    g u = 7440 + ∑ l, if u l = 0 then 26 - 6 * ht l - 3 * p u l else 0 := by
  have h1 : ∑ l, p u l = 2 * ∑ l, u l * ht l := by
    have e2 : B (∑ l, cz l) (tau u) = 2 * ∑ l, u l * ht l := by
      rw [B_comm, tau, B_sum_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [B_smul_left, B_sum_roots]
      ring
    rw [← e2, B_sum_left]
    rfl
  have h2 : B (tau u) (tau u) = ∑ l, u l * p u l := by
    conv_lhs => rw [tau, B_sum_left]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [B_smul_left]
    rfl
  have h3 : ∀ l, (if u l = 0 then 26 - 6 * ht l - 3 * p u l else 0) =
      26 * (1 - u l ^ 2) + 3 * (u l * p u l) - 3 * p u l - 6 * ht l + 6 * (u l * ht l) := by
    intro l
    rcases h01 l with h | h
    · rw [h, if_pos rfl]
      ring
    · rw [h, if_neg one_ne_zero]
      ring
  have h4 : (∑ l, if u l = 0 then 26 - 6 * ht l - 3 * p u l else 0) =
      26 * ∑ l, (1 - u l ^ 2) + 3 * ∑ l, u l * p u l - 3 * ∑ l, p u l - 6 * ∑ l, ht l +
        6 * ∑ l, u l * ht l := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => h3 l
  rw [h4, h1, sum_ht, ← h2, g]
  ring

/-! ### One node: the maximal subsystems -/

/-- The vector of values of the labelling with one positive label, at the node `j`. -/
def levi (j : Fin 8) (l : Fin 120) : ℤ := if cf l j = 0 then 0 else 1

theorem tau_apply (u : Fin 120 → ℤ) (i : Fin 8) : tau u i = ∑ l, u l * cz l i := by
  rw [tau, Finset.sum_apply]
  rfl

theorem tau_exc₁ : ∀ i, ∑ l, levi 4 l * cz l i =
    ![88, 132, 176, 264, 220, 165, 110, 55] i := by decide +kernel

theorem tau_exc₂ : ∀ i, ∑ l, levi 2 l * cz l i =
    ![91, 130, 182, 260, 208, 156, 104, 52] i := by decide +kernel

theorem pr_exc₁ : ∀ i, ∑ j, entry i j * (![88, 132, 176, 264, 220, 165, 110, 55] : Fin 8 → ℤ) j =
    if i = 4 then 11 else 0 := by decide +kernel

theorem pr_exc₂ : ∀ i, ∑ j, entry i j * (![91, 130, 182, 260, 208, 156, 104, 52] : Fin 8 → ℤ) j =
    if i = 2 then 13 else 0 := by decide +kernel

theorem special_of {y : Fin 8 → ℤ} {i : Fin 8} {k s : ℤ} (hk : 8 ≤ k)
    (hy : ∀ j, ∑ l, levi i l * cz l j = y j)
    (hpr : ∀ j, ∑ m, entry j m * y m = if j = i then k else 0)
    (hs : ∑ l, (1 - levi i l ^ 2) = s)
    (hg : (3 * (y i * k) + 26 * s = 7676 ∧ y i * k % 4 = 0 ∧ k % 2 = 1) ∨
      (3 * (y i * k) + 26 * s = 7670 ∧ y i * k % 4 = 2)) : Special (levi i) := by
  have h1 : tau (levi i) = y := funext fun j => (tau_apply _ j).trans (hy j)
  have h2 : ∀ j, pr (tau (levi i)) j = if j = i then k else 0 := by
    intro j
    rw [h1]
    exact hpr j
  have h3 : ∀ l, p (levi i) l = cz l i * k := by
    intro l
    rw [p_eq]
    simp only [h2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h4 : B (tau (levi i)) (tau (levi i)) = y i * k := by
    rw [B_eq]
    simp only [h2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [h1]
  have h5 : ∀ l, (cf l i = 0 ∧ levi i l = 0) ∨ (1 ≤ cf l i ∧ levi i l = 1) := by
    intro l
    unfold levi
    by_cases h : cf l i = 0
    · exact Or.inl ⟨h, if_pos h⟩
    · exact Or.inr ⟨by omega, if_neg h⟩
  refine ⟨fun l hl => ?_, fun l hl => ?_, ?_⟩
  · rw [h3, cz]
    rcases h5 l with h | h
    · rw [h.1, Nat.cast_zero, zero_mul]
    · omega
  · rw [h3, cz]
    rcases h5 l with h | h
    · exact absurd h.2 hl
    · rw [h.2, one_mul]
      have : (1 : ℤ) ≤ (cf l i : ℤ) := by exact_mod_cast h.1
      nlinarith
  · rw [g, h4, hs]
    refine hg.imp (fun h => ⟨h.1, h.2.1, sig i, ?_⟩) id
    rw [p_sig, h2, if_pos rfl]
    exact h.2.2

theorem special₁ : Special (levi 4) := by
  refine special_of (k := 11) (s := 16) (by norm_num) tau_exc₁ pr_exc₁ ?_ ?_
  · decide +kernel
  · left
    decide

theorem special₂ : Special (levi 2) := by
  refine special_of (k := 13) (s := 22) (by norm_num) tau_exc₂ pr_exc₂ ?_ ?_
  · decide +kernel
  · right
    decide

/-- The eight maximal subsystems. -/
theorem sum_levi : ∀ j, j = 4 ∨ j = 2 ∨
    ∑ l, (if cf l j = 0 then 26 - 6 * ht l else 0) ≤ 224 := by decide +kernel

/-! ### Nodes with the label three -/

section

variable {u : Fin 120 → ℤ}

/-- Two lines are flipped. -/
theorem g_flip_two {l m : Fin 120} (hlm : l ≠ m) (hl : u l = 0) (hm : u m = 0) :
    g (Function.update (Function.update u l 1) m 1) =
      g u + 6 * p u l + 6 * p u m + 6 * B (cz l) (cz m) - 40 := by
  have h1 : p (Function.update u l 1) m = p u m + B (cz l) (cz m) := by
    rw [p, tau_update, B_add_right, B_smul_right, B_comm (cz m) (cz l), hl, p]
    ring
  have h2 : Function.update u l 1 m = 0 := by
    rw [Function.update_of_ne hlm.symm, hm]
  rw [g_update, h1, h2, g_update, hl]
  ring

/-- **A node with the label three has no neighbour with the label zero.** -/
theorem no_zero_neighbour (hT : IsT u) (hbad : ¬ Good u)
    (hmax : ∀ v, IsT v → ¬ Good v → g v ≤ g u)
    (h01 : ∀ l, (u l = 0 ∧ p u l ≤ 3) ∨ (u l = 1 ∧ 6 ≤ p u l)) {i j : Fin 8}
    (hi : pr (tau u) i = 3) (hj : pr (tau u) j = 0) : entry j i ≠ -1 := by
  intro hij
  have hlab : lab (sig i) j = -1 := by
    simp only [lab, cz_sig, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    exact hij
  have hne : sig i ≠ sig j := by
    intro h
    rw [h, lab_sig] at hlab
    omega
  have hp1 : p u (sig i) = 3 := by rw [p_sig, hi]
  have hp2 : p u (perm j (sig i)) = 3 := by rw [p_perm u j _ hne, hp1, hj, mul_zero, sub_zero]
  have hB : B (cz (sig i)) (cz (perm j (sig i))) = 1 := by
    have h : cz (perm j (sig i)) = cz (sig i) + Pi.single j 1 := by
      rw [cz_perm_eq j _ hne, refl, pr_cz, hlab, neg_one_smul, sub_neg_eq_add]
    rw [h, B_add_right, B_root, B_comm, B_single, pr_cz, hlab]
    norm_num
  have hlm : sig i ≠ perm j (sig i) := by
    intro h
    rw [← h, B_root] at hB
    omega
  have hu1 : u (sig i) = 0 := by
    rcases h01 (sig i) with h | h <;> omega
  have hu2 : u (perm j (sig i)) = 0 := by
    rcases h01 (perm j (sig i)) with h | h <;> omega
  have hg := g_flip_two hlm hu1 hu2
  rw [hp1, hp2, hB] at hg
  have hT' : IsT (Function.update (Function.update u (sig i) 1) (perm j (sig i)) 1) :=
    (hT.update _ (by omega)).update _ (by omega)
  have hbig : 7664 < g u := by
    by_contra h
    exact hbad (Or.inl (not_lt.1 h))
  have hgood : Good (Function.update (Function.update u (sig i) 1) (perm j (sig i)) 1) := by
    by_contra h
    have := hmax _ hT' h
    omega
  rcases hgood with h | ⟨-, h1, -⟩
  · omega
  · have h2 := h1 (sig i)
    rw [Function.update_of_ne hlm, Function.update_self, p, tau_update, tau_update, B_add_right,
      B_add_right, B_smul_right, B_smul_right, Function.update_of_ne hlm.symm, hu1, hu2, hB,
      B_root] at h2
    have h3 : B (cz (sig i)) (tau u) = 3 := hp1
    rw [h3] at h2
    have := h2 (by norm_num)
    omega

/-- A root with the product three is a simple root. -/
theorem simple_of_three (hzero : ∀ i j, pr (tau u) i = 3 → pr (tau u) j = 0 → entry j i ≠ -1)
    (hdom : ∀ i, 0 ≤ pr (tau u) i)
    (hnode : ∀ i, pr (tau u) i = 0 ∨ pr (tau u) i = 3 ∨ 6 ≤ pr (tau u) i)
    {l : Fin 120} (hl : p u l = 3) : ∃ j, l = sig j ∧ pr (tau u) j = 3 := by
  rw [p_eq] at hl
  have hnn : ∀ i, 0 ≤ cz l i * pr (tau u) i := fun i => mul_nonneg (cz_nonneg l i) (hdom i)
  have hex : ∃ j, cz l j * pr (tau u) j ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun i _ => h i] at hl
    omega
  obtain ⟨j, hj⟩ := hex
  have hcj : 1 ≤ cz l j := by
    have h1 := cz_nonneg l j
    have h2 : cz l j ≠ 0 := fun h => hj (by rw [h, zero_mul])
    omega
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => cz l i * pr (tau u) i)
    (Finset.mem_univ j)
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase j, cz l i * pr (tau u) i :=
    Finset.sum_nonneg fun i _ => hnn i
  have htj : pr (tau u) j = 3 := by
    rcases hnode j with h | h | h
    · exact absurd (by rw [h, mul_zero]) hj
    · exact h
    · nlinarith
  rw [htj] at hsplit
  have hc1 : cz l j = 1 := by omega
  have hr0 : ∑ i ∈ Finset.univ.erase j, cz l i * pr (tau u) i = 0 := by omega
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 hr0
  refine ⟨j, ?_, htj⟩
  have hlab : lab l j = 2 := by
    rw [lab, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Finset.sum_eq_zero, hc1,
      entry_diag]
    · norm_num
    · intro i hi
      have hij := Finset.ne_of_mem_erase hi
      rcases mul_eq_zero.1 (hz i hi) with h | h
      · rw [h, mul_zero]
      · have h1 := hzero j i htj h
        rcases entry_off j i with h2 | h2 | h2
        · exact absurd h2.symm hij
        · rw [cart_symm] at h2
          exact absurd h2 h1
        · rw [h2, zero_mul]
  rcases lab_values j l with h | h | h | h
  · exact h
  all_goals omega

/-- **A node with the label three has three neighbours with the label three.** -/
theorem three_neighbours
    (h01 : ∀ l, (u l = 0 ∧ p u l ≤ 3) ∨ (u l = 1 ∧ 6 ≤ p u l))
    (hthree : ∀ l, p u l = 3 → ∃ j, l = sig j ∧ pr (tau u) j = 3) {i : Fin 8}
    (hi : pr (tau u) i = 3) :
    3 ≤ (Finset.univ.filter fun j => entry i j = -1 ∧ pr (tau u) j = 3).card := by
  let N : Finset (Fin 8) := Finset.univ.filter fun j => entry i j = -1 ∧ pr (tau u) j = 3
  let f : Fin 120 → ℤ := fun l => ∑ j ∈ N, if l = sig j then 1 else 0
  have hui : u (sig i) = 0 := by
    have := p_sig u i
    rcases h01 (sig i) with h | h <;> omega
  have hf0 : ∀ l, 0 ≤ f l := fun l => Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hf1 : ∀ l, p u l = 3 → lab l i = -1 → 1 ≤ f l := by
    intro l hl hlab
    obtain ⟨j, rfl, hj⟩ := hthree l hl
    have hmem : j ∈ N := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ j, ?_, hj⟩
      simpa only [lab, cz_sig, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true] using hlab
    have h1 : (if sig j = sig j then (1 : ℤ) else 0) ≤ f (sig j) :=
      Finset.single_le_sum (f := fun m => if sig j = sig m then (1 : ℤ) else 0)
        (fun m _ => by split_ifs <;> norm_num) hmem
    rwa [if_pos rfl] at h1
  have hfs : ∑ l, f l = N.card := by
    simp only [f]
    rw [Finset.sum_comm]
    simp
  have key : ∀ l, lab l i * (u l - u (perm i l)) ≤ f l + f (perm i l) := by
    intro l
    have h0 := hf0 l
    have h0' := hf0 (perm i l)
    by_cases hl : l = sig i
    · rw [hl, perm_sig, sub_self, mul_zero, ← hl]
      omega
    · have h1 := p_perm u i l hl
      have h2 := h01 l
      have h3 := h01 (perm i l)
      have h4 := lab_perm i l hl
      have h5 := hf1 l
      have h6 := hf1 (perm i l)
      rw [hi] at h1
      rcases (lab_values i l).resolve_left hl with h | h | h
      · rw [h] at h1 ⊢
        by_cases hc : u l = 0 ∧ u (perm i l) = 1
        · have := h5 (by omega) h
          omega
        · omega
      · rw [h, zero_mul]
        omega
      · rw [h] at h1 h4 ⊢
        by_cases hc : u l = 1 ∧ u (perm i l) = 0
        · have := h6 (by omega) h4
          omega
        · omega
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => key l
  rw [two_pr u i hui, hi, Finset.sum_add_distrib] at hsum
  have hperm : ∑ l, f (perm i l) = ∑ l, f l := Equiv.sum_comp (permE i) f
  rw [hperm, hfs] at hsum
  change 3 ≤ N.card
  omega

/-- **There is no node with the label three.** -/
theorem no_three (h01 : ∀ l, (u l = 0 ∧ p u l ≤ 3) ∨ (u l = 1 ∧ 6 ≤ p u l))
    (hthree : ∀ l, p u l = 3 → ∃ j, l = sig j ∧ pr (tau u) j = 3) (i : Fin 8) :
    pr (tau u) i ≠ 3 := by
  have hbranch : ∀ k, pr (tau u) k = 3 → k = 3 := by
    intro k hk
    by_contra hne
    have h1 := three_neighbours h01 hthree hk
    have h2 := (degree k).resolve_left hne
    have h3 : (Finset.univ.filter fun j => entry k j = -1 ∧ pr (tau u) j = 3).card ≤
        (Finset.univ.filter fun j => entry k j = -1).card :=
      Finset.card_le_card fun j hj => by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.1⟩
    omega
  intro hi
  have h1 := three_neighbours h01 hthree hi
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) h1)
  rw [Finset.mem_filter] at hj
  have h2 := hj.2.1
  rw [hbranch i hi, hbranch j hj.2.2, entry_diag] at h2
  omega

end

/-! ### At least two nodes with a positive label -/

/-- **Rank at most six.** -/
theorem g_le_of_rank {u : Fin 120 → ℤ} (h01 : ∀ l, u l = 0 ∨ u l = 1) {J : Finset (Fin 8)}
    (hJ : ∀ l, u l = 0 ↔ ∀ i, i ∉ J → cz l i = 0) (hp : ∀ l, u l = 0 → p u l = 0)
    (hcard : J.card ≤ 6) : g u ≤ 7656 := by
  let S : Finset (Fin 120) := Finset.univ.filter fun l => u l = 0
  have hmem : ∀ l, l ∈ S ↔ u l = 0 := fun l => by simp [S]
  have hclosed : ∀ l ∈ S, ∀ m ∈ S, ∀ r, cz r = cz l + cz m → r ∈ S := by
    intro l hl m hm r hr
    rw [hmem, hJ] at hl hm ⊢
    intro i hi
    rw [hr, Pi.add_apply, hl i hi, hm i hi, add_zero]
  have h1 := sum_pairs hclosed
  have h2 := rank_B (S := S) (J := J) fun l hl => (hJ l).1 ((hmem l).1 hl)
  have hpsi : ∀ l ∈ S, ∑ m ∈ S, B (cz l) (cz m) = 2 * ht l := by
    intro l hl
    have e1 : ∑ m ∈ S, B (cz l) (cz m) = ∑ m, (B (cz l) (cz m) - u m * B (cz l) (cz m)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      rcases h01 m with h | h
      · rw [h, if_pos rfl]
        ring
      · rw [h, if_neg one_ne_zero]
        ring
    have e2 : ∑ m, B (cz l) (cz m) = 2 * ht l := by
      rw [← B_sum_roots, B_comm, B_sum_left]
      exact Finset.sum_congr rfl fun m _ => B_comm _ _
    have e3 : ∑ m, u m * B (cz l) (cz m) = p u l := by
      rw [p, B_comm, tau, B_sum_left]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [B_smul_left, B_comm]
    rw [e1, Finset.sum_sub_distrib, e2, e3, hp l ((hmem l).1 hl), sub_zero]
  have h3 : ∑ l ∈ S, ∑ m ∈ S, B (cz l) (cz m) = 2 * ∑ l ∈ S, ht l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hpsi
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  rw [h3] at h1
  have h4 : g u = 7440 + (26 * (S.card : ℤ) - 6 * ∑ l ∈ S, ht l) := by
    rw [g_dominant h01]
    congr 1
    rw [Finset.sum_congr rfl (g := fun l => if u l = 0 then 26 - 6 * ht l else 0) fun l _ => by
      by_cases h : u l = 0
      · rw [if_pos h, if_pos h, hp l h]
        ring
      · rw [if_neg h, if_neg h], ← Finset.sum_filter, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm]
  have h5 : (0 : ℤ) ≤ ∑ l ∈ S, ∑ m ∈ S, B (cz l) (cz m) ^ 2 :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => sq_nonneg _
  have h6 : (J.card : ℤ) * ∑ l ∈ S, ∑ m ∈ S, B (cz l) (cz m) ^ 2 ≤
      6 * ∑ l ∈ S, ∑ m ∈ S, B (cz l) (cz m) ^ 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) h5
  nlinarith [sq_nonneg ((S.card : ℤ) - 18)]

/-- A dominant bad vector of the largest value does not exist. -/
theorem good_of_dominant {u : Fin 120 → ℤ} (hmax : ∀ v, IsT v → ¬ Good v → g v ≤ g u)
    (h01 : ∀ l, (u l = 0 ∧ p u l ≤ 3) ∨ (u l = 1 ∧ 6 ≤ p u l))
    (hdom : ∀ i, 0 ≤ pr (tau u) i) : Good u := by
  by_contra hbad
  have hT : IsT u := fun l => by
    rcases h01 l with h | h <;> omega
  have hnode : ∀ i, pr (tau u) i = 0 ∨ pr (tau u) i = 3 ∨ 6 ≤ pr (tau u) i := by
    intro i
    rcases h01 (sig i) with ⟨h1, -⟩ | ⟨-, h2⟩
    · rcases eq_or_lt_of_le (hdom i) with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl (node h01 i h1 h))
    · rw [p_sig] at h2
      exact Or.inr (Or.inr h2)
  have hthree : ∀ l, p u l = 3 → ∃ j, l = sig j ∧ pr (tau u) j = 3 := fun l =>
    simple_of_three (fun i j => no_zero_neighbour hT hbad hmax h01) hdom hnode
  have hlabel : ∀ i, pr (tau u) i = 0 ∨ 6 ≤ pr (tau u) i := fun i =>
    (hnode i).imp_right fun h => h.resolve_left (no_three h01 hthree i)
  have hu01 : ∀ l, u l = 0 ∨ u l = 1 := fun l => (h01 l).imp (fun h => h.1) fun h => h.1
  have hsupp : ∀ l, u l = 0 → ∀ i, pr (tau u) i ≠ 0 → cz l i = 0 := by
    intro l hl i hi
    have h1 : cz l i * pr (tau u) i ≤ p u l := by
      rw [p_eq]
      exact Finset.single_le_sum (f := fun i => cz l i * pr (tau u) i)
        (fun j _ => mul_nonneg (cz_nonneg l j) (hdom j)) (Finset.mem_univ i)
    have h2 := (hlabel i).resolve_left hi
    have h3 := cz_nonneg l i
    have h4 : p u l ≤ 3 := by
      rcases h01 l with h | h <;> omega
    by_contra hne
    have h5 : 1 ≤ cz l i := by omega
    nlinarith
  have hp : ∀ l, (∀ i, pr (tau u) i ≠ 0 → cz l i = 0) → p u l = 0 := by
    intro l hl
    rw [p_eq]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : pr (tau u) i = 0
    · rw [hi, mul_zero]
    · rw [hl i hi, zero_mul]
  have hiff : ∀ l, u l = 0 ↔ ∀ i, pr (tau u) i ≠ 0 → cz l i = 0 := by
    intro l
    refine ⟨hsupp l, fun h => ?_⟩
    have := hp l h
    rcases h01 l with h | h <;> omega
  let J : Finset (Fin 8) := Finset.univ.filter fun i => pr (tau u) i = 0
  have hJ : ∀ i, i ∉ J ↔ pr (tau u) i ≠ 0 := fun i => by simp [J]
  by_cases hcard : J.card ≤ 6
  · refine hbad (Or.inl ?_)
    have := g_le_of_rank hu01 (J := J) (fun l => by simp only [hJ]; exact hiff l)
      (fun l hl => hp l (hsupp l hl)) hcard
    omega
  · have hg : g u = 7440 + ∑ l, if u l = 0 then 26 - 6 * ht l else 0 := by
      rw [g_dominant hu01]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : u l = 0
      · rw [if_pos h, if_pos h, hp l (hsupp l h)]
        ring
      · rw [if_neg h, if_neg h]
    have hcompl : Jᶜ.card ≤ 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcompl with h0 | h1
    · refine hbad (Or.inl ?_)
      have h2 : ∀ i, pr (tau u) i = 0 := by
        intro i
        by_contra h
        have h3 : i ∈ Jᶜ := Finset.mem_compl.2 ((hJ i).2 h)
        rw [Finset.card_eq_zero.1 h0] at h3
        exact absurd h3 (Finset.notMem_empty i)
      have h3 : ∀ l, u l = 0 := fun l => (hiff l).2 fun i hi => absurd (h2 i) hi
      rw [hg]
      simp only [h3, if_true, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ht, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      norm_num
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h1
      have h2 : ∀ i, pr (tau u) i ≠ 0 ↔ i = j := by
        intro i
        rw [← hJ, ← Finset.mem_compl, hj, Finset.mem_singleton]
      have h3 : ∀ l, u l = 0 ↔ cf l j = 0 := by
        intro l
        rw [hiff]
        simp only [h2, forall_eq]
        exact Nat.cast_eq_zero
      have h4 : u = levi j := by
        funext l
        unfold levi
        by_cases h : cf l j = 0
        · rw [if_pos h]
          exact (h3 l).2 h
        · rw [if_neg h]
          exact (hu01 l).resolve_left fun h' => h ((h3 l).1 h')
      rcases sum_levi j with h | h | h
      · exact hbad (Or.inr (by rw [h4, h]; exact special₁))
      · exact hbad (Or.inr (by rw [h4, h]; exact special₂))
      · refine hbad (Or.inl ?_)
        simp only [h3] at hg
        omega

/-- **Every vector of values is good.** -/
theorem good {u : Fin 120 → ℤ} (hu : IsT u) : Good u := by
  by_contra hbad
  have hfin : {v : Fin 120 → ℤ | IsT v ∧ ¬ Good v}.Finite :=
    finite_isT.subset fun v hv => hv.1
  obtain ⟨u₀, ⟨hT₀, hb₀⟩, hm₀⟩ := Set.exists_max_image _ g hfin ⟨u, hu, hbad⟩
  have hfin' : {v : Fin 120 → ℤ | (IsT v ∧ ¬ Good v) ∧ g v = g u₀}.Finite :=
    hfin.subset fun v hv => hv.1
  obtain ⟨v, ⟨⟨hT, hb⟩, hg⟩, hm⟩ := Set.exists_max_image _ height hfin' ⟨u₀, ⟨hT₀, hb₀⟩, rfl⟩
  have hmax : ∀ x, IsT x → ¬ Good x → g x ≤ g v := fun x hx hx' => by
    rw [hg]
    exact hm₀ x ⟨hx, hx'⟩
  have hdom : ∀ i, 0 ≤ pr (tau v) i := by
    intro i
    have h1 := hm (act i v) ⟨⟨hT.act i, fun h => hb h.of_act⟩, (g_act i v).trans hg⟩
    rw [height_act] at h1
    omega
  refine hb (good_of_dominant hmax (fun l => ?_) hdom)
  have hp : 0 ≤ p v l := by
    rw [p_eq]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (cz_nonneg l i) (hdom i)
  by_cases hl : v l = 0
  · exact Or.inl ⟨hl, (flip_zero hT hb hmax hl).2⟩
  · have h1 := flip_one hT hb hmax hl
    rcases hT l with h | h | h
    · rw [h] at h1
      omega
    · exact absurd h hl
    · rw [h, one_mul] at h1
      exact Or.inr ⟨h, h1⟩

end EightBound

import BThreeLowerLimit.Statement

set_option autoImplicit false

namespace BThreeLowerLimit

/-- Comparison of powers of four. -/
theorem four_pow_eq {i j : ℕ} (h1 : 4 ^ i ≤ 3 * 4 ^ j) (h2 : 4 ^ j ≤ 3 * 4 ^ i) : i = j := by
  have key : ∀ a b : ℕ, a < b → ¬ 4 ^ b ≤ 3 * 4 ^ a := by
    intro a b hab h
    have h3 : 4 ^ (a + 1) ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hab
    have h4 : 0 < 4 ^ a := by positivity
    rw [pow_succ] at h3
    omega
  rcases lt_trichotomy i j with h | h | h
  · exact absurd h2 (key _ _ h)
  · exact h
  · exact absurd h1 (key _ _ h)

/-- Sums of at most three powers of four determine the summands. -/
theorem powers_unique (n : ℕ) (hn : n ≤ 3) : ∀ I J : Multiset ℕ,
    (∀ i ∈ I, i ∈ Set.range fun k : ℕ => 4 ^ k) → (∀ j ∈ J, j ∈ Set.range fun k : ℕ => 4 ^ k) →
    I.card = n → J.card = n → I.sum = J.sum → I = J := by
  induction n with
  | zero =>
    intro I J _ _ hI hJ _
    rw [Multiset.card_eq_zero.1 hI, Multiset.card_eq_zero.1 hJ]
  | succ n ih =>
    intro I J hI hJ cI cJ hs
    have nI : I ≠ 0 := by rintro rfl; simp at cI
    have nJ : J ≠ 0 := by rintro rfl; simp at cJ
    obtain ⟨a, ha, hamax⟩ := Multiset.exists_max_image id nI
    obtain ⟨b, hb, hbmax⟩ := Multiset.exists_max_image id nJ
    have h1 : I.sum ≤ (n + 1) * a := by
      have := Multiset.sum_le_card_nsmul I a hamax
      rwa [cI, smul_eq_mul] at this
    have h2 : J.sum ≤ (n + 1) * b := by
      have := Multiset.sum_le_card_nsmul J b hbmax
      rwa [cJ, smul_eq_mul] at this
    have h3 : a ≤ I.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) a ha
    have h4 : b ≤ J.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) b hb
    have h5 : (n + 1) * a ≤ 3 * a := Nat.mul_le_mul_right _ hn
    have h6 : (n + 1) * b ≤ 3 * b := Nat.mul_le_mul_right _ hn
    obtain ⟨i, rfl⟩ := hI a ha
    obtain ⟨j, rfl⟩ := hJ b hb
    have hij : i = j := four_pow_eq (by simp only at *; omega) (by simp only at *; omega)
    subst hij
    obtain ⟨I', rfl⟩ := Multiset.exists_cons_of_mem ha
    obtain ⟨J', rfl⟩ := Multiset.exists_cons_of_mem hb
    congr 1
    refine ih (by omega) I' J' (fun x hx => hI x (Multiset.mem_cons_of_mem hx))
      (fun x hx => hJ x (Multiset.mem_cons_of_mem hx)) ?_ ?_ ?_
    · simpa using cI
    · simpa using cJ
    · simpa using hs

/-- The powers of four form a `B₃` set. -/
theorem isBThree_powers : IsBThree (Set.range fun k : ℕ => 4 ^ k) :=
  powers_unique 3 le_rfl

/-- The powers of four form an infinite set. -/
theorem infinite_powers : (Set.range fun k : ℕ => 4 ^ k).Infinite :=
  Set.infinite_range_of_injective (Nat.pow_right_injective (le_refl 4 |>.trans' (by norm_num)))

/-- The hypotheses of `Statement` are satisfiable. -/
theorem witness : ∃ A : Set ℕ, ∃ _ : IsBThree A, True :=
  ⟨_, isBThree_powers, trivial⟩

/-- The whole set of positive integers is not a `B₃` set: `1 + 1 + 4 = 2 + 2 + 2`. -/
theorem not_isBThree_univ : ¬ IsBThree Set.univ := by
  intro h
  have := h {1, 1, 4} {2, 2, 2} (by simp) (by simp) (by simp) (by simp) (by simp)
  have h1 : (4 : ℕ) ∈ ({2, 2, 2} : Multiset ℕ) := by rw [← this]; simp
  simp at h1

end BThreeLowerLimit

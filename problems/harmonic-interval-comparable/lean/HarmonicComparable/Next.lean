import HarmonicComparable.Localization

set_option autoImplicit false

/-!
# The next question: finiteness of `erdos_288` through the quadruples `Q K`

`Q K` is the set of quadruples `(c, d, a, B)` with `1 ≤ c ≤ d < a ≤ B`, `2c ≤ d`,
`2 (B - a + 1) < d`, `d^K < B` and `H(c, d) + H(a, B) ∈ ℕ`.

`finite_iff_exists_Q`: the set of `erdos_288` is finite if and only if `Q K` is finite for some
`K`; `finite_Q_of_finite`: if it is finite, then `Q K` is finite for every `K`. Every quadruple is
a pair of the set (its sum is positive); every pair of the localized form `LocalForm K` is one of
the two ordered pairs of a quadruple of `Q K`; the other pairs are finitely many by
`localization`.
-/

namespace HarmonicComparable

open Finset

/-- The set of `erdos_288`. -/
def SolSet : Set (Fin 2 → ℕ+ × ℕ+) :=
  { I | ∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n }

/-- The quadruples `(c, d, a, B)` of the next question (`x = (c, d, a, B)`). -/
def Q (K : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  { x | 1 ≤ x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧ 2 * x.1 ≤ x.2.1 ∧
      2 * (x.2.2.2 - x.2.2.1 + 1) < x.2.1 ∧ x.2.1 ^ K < x.2.2.2 ∧
      ∃ m : ℕ, (∑ n ∈ Finset.Icc x.1 x.2.1, (1 : ℚ) / n)
        + (∑ n ∈ Finset.Icc x.2.2.1 x.2.2.2, (1 : ℚ) / n) = m }

/-- The ordered pair `[c, d], [a, B]` of a quadruple. -/
def pairLow (x : ℕ × ℕ × ℕ × ℕ) : Fin 2 → ℕ+ × ℕ+ :=
  ![(x.1.toPNat', x.2.1.toPNat'), (x.2.2.1.toPNat', x.2.2.2.toPNat')]

/-- The ordered pair `[a, B], [c, d]` of a quadruple. -/
def pairHigh (x : ℕ × ℕ × ℕ × ℕ) : Fin 2 → ℕ+ × ℕ+ :=
  ![(x.2.2.1.toPNat', x.2.2.2.toPNat'), (x.1.toPNat', x.2.1.toPNat')]

theorem sum_pairLow (x : ℕ × ℕ × ℕ × ℕ)
    (h1 : 1 ≤ x.1) (h2 : x.1 ≤ x.2.1) (h3 : x.2.1 < x.2.2.1) (h4 : x.2.2.1 ≤ x.2.2.2) :
    (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (pairLow x j).1 (pairLow x j).2, (nⱼ⁻¹ : ℚ))
      = (∑ n ∈ Finset.Icc x.1 x.2.1, (1 : ℚ) / n)
        + (∑ n ∈ Finset.Icc x.2.2.1 x.2.2.2, (1 : ℚ) / n) := by
  rw [Fin.sum_univ_two, sum_Icc_pnat, sum_Icc_pnat]
  simp only [pairLow, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [PNat.toPNat'_coe (by omega : 0 < x.1), PNat.toPNat'_coe (by omega : 0 < x.2.1),
    PNat.toPNat'_coe (by omega : 0 < x.2.2.1), PNat.toPNat'_coe (by omega : 0 < x.2.2.2)]

/-- Every quadruple of `Q K` gives a pair of the set of `erdos_288`. -/
theorem pairLow_mem (K : ℕ) (x : ℕ × ℕ × ℕ × ℕ) (hx : x ∈ Q K) : pairLow x ∈ SolSet := by
  obtain ⟨h1, h2, h3, h4, -, -, -, m, hm⟩ := hx
  have hs := sum_pairLow x h1 h2 h3 h4
  have hpos : (0 : ℚ) < (∑ n ∈ Finset.Icc x.1 x.2.1, (1 : ℚ) / n)
      + (∑ n ∈ Finset.Icc x.2.2.1 x.2.2.2, (1 : ℚ) / n) := by
    have hL : (0 : ℚ) < ∑ n ∈ Finset.Icc x.1 x.2.1, (1 : ℚ) / n := by
      refine Finset.sum_pos (fun n hn => ?_) ⟨x.1, Finset.mem_Icc.2 ⟨le_rfl, h2⟩⟩
      have := (Finset.mem_Icc.1 hn).1
      have : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hT : (0 : ℚ) ≤ ∑ n ∈ Finset.Icc x.2.2.1 x.2.2.2, (1 : ℚ) / n :=
      Finset.sum_nonneg fun n _ => by positivity
    linarith
  have hm0 : 0 < m := by
    have : (0 : ℚ) < m := hm ▸ hpos
    exact_mod_cast this
  intro j
  refine ⟨?_, m.toPNat', ?_⟩
  · fin_cases j
    · change x.1.toPNat' ≤ x.2.1.toPNat'
      rw [← PNat.coe_le_coe, PNat.toPNat'_coe (by omega), PNat.toPNat'_coe (by omega)]
      exact h2
    · change x.2.2.1.toPNat' ≤ x.2.2.2.toPNat'
      rw [← PNat.coe_le_coe, PNat.toPNat'_coe (by omega), PNat.toPNat'_coe (by omega)]
      exact h4
  · rw [hs, hm, PNat.toPNat'_coe hm0]

/-- The map `x ↦ pairLow x` is injective on quadruples of positive integers. -/
theorem pairLow_injOn (s : Set (ℕ × ℕ × ℕ × ℕ))
    (hs : ∀ x ∈ s, 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2) : Set.InjOn pairLow s := by
  intro x hx y hy hxy
  obtain ⟨a1, a2, a3, a4⟩ := hs x hx
  obtain ⟨b1, b2, b3, b4⟩ := hs y hy
  have e0 := congrFun hxy 0
  have e1 := congrFun hxy 1
  simp only [pairLow, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq] at e0 e1
  have f1 := congrArg (fun q : ℕ+ => (q : ℕ)) e0.1
  have f2 := congrArg (fun q : ℕ+ => (q : ℕ)) e0.2
  have f3 := congrArg (fun q : ℕ+ => (q : ℕ)) e1.1
  have f4 := congrArg (fun q : ℕ+ => (q : ℕ)) e1.2
  simp only [PNat.toPNat'_coe a1, PNat.toPNat'_coe a2, PNat.toPNat'_coe a3, PNat.toPNat'_coe a4,
    PNat.toPNat'_coe b1, PNat.toPNat'_coe b2, PNat.toPNat'_coe b3, PNat.toPNat'_coe b4]
    at f1 f2 f3 f4
  ext <;> assumption

/-- **If the set of `erdos_288` is finite, then `Q K` is finite for every `K`.** -/
theorem finite_Q_of_finite (h : SolSet.Finite) (K : ℕ) : (Q K).Finite := by
  refine Set.Finite.of_finite_image (h.subset ?_) (pairLow_injOn (Q K) fun x hx => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact pairLow_mem K x hx
  · obtain ⟨h1, h2, h3, h4, -⟩ := hx
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- A pair of the localized form is one of the two ordered pairs of a quadruple of `Q K`. -/
theorem localForm_mem (K : ℕ) (I : Fin 2 → ℕ+ × ℕ+) (hI : I ∈ SolSet) (hL : LocalForm K I) :
    I ∈ pairLow '' Q K ∪ pairHigh '' Q K := by
  obtain ⟨i, i', hii', hda, hcd2, hk, hK, n, hn, -, -⟩ := hL
  have hle : ∀ j, ((I j).1 : ℕ) ≤ (I j).2 := fun j => (PNat.coe_le_coe _ _).2 (hI j).1
  have hsum := hn
  rw [Fin.sum_univ_two, sum_Icc_pnat, sum_Icc_pnat] at hsum
  fin_cases i <;> fin_cases i'
  · exact absurd rfl hii'
  · refine Or.inl ⟨(((I 0).1 : ℕ), ((I 0).2 : ℕ), ((I 1).1 : ℕ), ((I 1).2 : ℕ)), ?_, ?_⟩
    · exact ⟨(I 0).1.pos, hle 0, hda, hle 1, hcd2, hk, hK, n, by rw [hsum]⟩
    · funext j
      fin_cases j <;> simp [pairLow, PNat.coe_toPNat']
  · refine Or.inr ⟨(((I 1).1 : ℕ), ((I 1).2 : ℕ), ((I 0).1 : ℕ), ((I 0).2 : ℕ)), ?_, ?_⟩
    · exact ⟨(I 1).1.pos, hle 1, hda, hle 0, hcd2, hk, hK, n, by rw [add_comm, hsum]⟩
    · funext j
      fin_cases j <;> simp [pairHigh, PNat.coe_toPNat']
  · exact absurd rfl hii'

/-- **The next question.** The set of `erdos_288` is finite if and only if `Q K` is finite for
some `K`. -/
theorem finite_iff_exists_Q : SolSet.Finite ↔ ∃ K, (Q K).Finite := by
  constructor
  · exact fun h => ⟨0, finite_Q_of_finite h 0⟩
  · rintro ⟨K, hK⟩
    refine ((localization K).union ((hK.image pairLow).union (hK.image pairHigh))).subset ?_
    intro I hI
    by_cases hL : LocalForm K I
    · exact Or.inr (localForm_mem K I hI hL)
    · exact Or.inl ⟨hI, hL⟩

end HarmonicComparable

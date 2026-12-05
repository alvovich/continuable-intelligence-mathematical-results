import HarmonicComparable.Transfer
import HarmonicComparable.Bound

set_option autoImplicit false

/-!
# Intersecting pairs and connected unions are finite

Copied from the Lean project of the note on tuples of harmonic intervals whose union is an
interval (namespace renamed):
`StatementTwo` is the set of pairs of `erdos_288` whose intervals intersect, `StatementConnected`
the set of `k`-tuples whose union is an interval. `connected_finite` bounds every end of such a
tuple by `bound k`; `two_finite` reduces intersecting pairs to the case `k = 2`.
-/

namespace HarmonicComparable

/-- The pairs of intervals of the set of `erdos_288` which intersect. -/
def StatementTwo : Prop :=
  Set.Finite { I : Fin 2 → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n) ∧
    (Set.Icc (I 0).1 (I 0).2 ∩ Set.Icc (I 1).1 (I 1).2).Nonempty }

/-- The `k`-tuples of intervals whose union is an interval. -/
def StatementConnected : Prop :=
  ∀ k, Set.Finite { I : Fin k → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n) ∧
    ∃ a b : ℕ+, (⋃ j, Set.Icc (I j).1 (I j).2) = Set.Icc a b }

/-- The bound on the largest element of a tuple of `k` intervals with an interval as union and a
positive integral sum of reciprocals. -/
def bound (k : ℕ) : ℕ := 2 * (k + 1) * (k * (2 * (k + 1)) * (2 * (k + 1)).factorial)

/-- Every tuple of the set of `StatementConnected` for `k ≥ 1` has its ends below `bound k`. -/
theorem ends_lt_bound {k : ℕ} (hk : 1 ≤ k) {I : Fin k → ℕ+ × ℕ+}
    (hI : ∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n)
    {a b : ℕ+} (hU : (⋃ j, Set.Icc (I j).1 (I j).2) = Set.Icc a b) :
    ∀ j, ((I j).1 : ℕ) ≤ (I j).2 ∧ ((I j).2 : ℕ) < bound k := by
  have hmemU : ∀ j, ∀ m : ℕ+, (I j).1 ≤ m → m ≤ (I j).2 → a ≤ m ∧ m ≤ b := by
    intro j m h1 h2
    have hm : m ∈ ⋃ j, Set.Icc (I j).1 (I j).2 := Set.mem_iUnion.2 ⟨j, h1, h2⟩
    rw [hU] at hm
    exact hm
  have hxa : ∀ j, (a : ℕ) ≤ (I j).1 := fun j =>
    (PNat.coe_le_coe _ _).2 (hmemU j _ le_rfl (hI j).1).1
  have hyB : ∀ j, ((I j).2 : ℕ) ≤ b := fun j =>
    (PNat.coe_le_coe _ _).2 (hmemU j _ (hI j).1 le_rfl).2
  have hcov : ∀ m : ℕ, (a : ℕ) ≤ m → m ≤ b → ∃ j, ((I j).1 : ℕ) ≤ m ∧ m ≤ (I j).2 := by
    intro m h1 h2
    have hm : 0 < m := lt_of_lt_of_le a.pos h1
    have hmem : (⟨m, hm⟩ : ℕ+) ∈ Set.Icc a b :=
      ⟨(PNat.coe_le_coe _ _).1 h1, (PNat.coe_le_coe _ _).1 h2⟩
    rw [← hU] at hmem
    obtain ⟨j, hj1, hj2⟩ := Set.mem_iUnion.1 hmem
    exact ⟨j, (PNat.coe_le_coe _ _).2 hj1, (PNat.coe_le_coe _ _).2 hj2⟩
  obtain ⟨n, hn⟩ := (hI ⟨0, hk⟩).2
  simp only [sum_Icc_pnat] at hn
  have hb : (b : ℕ) < bound k :=
    connected_bound hk (x := fun j => ((I j).1 : ℕ)) (y := fun j => ((I j).2 : ℕ)) a.pos hxa hyB
      hcov ⟨n, n.pos, hn⟩
  intro j
  exact ⟨(PNat.coe_le_coe _ _).2 (hI j).1, (hyB j).trans_lt hb⟩

/-- For every `k`, the `k`-tuples of intervals with an interval as union and a positive integral
sum of reciprocals form a finite set. -/
theorem connected_finite : StatementConnected := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Set.Subsingleton.finite fun x _ y _ => funext fun i => i.elim0
  refine (Set.Finite.pi (t := fun _ : Fin k => Set.Iic (Nat.succPNat (bound k),
    Nat.succPNat (bound k))) fun _ => Set.finite_Iic _).subset ?_
  rintro I ⟨hI, a, b, hU⟩
  rw [Set.mem_univ_pi]
  intro j
  obtain ⟨h1, h2⟩ := ends_lt_bound hk hI hU j
  rw [Set.mem_Iic, Prod.le_def]
  constructor
  · rw [← PNat.coe_le_coe, Nat.succPNat_coe]
    omega
  · rw [← PNat.coe_le_coe, Nat.succPNat_coe]
    omega

/-- The pairs of intervals of `erdos_288` which intersect form a finite set. -/
theorem two_finite : StatementTwo := by
  refine (connected_finite 2).subset ?_
  rintro I ⟨hI, m, hm0, hm1⟩
  refine ⟨hI, min (I 0).1 (I 1).1, max (I 0).2 (I 1).2, ?_⟩
  have h : (⋃ j, Set.Icc (I j).1 (I j).2) = Set.Icc (I 0).1 (I 0).2 ∪ Set.Icc (I 1).1 (I 1).2 := by
    ext x
    simp only [Set.mem_iUnion, Fin.exists_fin_two, Set.mem_union]
  rw [h]
  exact Set.Icc_union_Icc' (hm1.1.trans hm0.2) (hm0.1.trans hm1.2)

end HarmonicComparable

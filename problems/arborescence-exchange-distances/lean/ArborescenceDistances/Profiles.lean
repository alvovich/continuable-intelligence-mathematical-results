import ArborescenceDistances.Candidates
import ArborescenceDistances.PolyLocalCheck

/-! # Feasible bounded count vectors are computed from actual arc identifiers -/

namespace ArborescenceDistances

open Finset

namespace Digraph
variable {V A : Type*} {b : ℕ} (D : Digraph V A b)
variable [LinearOrder V] [Fintype V] [LinearOrder A] [Fintype A]

/-- Each local class multiplicity is at most the number of packed trees. -/
abbrev Profile (c : Fin (b + 1)) (k : ℕ) := D.BlockClass c → Fin (k + 1)

/-- Read the profile of an input selection. On feasible inputs, truncation is inactive. -/
def profileOf (c : Fin (b + 1)) (k : ℕ) (S T X : Finset A) : D.Profile c k :=
  fun p => ⟨min k (counts (D.refinedKey c S T) X (D.keyProjection c p)),
    Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- Canonical representative using the given order on the original identifiers. -/
def profileRepresentative (c : Fin (b + 1)) {k : ℕ}
    (S T : Finset A) (q : D.Profile c k) : Finset A :=
  canonicalCandidate univ (D.compactKey c S T) (fun p => (q p).val)

/-- Check capacities first, then check feasibility of the canonical representative. -/
def profileAccept (base : D.SourceVertex) (c : Fin (b + 1)) {k : ℕ} (fixed : Option V)
    (S T : Finset A) (q : D.Profile c k) : Bool :=
  capacityOK univ (D.compactKey c S T) (fun p => (q p).val) &&
    D.localAcceptPoly base c (D.profileRepresentative c S T q) k fixed

omit [Fintype V] [Fintype A] in
theorem profileOf_val [Finite A] {k : ℕ} {fixed : Option V} {c : Fin (b + 1)}
    (S T X : D.LocalState k fixed c) (p : D.BlockClass c) :
    (D.profileOf c k S.1 T.1 X.1 p).val = D.localCounts S T X (D.keyProjection c p) := by
  change min k (D.localCounts S T X _) = _
  exact min_eq_right (D.count_le_local_k S T X _)

omit [Fintype V] [Fintype A] in
theorem profileOf_eq_iff [Finite A] {k : ℕ} {fixed : Option V} {c : Fin (b + 1)}
    (S T X Y : D.LocalState k fixed c) :
    D.profileOf c k S.1 T.1 X.1 = D.profileOf c k S.1 T.1 Y.1 ↔
      D.localCounts S T X = D.localCounts S T Y := by
  constructor
  · intro h
    funext p
    by_cases hp : p ∈ Set.range (D.keyProjection c)
    · obtain ⟨q, rfl⟩ := hp
      rw [← D.profileOf_val S T X q, ← D.profileOf_val S T Y q, h]
    · rw [D.count_zero_off_class S T X p hp, D.count_zero_off_class S T Y p hp]
  · intro h
    funext q
    apply Fin.ext
    rw [D.profileOf_val, D.profileOf_val, h]

omit [Fintype V] [Fintype A] in
private theorem count_filter_compact (c : Fin (b + 1)) (S T X : Finset A) (p : D.BlockClass c) :
    (X.filter (fun a => D.compactKey c S T a = some p)).card =
      counts (D.refinedKey c S T) X (D.keyProjection c p) := by
  unfold counts
  congr 1
  ext a
  simp only [mem_filter, D.compactKey_exact]

theorem profileRepresentative_support {c : Fin (b + 1)} {k : ℕ}
    (S T : Finset A) (q : D.Profile c k) :
    ∀ a ∈ D.profileRepresentative c S T q, D.block (D.head a) = c := by
  intro a ha
  obtain ⟨_, p, hp⟩ := canonicalCandidate_supported _ _ _ ha
  exact D.supported_of_compactKey c S T hp

theorem profileAccept_contents (base : D.SourceVertex) {c : Fin (b + 1)} {k : ℕ}
    {fixed : Option V} (fixed_in : ∀ v, fixed = some v → D.block v = 0)
    (S T : Finset A) (q : D.Profile c k)
    (accept : D.profileAccept base c fixed S T q = true) :
    D.LocalFeasible k fixed c (D.profileRepresentative c S T q) ∧
      D.profileOf c k S T (D.profileRepresentative c S T q) = q := by
  obtain ⟨caps, good⟩ := Bool.and_eq_true_iff.mp accept
  refine ⟨(D.localAcceptPoly_correct base
    (D.profileRepresentative_support S T q) fixed_in).mp good, ?_⟩
  funext p
  apply Fin.ext
  have he := (capacityOK_iff univ (D.compactKey c S T) _).mp caps p
  rw [D.count_filter_compact] at he
  change counts (D.refinedKey c S T) (D.profileRepresentative c S T q) _ = _ at he
  change min k (counts (D.refinedKey c S T) (D.profileRepresentative c S T q) _) = _
  rw [he, min_eq_right (Nat.le_of_lt_succ (q p).isLt)]

theorem profileOf_accept (base : D.SourceVertex) {c : Fin (b + 1)} {k : ℕ}
    {fixed : Option V} (fixed_in : ∀ v, fixed = some v → D.block v = 0)
    (S T X : D.LocalState k fixed c) :
    D.profileAccept base c fixed S.1 T.1 (D.profileOf c k S.1 T.1 X.1) = true := by
  let q := D.profileOf c k S.1 T.1 X.1
  let key := D.refinedKey c S.1 T.1
  let U := D.profileRepresentative c S.1 T.1 q
  have cap : capacityOK univ (D.compactKey c S.1 T.1) (fun p => (q p).val) = true := by
    apply decide_eq_true
    intro p
    change (q p).val ≤ _
    rw [show (q p).val = _ from D.profileOf_val S T X p]
    change counts key X.1 (D.keyProjection c p) ≤ _
    rw [← D.count_filter_compact]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have eqCounts : counts key X.1 = counts key U := by
    funext p
    by_cases hp : p ∈ Set.range (D.keyProjection c)
    · obtain ⟨r, rfl⟩ := hp
      have he := (capacityOK_iff univ (D.compactKey c S.1 T.1) _).mp cap r
      rw [D.count_filter_compact] at he
      exact (D.profileOf_val S T X r).symm.trans he.symm
    · have hz : counts key U p = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro a h
        obtain ⟨ha, hkey⟩ := mem_filter.mp h
        obtain ⟨_, r, hr⟩ := canonicalCandidate_supported _ _ _ ha
        exact hp ⟨r, ((D.compactKey_exact c S.1 T.1 r).mp hr).symm.trans hkey⟩
      exact (D.count_zero_off_class S T X p hp).trans hz.symm
  obtain ⟨g, hg, hm⟩ := (counts_eq_iff_perm key X.1 U).mp eqCounts
  have hh (a : A) : D.head (g a) = D.head a :=
    congrArg (fun p : Option V × V × Bool × Bool => p.2.1) (hg a)
  have ht (a : A) : D.localTail c (D.tail (g a)) = D.localTail c (D.tail a) :=
    congrArg Prod.fst (hg a)
  have hf : D.LocalFeasible k fixed c U := hm ▸ D.localFeasible_map X.2 g hh ht
  exact Bool.and_eq_true_iff.mpr ⟨cap,
    (D.localAcceptPoly_correct base (D.profileRepresentative_support S.1 T.1 q) fixed_in).mpr hf⟩

end Digraph
end ArborescenceDistances

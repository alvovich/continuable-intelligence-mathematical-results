import PositiveObservableReduction.Basic

open Matrix
open scoped BigOperators

namespace PositiveObservableReduction

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- A submatrix made of the indicated columns. -/
def subColumns (O : Matrix m n R) (s : Finset n) : Matrix m s R :=
  O.submatrix id Subtype.val

omit [Fintype n] [DecidableEq n] in
theorem mem_columnCone_subColumns {O : Matrix m n R} {s : Finset n} {j : n}
    (hj : j ∈ s) : O.col j ∈ columnCone (subColumns O s) :=
  column_mem_cone (subColumns O s) ⟨j, hj⟩

omit [Fintype n] [DecidableEq n] in
theorem columnCone_subColumns_subset (O : Matrix m n R) {s t : Finset n} (h : s ⊆ t) :
    columnCone (subColumns O s) ⊆ columnCone (subColumns O t) := by
  classical
  let J : Matrix t s R := of fun i j => if i.val = j.val then 1 else 0
  have hJ : Nonnegative J := fun i j => by simp [J]; split <;> simp
  have heq : subColumns O t * J = subColumns O s := by
    ext i j
    change (∑ l : t, O i l.val * (if l.val = j.val then 1 else 0)) = O i j.val
    have hh (l : t) : l.val = j.val ↔ l = ⟨j.val, h j.property⟩ :=
      ⟨fun hl => Subtype.ext hl, fun hl => congrArg Subtype.val hl⟩
    simp [hh, mul_ite]
  rw [← heq]
  exact columnCone_mul_subset _ hJ

omit [DecidableEq n] [IsStrictOrderedRing R] in
theorem columnCone_subColumns_univ (O : Matrix m n R) :
    columnCone (subColumns O Finset.univ) = columnCone O := by
  let U := subColumns O (Finset.univ : Finset n)
  have h : ∀ v : n → R, U *ᵥ (fun i : (Finset.univ : Finset n) => v i) = O *ᵥ v := by
    intro v
    ext a
    exact (Finset.sum_subtype Finset.univ (fun _ => Iff.rfl) (fun j => O a j * v j)).symm
  apply Set.Subset.antisymm
  · rintro z ⟨v, hv, hVz⟩
    let w : n → R := fun i => v ⟨i, Finset.mem_univ i⟩
    have hw : (fun i : (Finset.univ : Finset n) => w i) = v := rfl
    exact ⟨w, fun i => hv _, by rw [← h w, hw, hVz]⟩
  · rintro z ⟨v, hv, hVz⟩
    exact ⟨fun i => v i, fun i => hv i, (h v).trans hVz⟩

omit [IsStrictOrderedRing R] in
theorem exists_minimal_columns (O : Matrix m n R) :
    ∃ s : Finset n, columnCone (subColumns O s) = columnCone O ∧
      ∀ j ∈ s, columnCone (subColumns O (s.erase j)) ≠ columnCone O := by
  classical
  let good : ℕ → Prop := fun k => ∃ s : Finset n, s.card = k ∧
    columnCone (subColumns O s) = columnCone O
  have hex : ∃ k, good k := ⟨_, Finset.univ, rfl, columnCone_subColumns_univ O⟩
  obtain ⟨s, hs, hC⟩ := Nat.find_spec hex
  refine ⟨s, hC, fun j hj h => ?_⟩
  exact (Nat.not_le_of_gt ((Finset.card_erase_lt_of_mem hj).trans_eq hs))
    (Nat.find_min' hex (show good (s.erase j).card from ⟨s.erase j, rfl, h⟩))

omit [Fintype n] [LinearOrder R] [IsStrictOrderedRing R] in
theorem restrict_zero_coefficient (O : Matrix m n R) (s : Finset n) (j : s)
    (x : s → R) (hzero : x j = 0) :
    subColumns O (s.erase j.val) *ᵥ
      (fun i : s.erase j.val => x ⟨i.val, Finset.mem_of_mem_erase i.property⟩) =
      subColumns O s *ᵥ x := by
  classical
  ext a
  change (∑ i : s.erase j.val, O a i.val * x ⟨i.val, Finset.mem_of_mem_erase i.property⟩) =
    ∑ i : s, O a i.val * x i
  rw [← Finset.sum_erase (Finset.univ : Finset s) (a := j) (by simp [hzero])]
  apply Finset.sum_bij (fun i _ => (⟨i.val, Finset.mem_of_mem_erase i.property⟩ : s))
  · intro i _
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp i.property).1
      (congrArg (fun t : s => t.val) h), Finset.mem_univ _⟩
  · intro i _ l _ h
    exact Subtype.ext (congrArg (fun t : s => t.val) h)
  · intro i hi
    have hne : i.val ≠ j.val := fun heq => (Finset.mem_erase.mp hi).1 (Subtype.ext heq)
    exact ⟨⟨i.val, Finset.mem_erase.mpr ⟨hne, i.property⟩⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    rfl

theorem not_mem_erased_cone {O : Matrix m n R} {s : Finset n} (j : s)
    (hC : columnCone (subColumns O s) = columnCone O)
    (hmin : columnCone (subColumns O (s.erase j.val)) ≠ columnCone O) :
    (subColumns O s).col j ∉ columnCone (subColumns O (s.erase j.val)) := by
  classical
  intro hj
  apply hmin
  rw [← hC]
  apply Set.Subset.antisymm (columnCone_subColumns_subset O (Finset.erase_subset _ _))
  have h (i : s) : (subColumns O s).col i ∈ columnCone (subColumns O (s.erase j.val)) := by
    by_cases hi : i = j
    · simpa [hi] using hj
    · have hie : i.val ∈ s.erase j.val :=
        Finset.mem_erase.mpr ⟨fun h => hi (Subtype.ext h), i.property⟩
      exact mem_columnCone_subColumns hie
  obtain ⟨E, hE, hEq⟩ := exists_nonnegative_factor (U := subColumns O (s.erase j.val))
    (V := subColumns O s) (by
      rintro z ⟨x, hx, rfl⟩
      choose w hw hsum using h
      let E : Matrix (s.erase j.val) s R := of fun a b => w b a
      have hE : Nonnegative E := fun a b => hw b a
      have hmul : subColumns O (s.erase j.val) * E = subColumns O s := by
        ext a b
        exact congrFun (hsum b) a
      exact ⟨E *ᵥ x, nonnegative_mulVec hE hx, by rw [mulVec_mulVec, hmul]⟩)
  rw [← hEq]
  exact columnCone_mul_subset _ hE

omit [Fintype n] in
theorem self_coefficient_ge_one {O : Matrix m n R} {s : Finset n} (j : s)
    (hmin : (subColumns O s).col j ∉ columnCone (subColumns O (s.erase j.val)))
    {x : s → R} (hx : ∀ i, 0 ≤ x i) (heq : subColumns O s *ᵥ x = (subColumns O s).col j) :
    1 ≤ x j := by
  classical
  by_contra! hlt
  let y : s → R := fun i => if i = j then 0 else x i
  have hy : ∀ i, 0 ≤ y i := fun i => by simp [y, apply_ite, hx]
  let z : s → R := fun i => (1 - x j)⁻¹ * y i
  have hz : ∀ i, 0 ≤ z i := fun i => mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt.le)) (hy i)
  have hzj : z j = 0 := by simp [z, y]
  apply hmin
  refine ⟨fun i => z ⟨i.val, Finset.mem_of_mem_erase i.property⟩, fun i => hz _, ?_⟩
  rw [restrict_zero_coefficient O s j z hzj]
  have hxy : y + Pi.single j (x j) = x := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [y]
    · simp [y, hi]
  have hcol : subColumns O s *ᵥ y = (1 - x j) • (subColumns O s).col j := by
    have hh := congrArg (fun v : s → R => subColumns O s *ᵥ v) hxy
    simp only [mulVec_add, mulVec_single, heq] at hh
    ext a
    have hh' := congrFun hh a
    change (subColumns O s *ᵥ y) a + (subColumns O s) a j * x j = (subColumns O s) a j at hh'
    change (subColumns O s *ᵥ y) a = (1 - x j) * (subColumns O s) a j
    linarith
  change subColumns O s *ᵥ ((1 - x j)⁻¹ • y) = _
  rw [mulVec_smul, hcol, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_gt hlt)), one_smul]

omit [Fintype n] in
theorem unique_column_coefficients {O : Matrix m n R} {s : Finset n}
    (hO : Nonnegative O) (j : s)
    (hmin : ∀ l : s, (subColumns O s).col l ∉ columnCone (subColumns O (s.erase l.val)))
    {x : s → R} (hx : ∀ i, 0 ≤ x i) (heq : subColumns O s *ᵥ x = (subColumns O s).col j) :
    x = Pi.single j 1 := by
  classical
  let U := subColumns O s
  have hU : Nonnegative U := fun a l => hO a l.val
  have positive (l : s) : ∃ a, 0 < U a l := by
    by_contra! hn
    apply hmin l
    have hzero : U.col l = 0 := funext fun a => le_antisymm (hn a) (hU a l)
    exact ⟨0, fun _ => le_rfl, by rw [hzero, mulVec_zero]⟩
  have hge : 1 ≤ x j := self_coefficient_ge_one j (hmin j) hx heq
  have hle (a : m) (l : s) : U a l * x l ≤ U a j := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun k : s => U a k * x k)
      (fun k _ => mul_nonneg (hU a k) (hx k)) (Finset.mem_univ l)
    change U a l * x l ≤ (U *ᵥ x) a at h
    simpa only [U, heq, Matrix.col_apply] using h
  obtain ⟨a, ha⟩ := positive j
  have he : x j = 1 := by nlinarith [hle a j]
  funext l
  by_cases hl : l = j
  · subst l
    simp [he]
  · obtain ⟨b, hb⟩ := positive l
    have hsum := congrFun heq b
    change (∑ k : s, U b k * x k) = U b j at hsum
    have hrest : (∑ k ∈ Finset.univ.erase j, U b k * x k) = 0 := by
      have hs := Finset.sum_erase_add (Finset.univ : Finset s)
        (fun k : s => U b k * x k) (Finset.mem_univ j)
      rw [he, mul_one, hsum] at hs
      exact add_right_cancel (by simpa only [zero_add] using hs)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hU b k) (hx k))).mp hrest l
        (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
    simp [hl, (mul_eq_zero.mp hterm).resolve_left hb.ne']

theorem nonnegative_idempotent_factor {P : Matrix n n R} (hP : Nonnegative P)
    (hPP : P * P = P) :
    ∃ s : Finset n, ∃ E : Matrix s n R,
      Nonnegative (subColumns P s) ∧ Nonnegative E ∧
      subColumns P s * E = P ∧ E * subColumns P s = 1 := by
  classical
  obtain ⟨s, hC, hmin⟩ := exists_minimal_columns P
  let J := subColumns P s
  obtain ⟨E, hE, hJE⟩ := exists_nonnegative_factor hC.ge
  have hJ : Nonnegative J := fun a l => hP a l.val
  have hPJ : P * J = J := by
    ext a l
    exact congrFun (congrFun hPP a) l.val
  refine ⟨s, E, hJ, hE, hJE, Matrix.ext_of_mulVec_single fun j => ?_⟩
  rw [← mulVec_mulVec, mulVec_single_one, one_mulVec]
  have hx : ∀ l, 0 ≤ (E *ᵥ J.col j) l := nonnegative_mulVec hE (fun a => hJ a j)
  have hj : J *ᵥ (E *ᵥ J.col j) = J.col j := by
    rw [mulVec_mulVec, hJE, ← mulVec_single_one J j, mulVec_mulVec, hPJ, mulVec_single_one]
  exact unique_column_coefficients hP j
    (fun l => not_mem_erased_cone l hC (hmin l.val l.property)) hx hj

omit [DecidableEq n] in
theorem projector_implies_split [Fintype m] {O : Matrix m n R} (h : PositiveProjector O) :
    PositiveSplit O := by
  classical
  obtain ⟨P, hP, hPP, hker⟩ := h
  obtain ⟨s, E, hJ, hE, hJE, hEJ⟩ := nonnegative_idempotent_factor hP hPP
  let J := subColumns P s
  have hEker : LinearMap.ker E.mulVecLin = LinearMap.ker O.mulVecLin := by
    rw [← split_kernel hEJ, hJE, hker]
  have hc := rank_eq_of_split hEJ hEker
  let e : s ≃ Fin O.rank := Fintype.equivFinOfCardEq hc.symm
  let E' : Matrix (Fin O.rank) n R := E.submatrix e.symm id
  let J' : Matrix n (Fin O.rank) R := J.submatrix id e.symm
  have hE' (x : n → R) : E' *ᵥ x = fun i => (E *ᵥ x) (e.symm i) := rfl
  refine ⟨E', J', fun i a => hE (e.symm i) a, fun a i => hJ a (e.symm i), ?_, ?_⟩
  · ext i j
    change (E * J) (e.symm i) (e.symm j) = (1 : Matrix (Fin O.rank) (Fin O.rank) R) i j
    rw [hEJ, Matrix.one_apply, Matrix.one_apply]
    simp
  · rw [← hEker]
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, hE']
    constructor
    · intro hx
      funext j
      simpa using congrFun hx (e j)
    · intro hx
      funext j
      exact congrFun hx (e.symm j)

omit [DecidableEq n] in
theorem exact_criterion [Fintype m] (O : Matrix m n R) :
    (PositiveSplit O ↔ SimplicialColumns O) ∧
    (PositiveSplit O ↔ PositiveProjector O) ∧
    (PositiveSplit O ↔ Feasible O) :=
  ⟨⟨split_implies_simplicial, simplicial_implies_split⟩,
   ⟨split_implies_projector, projector_implies_split⟩,
   ⟨fun h => (projector_iff_feasible O).mp (split_implies_projector h),
     fun h => projector_implies_split ((projector_iff_feasible O).mpr h)⟩⟩

omit [DecidableEq n] in
theorem finite_test [Fintype m] {p : Type*} [Fintype p] {O : Matrix m n R}
    (U : Matrix n p R) (hU : LinearMap.range U.mulVecLin = LinearMap.ker O.mulVecLin) :
    PositiveSplit O ↔ ∃ P : Matrix n n R, Nonnegative P ∧ O * P = O ∧ P * U = 0 :=
  (exact_criterion O).2.2.trans (feasible_iff_matrix U hU)

end PositiveObservableReduction

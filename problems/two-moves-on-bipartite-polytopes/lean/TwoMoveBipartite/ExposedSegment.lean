import TwoMoveBipartite.Geometry

/-! # A connected symmetric difference exposes the full geometric edge -/

namespace TwoMoveBipartite

open Finset Set
open scoped symmDiff

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem incidence_eq_off_difference {I J : Finset V} {v : V} (h : v ∉ I ∆ J) :
    incidence I v = incidence J v := by
  have eq : v ∈ I ↔ v ∈ J := by
    constructor
    · intro hi
      by_contra hj
      exact h (mem_symmDiff.mpr (Or.inl ⟨hi, hj⟩))
    · intro hj
      by_contra hi
      exact h (mem_symmDiff.mpr (Or.inr ⟨hj, hi⟩))
  simp only [incidence, eq]

omit [Fintype V] in
private theorem support_coordinate_value {I J : Finset V} {v : V} (h : v ∈ I ∆ J) :
    (incidence I v = 1 ∧ incidence J v = 0) ∨ (incidence I v = 0 ∧ incidence J v = 1) := by
  rcases mem_symmDiff.mp h with h | h
  · exact Or.inl ⟨incidence_apply_mem h.1, incidence_apply_notMem h.2⟩
  · exact Or.inr ⟨incidence_apply_notMem h.2, incidence_apply_mem h.1⟩

omit [Fintype V] in
/-- The tight inequalities common to the two proposed endpoints. -/
def tightConditions (G : SimpleGraph V) (I J : Finset V) (x : V → ℝ) : Prop :=
  (∀ v, v ∉ I ∆ J → x v = incidence I v) ∧
    ∀ u v, u ∈ I ∆ J → v ∈ I ∆ J → G.Adj u v → x u + x v = 1

open scoped Classical in
noncomputable def faceAt (G : SimpleGraph V) (I J : Finset V) :
    Option (V ⊕ (V × V)) → Set (V → ℝ)
  | none => independentPolytope G
  | some (.inl v) =>
    if v ∈ I ∆ J then independentPolytope G
    else if v ∈ I then {x | x ∈ independentPolytope G ∧ coordinate v x = 1}
    else {x | x ∈ independentPolytope G ∧ (-coordinate v) x = 0}
  | some (.inr (u, v)) =>
    if u ∈ I ∆ J ∧ v ∈ I ∆ J ∧ G.Adj u v then
      {x | x ∈ independentPolytope G ∧ (coordinate u + coordinate v) x = 1}
    else independentPolytope G

omit [Fintype V] in
theorem faceAt_exposed (I J : Finset V) (idx : Option (V ⊕ (V × V))) :
    IsExposed ℝ (independentPolytope G) (faceAt G I J idx) := by
  classical
  cases idx with
  | none => exact IsExposed.refl _
  | some idx =>
    cases idx with
    | inl v =>
      by_cases hd : v ∈ I ∆ J
      · simpa only [faceAt, if_pos hd] using IsExposed.refl (independentPolytope G)
      · by_cases hi : v ∈ I
        · rw [faceAt, if_neg hd, if_pos hi]
          exact linear_eq_exposed _ _ (fun _ hx => polytope_le_one hx v)
        · rw [faceAt, if_neg hd, if_neg hi]
          exact linear_eq_exposed _ _ (fun _ hx => by
            simpa only [neg_apply, coordinate_apply, neg_nonpos]
              using polytope_nonnegative hx v)
    | inr pair =>
      obtain ⟨u, v⟩ := pair
      by_cases h : u ∈ I ∆ J ∧ v ∈ I ∆ J ∧ G.Adj u v
      · rw [faceAt, if_pos h]
        exact linear_eq_exposed _ _ (fun _ hx => polytope_adj_sum_le_one hx h.2.2)
      · simpa only [faceAt, if_neg h] using IsExposed.refl (independentPolytope G)

open scoped Classical in
/-- The finitely many supporting slices, including the entire polytope. -/
noncomputable def faceFamily (G : SimpleGraph V) (I J : Finset V) : Finset (Set (V → ℝ)) :=
  univ.image (faceAt G I J)

theorem tight_face_eq_sInter (I J : Finset V) :
    {x | x ∈ independentPolytope G ∧ tightConditions G I J x} =
      ⋂₀ (faceFamily G I J : Set (Set (V → ℝ))) := by
  classical
  ext x
  constructor
  · rintro ⟨hP, out, edges⟩
    apply mem_sInter.mpr
    intro f hf
    obtain ⟨idx, _, rfl⟩ := mem_image.mp hf
    cases idx with
    | none => exact hP
    | some idx =>
      cases idx with
      | inl v =>
        by_cases hd : v ∈ I ∆ J
        · simpa only [faceAt, if_pos hd] using hP
        · by_cases hi : v ∈ I
          · rw [faceAt, if_neg hd, if_pos hi]
            exact ⟨hP, (out v hd).trans (incidence_apply_mem hi)⟩
          · rw [faceAt, if_neg hd, if_neg hi]
            refine ⟨hP, ?_⟩
            simp only [neg_apply, coordinate_apply, out v hd,
              incidence_apply_notMem hi, neg_zero]
      | inr pair =>
        obtain ⟨u, v⟩ := pair
        by_cases h : u ∈ I ∆ J ∧ v ∈ I ∆ J ∧ G.Adj u v
        · rw [faceAt, if_pos h]
          exact ⟨hP, edges u v h.1 h.2.1 h.2.2⟩
        · simpa only [faceAt, if_neg h] using hP
  · intro hx
    have get (idx : Option (V ⊕ (V × V))) : x ∈ faceAt G I J idx :=
      (mem_sInter.mp hx) _ (mem_image_of_mem _ (mem_univ idx))
    refine ⟨get none, ?_, ?_⟩
    · intro v hd
      have step := get (some (.inl v))
      by_cases hi : v ∈ I
      · rw [faceAt, if_neg hd, if_pos hi] at step
        exact step.2.trans (incidence_apply_mem hi).symm
      · rw [faceAt, if_neg hd, if_neg hi] at step
        rw [incidence_apply_notMem hi]
        simpa only [neg_apply, coordinate_apply, neg_eq_zero] using step.2
    · intro u v hu hv e
      have h := get (some (.inr (u, v)))
      rw [faceAt, if_pos (show u ∈ I ∆ J ∧ v ∈ I ∆ J ∧ G.Adj u v from ⟨hu, hv, e⟩)] at h
      exact h.2

omit [Fintype V] in
theorem tight_face_exposed [Finite V] (I J : Finset V) :
    IsExposed ℝ (independentPolytope G)
      {x | x ∈ independentPolytope G ∧ tightConditions G I J x} := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rw [tight_face_eq_sInter]
  have hf : (faceFamily G I J).Nonempty := ⟨_, mem_image_of_mem _ (mem_univ none)⟩
  apply IsExposed.sInter hf
  intro f hm
  obtain ⟨idx, _, rfl⟩ := mem_image.mp hm
  exact faceAt_exposed I J idx

omit [Fintype V] in
private theorem affine_incidence_tight {I J : Finset V}
    (hi : Independent G I) (hj : Independent G J)
    {a b : ℝ} (hab : a + b = 1) :
    tightConditions G I J (a • incidence I + b • incidence J) := by
  constructor
  · intro v hv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← incidence_eq_off_difference hv,
      ← add_mul, hab, one_mul]
  · intro u v hu hv e
    obtain ⟨h1, h2⟩ := independent_incidence_at_least_one hi hj hu hv e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = a * (incidence I u + incidence I v) + b * (incidence J u + incidence J v) := by ring
      _ = _ := by rw [h1, h2, mul_one, mul_one, hab]

omit [Fintype V] in
theorem tight_face_eq_segment {I J : Finset V} (hi : Independent G I) (hj : Independent G J)
    (conn : Move G I J) :
    {x | x ∈ independentPolytope G ∧ tightConditions G I J x} =
      segment ℝ (incidence I) (incidence J) := by
  ext x
  constructor
  · rintro ⟨hP, ht⟩
    obtain ⟨r, hr, reach⟩ := conn
    let a : ℝ := if r ∈ I then x r else 1 - x r
    let y : V → ℝ := a • incidence I + (1 - a) • incidence J
    have ha : 0 ≤ a ∧ a ≤ 1 := by
      have lo := polytope_nonnegative hP r
      have hi := polytope_le_one hP r
      by_cases h : r ∈ I <;> simp only [a, h, if_true, if_false] <;> constructor <;> linarith
    have hy : tightConditions G I J y := affine_incidence_tight hi hj (by ring)
    have at_anchor : x r = y r := by
      rcases mem_symmDiff.mp hr with h | h
      · simp [y, a, incidence, h.1, h.2]
      · simp [y, a, incidence, h.1, h.2]
    have ext_eq : y = x := by
      funext v
      by_cases hv : v ∈ I ∆ J
      · symm
        exact (reach v hv).stays (P := fun u => x u = y u) at_anchor (fun u v hu hv e eq => by
          have hx₁ := ht.2 u v hu hv e
          have hy₁ := hy.2 u v hu hv e
          linarith)
      · exact (hy.1 v hv).trans (ht.1 v hv).symm
    exact ⟨a, 1 - a, ha.1, by linarith [ha.2], by ring, ext_eq⟩
  · rintro ⟨a, b, ha, hb, hsum, rfl⟩
    exact ⟨convex_independentPolytope G (incidence_mem_polytope hi) (incidence_mem_polytope hj)
      ha hb hsum, affine_incidence_tight hi hj hsum⟩

omit [Fintype V] in
/-- The exposed face is precisely the line segment between the original incidence vectors. -/
theorem edge_of_connected_difference [Finite V] {I J : Finset V} (hi : Independent G I)
    (hj : Independent G J) (conn : Move G I J) : PolytopeEdge G I J := by
  refine ⟨conn.ne, ?_⟩
  rw [← tight_face_eq_segment hi hj conn]
  exact tight_face_exposed I J

end TwoMoveBipartite

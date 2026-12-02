import DoubleTreeMinors.Identity

/-! # Independent-set floors and minimum side buffers on an actual double -/

open Finset

namespace DoubleTreeMinors

variable {V : Type*} [Fintype V]

section Tar

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- One independent-set addition or removal above a fixed size floor. -/
def TarStep (G : SimpleGraph W) (floor : ℕ) (A B : Finset W) : Prop :=
  G.IsIndepSet (↑A : Set W) ∧ G.IsIndepSet (↑B : Set W) ∧
    floor ≤ A.card ∧ floor ≤ B.card ∧ SupportReachability.Step A B

/-- A finite TAR route including an admissible initial state. -/
def TarReach (G : SimpleGraph W) (floor : ℕ) (A B : Finset W) : Prop :=
  G.IsIndepSet (↑A : Set W) ∧ floor ≤ A.card ∧
    Relation.ReflTransGen (TarStep G floor) A B

private theorem step_compl {A B : Finset W} (h : SupportReachability.Step A B) :
    SupportReachability.Step Aᶜ Bᶜ := by
  have flip {S T : Finset W} (hST : S ⋖ T) : Tᶜ ⋖ Sᶜ := by
    obtain ⟨v, hv, rfl⟩ := Finset.covBy_iff_exists_insert.mp hST
    exact Finset.covBy_iff_exists_insert.mpr ⟨v, by simp, Finset.insert_compl_insert hv⟩
  exact h.elim (fun hAB => Or.inr (flip hAB)) (fun hBA => Or.inl (flip hBA))

/-- Complementing each state turns an independent-set floor into a cover size cap. -/
theorem tar_reach_iff_cover_reach (G : SimpleGraph W) (k : ℕ) (A B : Finset W) :
    TarReach G (Fintype.card W - k) A B ↔
      SupportReachability.Reach {C : Finset W | G.IsVertexCover (↑C : Set W)} k Aᶜ Bᶜ := by
  have cover (S : Finset W) : G.IsVertexCover (↑(Sᶜ) : Set W) ↔ G.IsIndepSet (↑S : Set W) := by
    rw [Finset.coe_compl, SimpleGraph.isVertexCover_compl]
  have indep (S : Finset W) : G.IsIndepSet (↑(Sᶜ) : Set W) ↔ G.IsVertexCover (↑S : Set W) := by
    rw [Finset.coe_compl, SimpleGraph.isIndepSet_compl_iff_isVertexCover]
  have cap (S : Finset W) : Sᶜ.card ≤ k ↔ Fintype.card W - k ≤ S.card := by
    rw [Finset.card_compl]
    omega
  have floor (S : Finset W) : Fintype.card W - k ≤ Sᶜ.card ↔ S.card ≤ k := by
    simpa using (cap Sᶜ).symm
  constructor
  · rintro ⟨hA, hn, route⟩
    refine ⟨(cover A).mpr hA, (cap A).mpr hn, ?_⟩
    induction route with
    | refl => exact .refl
    | tail _ last ih =>
      exact ih.tail ⟨(cover _).mpr last.1, (cover _).mpr last.2.1,
        (cap _).mpr last.2.2.1, (cap _).mpr last.2.2.2.1, step_compl last.2.2.2.2⟩
  · rintro ⟨hA, hn, route⟩
    have reversed {S T : Finset W}
        (r : Relation.ReflTransGen (SupportReachability.BudgetStep
          {C : Finset W | G.IsVertexCover (↑C : Set W)} k) S T) :
        Relation.ReflTransGen (TarStep G (Fintype.card W - k)) Sᶜ Tᶜ := by
      induction r with
      | refl => exact .refl
      | tail _ last ih =>
        exact ih.tail ⟨(indep _).mpr last.1, (indep _).mpr last.2.1,
          (floor _).mpr last.2.2.1, (floor _).mpr last.2.2.2.1, step_compl last.2.2.2.2⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using (indep Aᶜ).mpr hA
    · simpa using (floor Aᶜ).mpr hn
    · simpa using reversed route

end Tar

private theorem compl_side (s : Bool) [DecidableEq V] :
    (side (V := V) s)ᶜ = side (!s) := by
  ext x
  obtain ⟨v, t⟩ := x
  cases s <;> cases t <;> simp [side]

/-- Complementation changes the side TAR floor into the actual side cover cap. -/
theorem side_tar_iff_cover (G : SimpleGraph V) (b : ℕ) :
    open scoped Classical in
    TarReach (double G) (Fintype.card V - b) (side false) (side true) ↔
    SupportReachability.Reach (doubleCovers G) (Fintype.card V + b) (side false) (side true) := by
  classical
  let n := Fintype.card V
  have hcard : Fintype.card (Copy V) - (n + b) = n - b := by
    simp only [Fintype.card_prod, Fintype.card_bool]
    change n * 2 - (n + b) = n - b
    omega
  rw [← hcard, tar_reach_iff_cover_reach, compl_side, compl_side]
  exact ⟨SupportReachability.reach_symmetric, SupportReachability.reach_symmetric⟩

omit [Fintype V] in
/-- Every finite graph has a path decomposition indexed by a nonempty finite path. -/
theorem pathwidth_exists [Finite V] (G : SimpleGraph V) : ∃ w, HasPathwidthAtMost G w := by
  let : Fintype V := Fintype.ofFinite V
  let D : PathBags (I := Fin 1) G :=
    { bag := fun _ => univ
      covers := fun _ => ⟨0, mem_univ _⟩
      edge := fun _ => ⟨0, mem_univ _, mem_univ _⟩
      interval := fun _ _ _ _ => mem_univ _ }
  exact ⟨Fintype.card V, 1, D, fun _ => by simp [D]⟩

open scoped Classical in
/-- The minimum width over finite path decompositions of the actual base graph. -/
noncomputable def pathwidth (G : SimpleGraph V) : ℕ := Nat.find (pathwidth_exists G)

theorem pathwidth_le_iff (G : SimpleGraph V) (w : ℕ) :
    pathwidth G ≤ w ↔ HasPathwidthAtMost G w := by
  classical
  constructor
  · intro le
    obtain ⟨l, D, bound⟩ := Nat.find_spec (pathwidth_exists G)
    exact ⟨l, D, fun i => (bound i).trans (Nat.add_le_add_right le _)⟩
  · exact Nat.find_min' (pathwidth_exists G)

/-- A nonempty double cannot change sides at zero excess capacity. -/
theorem side_cover_buffer_pos [Nonempty V] (G : SimpleGraph V) {b : ℕ}
    (h : SupportReachability.Reach (doubleCovers G) (Fintype.card V + b) (side false) (side true)) :
    0 < b := by
  classical
  have chain := cover_route_crusade_with_buffer h
  rcases chain.cases_tail with eq | ⟨_, _, step⟩
  · exact (univ_nonempty.ne_empty eq).elim
  · exact (Nat.zero_lt_succ _).trans_le step.2

/-- The minimum side-to-side independent-set buffer is exactly one plus base pathwidth. -/
theorem side_tar_iff_pathwidth [Nonempty V] (G : SimpleGraph V) (b : ℕ) :
    open scoped Classical in
    TarReach (double G) (Fintype.card V - b) (side false) (side true) ↔ pathwidth G + 1 ≤ b := by
  rw [side_tar_iff_cover]
  cases b with
  | zero =>
    exact ⟨fun h => (Nat.not_lt_zero 0 (side_cover_buffer_pos G h)).elim,
      fun h => (Nat.not_succ_le_zero _ h).elim⟩
  | succ w =>
    rw [cover_route_iff_pathwidth, ← pathwidth_le_iff, Nat.succ_le_succ_iff]

/-- The inherited complete-double optimum expressed for the same actual TAR relation. -/
theorem complete_double_exact_tar (b : ℕ) :
    open scoped Classical in
    TarReach (double (⊤ : SimpleGraph V)) (Fintype.card V - b)
      (side false) (side true) ↔ Fintype.card V ≤ b := by
  classical
  rw [side_tar_iff_cover, doubleCovers, complete_double_cover_route_iff]
  omega

end DoubleTreeMinors

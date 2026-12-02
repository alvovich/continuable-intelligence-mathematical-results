import TwoMoveBipartite.Model

namespace TwoMoveBipartite

variable {V : Type*}

/-- The vertices reached from an anchor within a given induced subgraph. -/
noncomputable def component (G : SimpleGraph V) (X : Finset V) (a : V) : Finset V := by
  classical
  exact X.filter (Within G X a)

theorem mem_component {G : SimpleGraph V} {X : Finset V} {a b : V} :
    b ∈ component G X a ↔ Within G X a b := by
  classical
  simp only [component, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨h.2.1, h⟩⟩

theorem component_subset (G : SimpleGraph V) (X : Finset V) (a : V) :
    component G X a ⊆ X := fun _ h => (mem_component.mp h).2.1

theorem component_mono (G : SimpleGraph V) {X Y : Finset V} (h : X ⊆ Y) (a : V) :
    component G X a ⊆ component G Y a :=
  fun _ hv => mem_component.mpr ((mem_component.mp hv).mono h)

section Iteration

variable {f : Finset V → Finset V}

theorem iterate_subset (h : ∀ S, f S ⊆ S) (X : Finset V) (k : ℕ) :
    f^[k] X ⊆ X := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (h _).trans ih

theorem fixed_subset_iterate (h : Monotone f) {Y X : Finset V} (hYX : Y ⊆ X)
    (hY : f Y = Y) (k : ℕ) : Y ⊆ f^[k] X := by
  induction k with
  | zero => exact hYX
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← hY]
    exact h ih

/-- A strict round deletes a vertex, so the cardinality bounds stabilization. -/
theorem iterate_fixed (h : ∀ S, f S ⊆ S) (X : Finset V) (k : ℕ)
    (hk : X.card ≤ k) : f (f^[k] X) = f^[k] X := by
  induction k generalizing X with
  | zero =>
    have hX : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    rw [Function.iterate_zero_apply, hX]
    exact Finset.subset_empty.mp (h ∅)
  | succ k ih =>
    by_cases hf : f X = X
    · rw [Function.iterate_succ_apply, hf]
      rw [Function.iterate_fixed hf k, hf]
    · rw [Function.iterate_succ_apply]
      apply ih
      exact Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨h X, hf⟩)) hk)

end Iteration

section CommonUpper

variable [DecidableEq V]

variable (G : SimpleGraph V) (R H A B : Finset V) (a b : V)

/-- A simultaneous round retains both anchor components and all required successors. -/
noncomputable def prune (X : Finset V) : Finset V := by
  classical
  exact X.filter fun v =>
    v ∈ component G (A ∪ X) a ∧ v ∈ component G (B ∪ X) b ∧
      ∀ w, UpEdge G R v w → w ∈ H ∪ X

theorem mem_prune {X : Finset V} {v : V} :
    v ∈ prune G R H A B a b X ↔
      v ∈ X ∧ Within G (A ∪ X) a v ∧ Within G (B ∪ X) b v ∧
        ∀ w, UpEdge G R v w → w ∈ H ∪ X := by
  classical
  simp [prune, mem_component]

theorem prune_subset (X : Finset V) : prune G R H A B a b X ⊆ X :=
  fun _ hv => (mem_prune G R H A B a b).mp hv |>.1

theorem prune_monotone : Monotone (prune G R H A B a b) := by
  intro X Y h v hv
  have hXY : X ⊆ Y := h
  obtain ⟨hvX, ha, hb, hup⟩ := (mem_prune G R H A B a b).mp hv
  exact (mem_prune G R H A B a b).mpr
    ⟨hXY hvX, ha.mono (Finset.union_subset_union Finset.Subset.rfl hXY),
      hb.mono (Finset.union_subset_union Finset.Subset.rfl hXY),
      fun w he => Finset.union_subset_union Finset.Subset.rfl hXY (hup w he)⟩

/-- Feasible additions above both endpoints with prescribed nonempty supports. -/
def Feasible (X : Finset V) : Prop :=
  Upper G R (H ∪ X) ∧ a ∈ A ∪ X ∧ b ∈ B ∪ X ∧
    Connected G (A ∪ X) ∧ Connected G (B ∪ X)

theorem feasible_fixed {X : Finset V} (h : Feasible G R H A B a b X) :
    prune G R H A B a b X = X := by
  apply Finset.Subset.antisymm (prune_subset G R H A B a b X)
  intro v hv
  exact (mem_prune G R H A B a b).mpr
    ⟨hv, h.2.2.2.1.from h.2.1 (Finset.mem_union_right _ hv),
      h.2.2.2.2.from h.2.2.1 (Finset.mem_union_right _ hv),
      fun _ he => h.1 he (Finset.mem_union_right _ hv)⟩

theorem fixed_feasible {X : Finset V} (hH : Upper G R H)
    (hf : prune G R H A B a b X = X)
    (ha : a ∈ A ∪ X) (hb : b ∈ B ∪ X)
    (hA : ∀ v ∈ A, Within G (A ∪ X) a v)
    (hB : ∀ v ∈ B, Within G (B ∪ X) b v) : Feasible G R H A B a b X := by
  have hX : ∀ v ∈ X, Within G (A ∪ X) a v ∧ Within G (B ∪ X) b v ∧
      ∀ w, UpEdge G R v w → w ∈ H ∪ X := by
    intro v hv
    rw [← hf] at hv
    exact ((mem_prune G R H A B a b).mp hv).2
  refine ⟨?_, ha, hb, ⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
  · intro u v he hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact Finset.mem_union_left _ (hH he hu)
    · exact (hX u hu).2.2 v he
  · intro v hv
    exact (Finset.mem_union.mp hv).elim (hA v) (fun h => (hX v h).1)
  · intro v hv
    exact (Finset.mem_union.mp hv).elim (hB v) (fun h => (hX v h).2.1)

noncomputable def surviving (O : Finset V) : Finset V :=
  (prune G R H A B a b)^[O.card] O

/-- The final test succeeds precisely when an anchored middle state exists.
Every feasible addition survives and the successful output is the greatest one. -/
theorem surviving_exact (O : Finset V) (hH : Upper G R H) :
    (∃ X ⊆ O, Feasible G R H A B a b X) ↔
      let X := surviving G R H A B a b O
      a ∈ A ∪ X ∧ b ∈ B ∪ X ∧
        (∀ v ∈ A, Within G (A ∪ X) a v) ∧ (∀ v ∈ B, Within G (B ∪ X) b v) := by
  dsimp only
  constructor
  · rintro ⟨X, hXO, hX⟩
    have hs := fixed_subset_iterate (prune_monotone G R H A B a b) hXO
      (feasible_fixed G R H A B a b hX) O.card
    have ha := Finset.union_subset_union Finset.Subset.rfl hs (s := A)
    have hb := Finset.union_subset_union Finset.Subset.rfl hs (s := B)
    exact ⟨ha hX.2.1, hb hX.2.2.1,
      fun v hv => (hX.2.2.2.1.from hX.2.1 (Finset.mem_union_left _ hv)).mono ha,
      fun v hv => (hX.2.2.2.2.from hX.2.2.1 (Finset.mem_union_left _ hv)).mono hb⟩
  · rintro ⟨ha, hb, hA, hB⟩
    exact ⟨surviving G R H A B a b O,
      iterate_subset (prune_subset G R H A B a b) O O.card,
      fixed_feasible G R H A B a b hH
        (iterate_fixed (prune_subset G R H A B a b) O O.card le_rfl) ha hb hA hB⟩

theorem feasible_subset_surviving {X O : Finset V} (hXO : X ⊆ O)
    (hX : Feasible G R H A B a b X) : X ⊆ surviving G R H A B a b O :=
  fixed_subset_iterate (prune_monotone G R H A B a b) hXO
    (feasible_fixed G R H A B a b hX) O.card

end CommonUpper

end TwoMoveBipartite

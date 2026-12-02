import DoubleTreeMinors.ForestBound

/-! # Exact excluded-tree buffer and its attained universal bound -/

open Finset SimpleGraph

namespace DoubleTreeMinors

variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E] [DecidableEq W]
variable {G : SimpleGraph V} {T : SimpleGraph W} {source target : E → W}

omit [Fintype V] in
/-- Excluding the required binary-tree BTD model forces the stated base pathwidth. -/
theorem excluded_tree_width [Finite V] (tree : T.IsTree) (edge : ∀ e, T.Adj (source e) (target e))
    (children : ∀ x, (univ.filter fun e => source e = x).card ≤ 2)
    (parents : ∀ x, (univ.filter fun e => target e = x).card ≤ 1)
    (size : 2 ≤ Fintype.card W)
    (free : ¬ Nonempty (DoubleModel G source target (fun l => l = 4 ∨ l = 6))) :
    HasPathwidthAtMost G (Fintype.card W - 2) := by
  classical
  by_contra h
  obtain ⟨_, ⟨M⟩⟩ := Separation.tree_model_of_large_width T tree (by omega) h
  exact free ((M.ordinary edge).exists_double children parents)

/-- The actual side-to-side TAR route meets the sharp excluded-tree budget. -/
theorem excluded_tree_buffer [Nonempty V] (tree : T.IsTree)
    (edge : ∀ e, T.Adj (source e) (target e))
    (children : ∀ x, (univ.filter fun e => source e = x).card ≤ 2)
    (parents : ∀ x, (univ.filter fun e => target e = x).card ≤ 1)
    (size : 2 ≤ Fintype.card W)
    (free : ¬ Nonempty (DoubleModel G source target (fun l => l = 4 ∨ l = 6))) :
    open scoped Classical in
    TarReach (double G) (Fintype.card V - (Fintype.card W - 1)) (side false) (side true) := by
  classical
  apply (side_tar_iff_pathwidth G _).mpr
  have bound := (pathwidth_le_iff G _).mpr
    (excluded_tree_width tree edge children parents size free)
  omega

omit [Fintype E] [DecidableEq W] in
/-- Every such excluded tree has a complete-double example attaining exactly the bound. -/
theorem complete_sharp_excluded (size : 2 ≤ Fintype.card W) :
    let G : SimpleGraph (Fin (Fintype.card W - 1)) := ⊤
    (¬ Nonempty (DoubleModel G source target (fun l => l = 4 ∨ l = 6))) ∧
    (∀ b : ℕ, TarReach (double G) (Fintype.card W - 1 - b) (side false) (side true) ↔
      Fintype.card W - 1 ≤ b) := by
  classical
  constructor
  · rintro ⟨M⟩
    have h := M.card_le
    rw [Fintype.card_fin] at h
    omega
  · intro b
    simpa only [Fintype.card_fin] using
      (complete_double_exact_tar (V := Fin (Fintype.card W - 1)) b)

omit [Fintype V] in
/-- Doubling and then taking an induced graph preserves the exact resulting width bound. -/
theorem induced_double_width_bound {w : ℕ} (h : HasPathwidthAtMost G w) (S : Set (Copy V)) :
    HasPathwidthAtMost ((double G).induce S) (2 * w + 1) := by
  obtain ⟨l, D, hD⟩ := h
  refine ⟨l, D.double.induce S, fun i => ?_⟩
  have h := D.card_induced_double S i
  have hi := hD i
  omega

omit [Fintype V] in
/-- The induced-subgraph width bound at the published excluded-tree constants. -/
theorem excluded_tree_induced_width [Finite V] (tree : T.IsTree)
    (edge : ∀ e, T.Adj (source e) (target e))
    (children : ∀ x, (univ.filter fun e => source e = x).card ≤ 2)
    (parents : ∀ x, (univ.filter fun e => target e = x).card ≤ 1)
    (size : 2 ≤ Fintype.card W)
    (free : ¬ Nonempty (DoubleModel G source target (fun l => l = 4 ∨ l = 6)))
    (S : Set (Copy V)) :
    HasPathwidthAtMost ((double G).induce S) (2 * Fintype.card W - 3) := by
  convert induced_double_width_bound (excluded_tree_width tree edge children parents size free) S
    using 1
  omega

end DoubleTreeMinors

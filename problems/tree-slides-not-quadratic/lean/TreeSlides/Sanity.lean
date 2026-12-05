import TreeSlides.Main

/-!
# Instances of the definitions

The definitions agree with those of the source. The order of the quantifiers in the question
matters: for one graph some constant exists trivially. Every polynomial bound for a fixed `k ≥ 3`
has degree at least three.
-/

set_option autoImplicit false

namespace TreeSlides.Sanity

open TreeSlides Finset SimpleGraph

/-! ### Agreement with the source -/

/-- A path on `k` vertices: a list of `k` distinct vertices, consecutive ones adjacent. -/
def ListPath {V : Type} (G : SimpleGraph V) (k : ℕ) (l : List V) : Prop :=
  l.length = k ∧ l.Nodup ∧ l.IsChain G.Adj

theorem pvc_iff_list {V : Type} (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) (S : Finset V) :
    IsPVC G k S ↔ ∀ l, ListPath G k l → ∃ x ∈ l, x ∈ S := by
  constructor
  · intro h l ⟨hl, hn, hc⟩
    have hne : l ≠ [] := by
      rintro rfl
      simp at hl
      omega
    let p := Walk.ofSupport l hne hc
    have hs : p.support = l := Walk.support_ofSupport hne hc
    have hp : p.IsPath := by rw [Walk.isPath_def, hs]; exact hn
    have hlen : p.length + 1 = k := by rw [← Walk.length_support, hs, hl]
    simpa [hs] using h _ _ p hp hlen
  · intro h u v p hp hlen
    exact h p.support
      ⟨by rw [Walk.length_support, hlen], hp.support_nodup, p.isChain_adj_support⟩

/-- A route of `m` slides is a sequence of `m + 1` `k`-PVCs, consecutive ones joined by a slide. -/
theorem route_iff_seq {V : Type} [DecidableEq V] {G : SimpleGraph V} {k m : ℕ} {S T : Finset V} :
    Route G k m S T ↔ ∃ f : ℕ → Finset V, f 0 = S ∧ f m = T ∧ (∀ i, i ≤ m → IsPVC G k (f i)) ∧
      ∀ i, i < m → ∃ u v, G.Adj u v ∧ u ∈ f i ∧ v ∉ f i ∧ f (i + 1) = insert v (f i \ {u}) := by
  constructor
  · intro h
    induction h with
    | @nil S h => exact ⟨fun _ => S, rfl, rfl, fun _ _ => h, fun _ h => by omega⟩
    | @cons m S T U hs _ ih =>
      obtain ⟨f, h0, hm, hp, hstep⟩ := ih
      refine ⟨fun i => if i = 0 then S else f (i - 1), by simp, by simpa using hm, ?_, ?_⟩
      · intro i hi
        rcases i with _ | i
        · simpa using hs.1
        · simpa using hp i (by omega)
      · intro i hi
        rcases i with _ | i
        · obtain ⟨-, -, u, v, a, b, c, d⟩ := hs
          exact ⟨u, v, a, by simpa using b, by simpa using c, by simp [h0, d, Finset.erase_eq]⟩
        · simpa using hstep i (by omega)
  · rintro ⟨f, rfl, rfl, hp, hstep⟩
    induction m generalizing f with
    | zero => exact Route.nil (hp 0 le_rfl)
    | succ m ih =>
      refine Route.cons (T := f 1) ⟨hp 0 (by omega), hp 1 (by omega), ?_⟩ ?_
      · obtain ⟨u, v, a, b, c, d⟩ := hstep 0 (by omega)
        exact ⟨u, v, a, b, c, by simpa [Finset.erase_eq] using d⟩
      · exact ih (fun i => f (i + 1)) (fun i hi => hp _ (by omega)) (fun i hi => hstep _ (by omega))

theorem route_ends {V : Type} [DecidableEq V] {G : SimpleGraph V} {k m : ℕ} {S T : Finset V}
    (h : Route G k m S T) : IsPVC G k S ∧ IsPVC G k T := by
  induction h with
  | nil h => exact ⟨h, h⟩
  | cons hs _ ih => exact ⟨hs.1, ih.2⟩

/-- The order of the quantifiers matters: for one graph some constant exists trivially. -/
theorem weak_trivial (k : ℕ) (V : Type) [Finite V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ C : ℕ, ∀ X Y : Finset V, Reachable G k X Y → ∃ m, m ≤ C ∧ Route G k m X Y := by
  classical
  have := Fintype.ofFinite V
  refine ⟨∑ p : Finset V × Finset V, if h : Reachable G k p.1 p.2 then h.choose else 0, ?_⟩
  intro X Y h
  refine ⟨h.choose, ?_, h.choose_spec⟩
  have := Finset.single_le_sum (f := fun p : Finset V × Finset V =>
    if h : Reachable G k p.1 p.2 then h.choose else 0) (fun _ _ => Nat.zero_le _)
    (mem_univ (X, Y))
  simpa [h] using this

/-! ### Degenerate cases -/

/-- If `k` exceeds the order, every set is a `k`-PVC. -/
theorem pvc_of_card_lt {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < k) (S : Finset V) : IsPVC G k S := by
  intro u v p hp hlen
  have := hp.length_lt
  omega

/-- The whole vertex set is a `k`-PVC. -/
theorem pvc_univ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : IsPVC G k univ :=
  fun u _ p _ _ => ⟨u, p.start_mem_support, mem_univ u⟩

/-- The sentence of the source, taken literally, is false. -/
theorem question_no : ¬ ∀ k : ℕ, 3 ≤ k → QuadraticSuffices k :=
  fun h => main 3 le_rfl (h 3 le_rfl)

/-- Every polynomial bound for a fixed `k ≥ 3` on all trees has exponent at least three. -/
theorem three_le_exponent {k C d : ℕ} (hk : 3 ≤ k) (h : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V), G.IsTree → ∀ X Y : Finset V, Reachable G k X Y →
      ∃ m, m ≤ C * Fintype.card V ^ d ∧ Route G k m X Y) : 3 ≤ d := by
  by_contra hd
  refine main k hk ⟨C, fun V _ _ G hG X Y hXY => ?_⟩
  obtain ⟨m, hm, hr⟩ := h V G hG X Y hXY
  have hne : Nonempty V := hG.connected.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  exact ⟨m, hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by omega))), hr⟩

/-- A satisfiable instance of the cubic bound: `p = 1`. -/
theorem cubic_instance (k : ℕ) (hk : 3 ≤ k) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (X Y : Finset V), G.IsTree ∧ Fintype.card V ≤ 34 * k ∧ Reachable G k X Y ∧
      X ≠ Y := by
  obtain ⟨V, i1, i2, G, X, Y, h1, h2, h3, h4⟩ := mainCubic k hk 1 le_rfl
  refine ⟨V, i1, i2, G, X, Y, h1, by omega, h3, ?_⟩
  rintro rfl
  obtain ⟨m, hm⟩ := h3
  have := h4 0 (Route.nil (route_ends hm).1)
  omega

theorem main_witness : ∃ k : ℕ, ∃ _ : 3 ≤ k, True := ⟨3, le_rfl, trivial⟩

theorem mainCubic_witness : ∃ k : ℕ, ∃ _ : 3 ≤ k, ∃ p : ℕ, ∃ _ : 1 ≤ p, True :=
  ⟨3, le_rfl, 1, le_rfl, trivial⟩

/-- A satisfiable instance of the hypotheses of the upper bound: one vertex. -/
theorem mainUpper_witness : ∃ k : ℕ, ∃ _ : 2 ≤ k, ∃ V : Type, ∃ _ : Fintype V,
    ∃ _ : DecidableEq V, ∃ G : SimpleGraph V, ∃ _ : G.IsTree, ∃ X Y : Finset V,
      ∃ _ : Reachable G k X Y, True :=
  ⟨2, le_rfl, Fin 1, inferInstance, inferInstance, ⊥, IsTree.of_subsingleton, univ, univ,
    ⟨0, Route.nil (pvc_univ _ _)⟩, trivial⟩

/-- Bounds with one constant for all `k ≥ 2`: the exponent three is possible, the exponent two is
not. For a fixed `k ≥ 3` see `least_exponent`. -/
theorem exponent_uniform : (∃ C, TreeBound C 3) ∧ ¬ ∃ C, TreeBound C 2 := by
  refine ⟨⟨18, mainUpper⟩, ?_⟩
  rintro ⟨C, h⟩
  exact main 3 le_rfl ⟨C, fun V _ _ G hG X Y hXY => h 3 (by omega) V G hG X Y hXY⟩

end TreeSlides.Sanity

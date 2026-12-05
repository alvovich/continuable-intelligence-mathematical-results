import TreeSlides.Exponent

/-!
# The trees for `k = 3` are caterpillars

A caterpillar is a tree with a path such that every vertex is on the path or next to it.
-/

set_option autoImplicit false

namespace TreeSlides

/-- A tree with a path such that every vertex is on the path or adjacent to a vertex of it. -/
def IsCaterpillar {V : Type} (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
    ∀ x, x ∈ p.support ∨ ∃ y ∈ p.support, G.Adj x y

namespace Valve3

variable {K : ℕ}

/-- the first `j` cells of the spine of one side -/
def arm (s : Bool) : ℕ → List (VV K)
  | 0 => []
  | j + 1 => arm s j ++
      (if h : j < K then [n s ⟨j, h⟩ 0, n s ⟨j, h⟩ 3, n s ⟨j, h⟩ 5, n s ⟨j, h⟩ 6] else [])

theorem mem_arm {s : Bool} {x : VV K} : ∀ {j : ℕ}, x ∈ arm s j →
    ∃ a l, x = n s a l ∧ a.1 < j
  | 0, h => by simp [arm] at h
  | j + 1, h => by
    rw [arm, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨a, l, e, h1⟩ := mem_arm h
      exact ⟨a, l, e, by omega⟩
    · split_ifs at h with hj
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with e | e | e | e <;> exact ⟨⟨j, hj⟩, _, e, by simp⟩
      · simp at h

theorem spine_mem_arm {s : Bool} {a : Fin K} {l : Fin 7} (hl : l = 0 ∨ l = 3 ∨ l = 5 ∨ l = 6) :
    ∀ {j : ℕ}, a.1 < j → n s a l ∈ arm (K := K) s j
  | 0, h => absurd h (by omega)
  | j + 1, h => by
    rw [arm, List.mem_append]
    by_cases ha : a.1 < j
    · exact Or.inl (spine_mem_arm hl ha)
    · right
      have e : a.1 = j := by omega
      have hj : j < K := by have := a.2; omega
      rw [dif_pos hj]
      obtain rfl : a = ⟨j, hj⟩ := Fin.ext e
      rcases hl with rfl | rfl | rfl | rfl <;> simp

theorem arm_chain (s : Bool) : ∀ j, j ≤ K → (cend s :: arm (K := K) s j).IsChain (G K).Adj ∧
    ∀ x ∈ (cend s :: arm (K := K) s j).getLast?, ∀ h : j < K, x = pred s ⟨j, h⟩
  | 0, _ => by
    refine ⟨by simp [arm], fun x hx h => ?_⟩
    simp only [arm, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    rw [← hx]
    simp [pred]
  | j + 1, hj => by
    obtain ⟨h1, h2⟩ := arm_chain s j (by omega)
    have hj' : j < K := by omega
    rw [arm, dif_pos hj', ← List.cons_append]
    refine ⟨List.isChain_append.2 ⟨h1, ?_, ?_⟩, ?_⟩
    · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
      exact ⟨Or.inr (E.x s _), Or.inr (E.y s _), Or.inr (E.w s _)⟩
    · intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [h2 x hx hj', ← hy]
      exact Or.inr (E.z s _)
    · intro x hx h
      simp only [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.mem_def, Option.some_or, Option.some.injEq] at hx
      rw [← hx]
      simp [pred]

theorem arm_pairwise (s : Bool) : ∀ j, j ≤ K →
    (cend s :: arm (K := K) s j).Pairwise fun u v => rk u < rk v
  | 0, _ => by simp [arm]
  | j + 1, hj => by
    have hj' : j < K := by omega
    rw [arm, dif_pos hj', ← List.cons_append, List.pairwise_append]
    refine ⟨arm_pairwise s j (by omega), ?_, ?_⟩
    · simp [rk]
    · intro x hx y hy
      have hy' : 2 + 7 * j ≤ rk y := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> simp [rk]
      have hx' : rk x < 2 + 7 * j := by
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · rcases cend_cases (K := K) s with h | h <;> rw [h] <;> simp [rk] <;> omega
        · obtain ⟨a, l, rfl, ha⟩ := mem_arm hx
          simp only [rk]
          split_ifs <;> omega
      omega

theorem nodup_of_rk {l : List (VV K)} (h : l.Pairwise fun u v => rk u < rk v) : l.Nodup :=
  h.imp fun {a b} hab e => by subst e; omega

/-- The spine. -/
def spine (K : ℕ) : List (VV K) :=
  (cend false :: arm false K).reverse ++ c 1 :: (cend true :: arm true K)

theorem spine_chain : (spine K).IsChain (G K).Adj := by
  have h0 := (arm_chain (K := K) false K le_rfl).1
  have h1 := (arm_chain (K := K) true K le_rfl).1
  rw [spine, List.isChain_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.isChain_reverse]
    exact h0.imp fun a b h => h.symm
  · rw [List.isChain_cons_cons]
    exact ⟨Or.inr (by simpa [cend] using (E.c2 (K := K))), h1⟩
  · intro x hx y hy
    simp only [List.reverse_cons, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]
    exact Or.inl (by simpa [cend] using (E.c0 (K := K)))

theorem spine_nodup : (spine K).Nodup := by
  have h0 := nodup_of_rk (arm_pairwise (K := K) false K le_rfl)
  have h1 := nodup_of_rk (arm_pairwise (K := K) true K le_rfl)
  rw [spine, List.nodup_append]
  refine ⟨List.nodup_reverse.2 h0, List.nodup_cons.2 ⟨?_, h1⟩, ?_⟩
  · rw [List.mem_cons]
    rintro (h | h)
    · simp [cend] at h
    · obtain ⟨a, l, e, -⟩ := mem_arm h
      simp at e
  · intro x hx y hy e
    subst e
    rw [List.mem_reverse, List.mem_cons] at hx
    rw [List.mem_cons, List.mem_cons] at hy
    rcases hx with rfl | hx
    · rcases hy with h | h | h
      · simp [cend] at h
      · simp [cend] at h
      · obtain ⟨a, l, e, -⟩ := mem_arm h
        simp [cend] at e
    · obtain ⟨a, l, rfl, -⟩ := mem_arm hx
      rcases hy with h | h | h
      · simp at h
      · simp [cend] at h
      · obtain ⟨a', l', e, -⟩ := mem_arm h
        simp at e

theorem mem_spine {s : Bool} {a : Fin K} {l : Fin 7} (hl : l = 0 ∨ l = 3 ∨ l = 5 ∨ l = 6) :
    n s a l ∈ spine K := by
  have h := spine_mem_arm (s := s) hl a.2
  cases s <;> simp [spine, h]

/-- The trees of the cubic lower bound for `k = 3` are caterpillars. -/
theorem caterpillar : IsCaterpillar (G K) := by
  have hne : spine K ≠ [] := by simp [spine]
  refine ⟨isTree, _, _, SimpleGraph.Walk.ofSupport (spine K) hne spine_chain, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport hne spine_chain]
    exact spine_nodup
  · rw [SimpleGraph.Walk.support_ofSupport hne spine_chain]
    have hc1 : c 1 ∈ spine K := by simp [spine]
    rintro (i | ⟨s, a, l⟩)
    · fin_cases i
      · left; simp [spine, cend]
      · exact Or.inl hc1
      · left; simp [spine, cend]
      · exact Or.inr ⟨c 1, hc1, Or.inl E.c3⟩
    · fin_cases l
      · exact Or.inl (mem_spine (by simp))
      · exact Or.inr ⟨n s a 0, mem_spine (by simp), Or.inl (E.q1 s a)⟩
      · exact Or.inr ⟨n s a 0, mem_spine (by simp), Or.inl (E.q2 s a)⟩
      · exact Or.inl (mem_spine (by simp))
      · exact Or.inr ⟨n s a 3, mem_spine (by simp), Or.inl (E.h s a)⟩
      · exact Or.inl (mem_spine (by simp))
      · exact Or.inl (mem_spine (by simp))

end Valve3

/-- For `k = 3` the cubic lower bound holds already on caterpillars of maximum degree four. -/
theorem cubic_caterpillar (p : ℕ) (hp : 1 ≤ p) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (H : SimpleGraph V) (S T : Finset V), IsCaterpillar H ∧ (∀ v, (H.neighborSet v).ncard ≤ 4) ∧
      Fintype.card V = 56 * p + 46 ∧ Reachable H 3 S T ∧ ∀ M, Route H 3 M S T → p ^ 3 ≤ M := by
  obtain ⟨Y, hR, hY⟩ := Valve3.exists_open (K := 4 * p + 3) (m := 3 * p) (by omega) (p + 1)
    (by omega) (by omega) ⟨4 * p, by omega⟩ (by simp only; omega)
  refine ⟨Valve3.VV (4 * p + 3), inferInstance, inferInstance, Valve3.G _, Valve3.X _ (3 * p), Y,
    Valve3.caterpillar, Valve3.degree_le, ?_, hR, ?_⟩
  · rw [Valve3.card_VV]; ring
  intro M hM
  obtain ⟨f, hf, f0, fM⟩ := Valve3.exists_Tr hM
  obtain ⟨u, hu, _, hlen⟩ := Valve3.lower hf f0 (p := p) hp (by omega) (p + 1) (by omega)
    (by omega) M le_rfl (by
      rw [fM]
      intro h
      exact hY (h _ (by simp only; omega)))
  have h1 : (p + 1 - 1) * (p * (3 * p - 2 * p)) = p ^ 3 := by
    rw [show 3 * p - 2 * p = p by omega, Nat.add_sub_cancel]; ring
  omega

/-- For `k = 3` a quadratic number of slides does not suffice on caterpillars. -/
theorem not_quadratic_caterpillar : ¬ ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (H : SimpleGraph V), IsCaterpillar H → ∀ S T : Finset V, Reachable H 3 S T →
      ∃ M, M ≤ C * Fintype.card V ^ 2 ∧ Route H 3 M S T := by
  rintro ⟨C, hC⟩
  set D := 102 ^ 2 * C with hD
  set p := D + 1 with hpdef
  obtain ⟨V, i1, i2, H, S, T, hT, -, hcard, hR, hlow⟩ := cubic_caterpillar p (by omega)
  obtain ⟨M, hM, hroute⟩ := hC V H hT S T hR
  have h1 := hlow M hroute
  have h3 : Fintype.card V ^ 2 ≤ (102 * p) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 : p ^ 3 ≤ C * (102 * p) ^ 2 := h1.trans (hM.trans (Nat.mul_le_mul_left _ h3))
  have h5 : C * (102 * p) ^ 2 = D * p ^ 2 := by rw [hD]; ring
  have h6 : p ^ 3 = D * p ^ 2 + p ^ 2 := by
    rw [hpdef]; ring
  have h7 : 0 < p ^ 2 := Nat.pow_pos (by omega)
  omega

end TreeSlides

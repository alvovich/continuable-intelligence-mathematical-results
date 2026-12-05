import TreeSlides.Rooted
import TreeSlides.Statement

/-!
# From trees as graphs to rooted trees
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace TreeSlides

open Classical

namespace RT

variable {V : Type} {B : ℕ}

theorem bound_fin [Finite V] {t : RT V} (hg : Good t) {m : ℕ} {X Y : Finset V}
    (h : W B t m X Y) : W B t (18 * size t ^ 3) X Y :=
  bound (size t) t le_rfl hg m X Y h

theorem reach {t : RT V} (H : SimpleGraph V) : (∀ a b, Adj t a b → H.Adj a b) →
    ∀ x ∈ t.verts, H.Reachable t.root x := by
  induction t using ind with
  | h v L ih =>
    intro hH x hx
    rcases mem_verts_node.1 hx with rfl | ⟨c, hc, hxc⟩
    · exact SimpleGraph.Reachable.refl _
    · exact ((hH _ _ (Adj.down hc)).reachable).trans
        (ih c hc (fun a b h => hH a b (Adj.sub hc h)) x hxc)

theorem grow [Fintype V] {G : SimpleGraph V} (hG : G.Connected) : ∀ n, 1 ≤ n → n ≤ Fintype.card V →
    ∃ t : RT V, Good t ∧ size t = n ∧ ∀ a b, Adj t a b → G.Adj a b := by
  intro n h1
  induction n, h1 using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨v⟩ := hG.nonempty
    refine ⟨node v [], ?_, ?_, ?_⟩
    · simp [Good, verts_node]
    · simp [size_node]
    · intro a b h
      rw [adj_node] at h
      simp at h
  | succ n _ ih =>
    intro hn
    obtain ⟨t, hg, hs, hA⟩ := ih (by omega)
    have hex : ∃ y, y ∉ t.verts := by
      by_contra hno
      push Not at hno
      have h2 : Fintype.card V ≤ t.verts.toFinset.card := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card fun x _ => List.mem_toFinset.2 (hno x)
      rw [List.toFinset_card_of_nodup hg] at h2
      unfold size at hs
      omega
    obtain ⟨y, hy⟩ := hex
    obtain ⟨p⟩ := hG.preconnected t.root y
    obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart {x | x ∈ t.verts} (root_mem t) hy
    obtain ⟨t', hr, hsame⟩ := exists_root 0 hg hd1
    have hg' := hsame.good hg
    have hd2' : d.snd ∉ t'.verts := fun h => hd2 (hsame.perm.mem_iff.2 h)
    obtain ⟨v, L⟩ := t'
    rw [root_node] at hr
    refine ⟨node v (node d.snd [] :: L), ?_, ?_, ?_⟩
    · have hp : (node v (node d.snd [] :: L)).verts.Perm (d.snd :: (node v L).verts) := by
        rw [verts_node, verts_node, List.flatMap_cons, verts_node]
        simpa using List.Perm.swap _ _ _
      exact hp.nodup_iff.2 (List.nodup_cons.2 ⟨hd2', hg'⟩)
    · have h1 := hsame.size
      rw [size_node] at h1 ⊢
      rw [List.map_cons, List.sum_cons, size_node]
      simp only [List.map_nil, List.sum_nil]
      omega
    · intro a b h
      rcases adj_node.1 h with ⟨rfl, c, hc, rfl⟩ | ⟨rfl, c, hc, rfl⟩ | ⟨c, hc, h⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · rw [hr]; exact d.adj
        · exact hA _ _ ((hsame.adj _ _).2 (Adj.down hc))
      · rcases List.mem_cons.1 hc with rfl | hc
        · rw [hr]; exact d.adj.symm
        · exact hA _ _ ((hsame.adj _ _).2 (Adj.up hc))
      · rcases List.mem_cons.1 hc with rfl | hc
        · rw [adj_node] at h; simp at h
        · exact hA _ _ ((hsame.adj _ _).2 (Adj.sub hc h))

/-- A tree is a rooted tree. -/
theorem exists_rt [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) :
    ∃ t : RT V, Good t ∧ size t = Fintype.card V ∧ (∀ x, x ∈ t.verts) ∧
      ∀ a b, Adj t a b ↔ G.Adj a b := by
  have := hG.connected.nonempty
  obtain ⟨t, hg, hs, hA⟩ := grow hG.connected (Fintype.card V) Fintype.card_pos le_rfl
  have hall : ∀ x, x ∈ t.verts := by
    intro x
    have h1 : t.verts.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hg]
      exact hs
    exact List.mem_toFinset.1 (by rw [h1]; exact Finset.mem_univ x)
  refine ⟨t, hg, hs, hall, fun a b => ⟨hA a b, fun hab => ?_⟩⟩
  by_contra hn
  have hb := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hG.isAcyclic) hab
  rw [SimpleGraph.isBridge_iff] at hb
  apply hb
  have hr := reach (t := t) (G \ SimpleGraph.fromEdgeSet {s(a, b)}) (by
    intro x y hxy
    rw [SimpleGraph.sdiff_adj]
    refine ⟨hA x y hxy, ?_⟩
    rw [SimpleGraph.fromEdgeSet_adj]
    rintro ⟨h, _⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn hxy
    · exact hn hxy.symm)
  exact (hr a (hall a)).symm.trans (hr b (hall b))

theorem exists_of_le_lmax {L : List (RT V)} {f : RT V → ℕ} {n : ℕ} (h0 : 1 ≤ n)
    (h : n ≤ lmax (L.map f)) : ∃ c ∈ L, n ≤ f c := by
  by_contra hno
  push Not at hno
  have : lmax (L.map f) ≤ n - 1 := lmax_le fun a ha => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    have := hno c hc
    omega
  omega

/-- free paths going down -/
theorem down {G : SimpleGraph V} {S : Finset V} {t : RT V} : Good t →
    (∀ a b, Adj t a b → G.Adj a b) → ∀ n, 1 ≤ n → n ≤ val S t → ∃ x, ∃ p : G.Walk t.root x,
      p.IsPath ∧ p.length + 1 = n ∧ ∀ y ∈ p.support, y ∈ t.verts ∧ y ∉ S := by
  induction t using ind with
  | h v L ih =>
    intro hg hA n h1 hn
    rw [val_node] at hn
    have hv : v ∉ S := by
      intro hv; rw [if_pos hv] at hn; omega
    rw [if_neg hv] at hn
    have hvm : v ∈ (node v L).verts := mem_verts_node.2 (Or.inl rfl)
    by_cases h2 : n = 1
    · refine ⟨v, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp [h2], ?_⟩
      intro y hy
      have hy' : y ∈ [v] := hy
      rw [List.mem_singleton.1 hy']; exact ⟨hvm, hv⟩
    · obtain ⟨c, hc, hcn⟩ := exists_of_le_lmax (L := L) (f := val S) (n := n - 1) (by omega) (by omega)
      obtain ⟨x, p, hp, hl, hs⟩ := ih c hc (hg.kid hc) (fun a b h => hA a b (Adj.sub hc h)) (n - 1)
        (by omega) hcn
      refine ⟨x, SimpleGraph.Walk.cons (hA _ _ (Adj.down hc)) p, ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        exact ⟨hp, fun h => hg.notMem hc (hs _ h).1⟩
      · rw [SimpleGraph.Walk.length_cons]; omega
      · intro y hy
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨hvm, hv⟩
        · exact ⟨mem_verts_node.2 (Or.inr ⟨c, hc, (hs y hy).1⟩), (hs y hy).2⟩

theorem ok_of_pvc {G : SimpleGraph V} {S : Finset V} (hS : IsPVC G (B + 2) S) {t : RT V} : Good t →
    (∀ a b, Adj t a b → G.Adj a b) → ok B S t := by
  induction t using ind with
  | h v L ih =>
    intro hg hA
    rw [ok_node]
    have hAc : ∀ c ∈ L, ∀ a b, Adj c a b → G.Adj a b := fun c hc a b h => hA a b (Adj.sub hc h)
    refine ⟨fun c hc => ih c hc (hg.kid hc) (hAc c hc), ?_⟩
    by_cases hv : v ∈ S
    · exact Or.inl hv
    right
    have h1 : ∀ c ∈ L, val S c ≤ B := by
      intro c hc
      by_contra hlt
      obtain ⟨x, p, hp, hl, hs⟩ := down (hg.kid hc) (hAc c hc) (B + 1) (by omega)
        (show B + 1 ≤ val S c by omega)
      obtain ⟨y, hy, hyS⟩ := hS v x (SimpleGraph.Walk.cons (hA _ _ (Adj.down hc)) p)
        (by rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨hp, fun h => hg.notMem hc (hs _ h).1⟩)
        (by rw [SimpleGraph.Walk.length_cons]; omega)
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hv hyS
      · exact (hs y hy).2 hyS
    refine ⟨h1, fun c hc c' hc' hne => ?_⟩
    by_contra hlt
    have hB := h1 c hc
    have hB' := h1 c' hc'
    obtain ⟨x, p, hp, hl, hs⟩ := down (hg.kid hc) (hAc c hc) (val S c) (by omega) le_rfl
    obtain ⟨x', p', hp', hl', hs'⟩ := down (hg.kid hc') (hAc c' hc') (B + 1 - val S c) (by omega)
      (show B + 1 - val S c ≤ val S c' by omega)
    set q' : G.Walk v x' := SimpleGraph.Walk.cons (hA _ _ (Adj.down hc')) p' with hq'
    set q : G.Walk v x := SimpleGraph.Walk.cons (hA _ _ (Adj.down hc)) p with hq
    have hqp : q.IsPath := by
      rw [hq, SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨hp, fun h => hg.notMem hc (hs _ h).1⟩
    obtain ⟨y, hy, hyS⟩ := hS x x' (q.reverse.append q') (by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append']
      refine ⟨(SimpleGraph.Walk.isPath_def _).1 hqp.reverse, ?_, ?_⟩
      · rw [hq', SimpleGraph.Walk.support_cons, List.tail_cons]
        exact (SimpleGraph.Walk.isPath_def _).1 hp'
      · intro y h1 h2
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, hq, SimpleGraph.Walk.support_cons,
          List.mem_cons] at h1
        rw [hq', SimpleGraph.Walk.support_cons, List.tail_cons] at h2
        have h3 := (hs' y h2).1
        rcases h1 with rfl | h1
        · exact hg.notMem hc' h3
        · exact hne (by rw [hg.eq_of_mem hc hc' (hs y h1).1 h3]))
      (by
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hq, hq',
          SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
        omega)
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse, List.mem_reverse,
      hq, hq', SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.mem_cons,
      List.mem_cons] at hy
    rcases hy with (rfl | hy) | (rfl | hy)
    · exact hv hyS
    · exact (hs y hy).2 hyS
    · exact hv hyS
    · exact (hs' y hy).2 hyS

/-- a walk that avoids the root stays in one child -/
theorem stay {G : SimpleGraph V} {u : V} {L : List (RT V)} (hg : Good (node u L)) {c : RT V}
    (hc : c ∈ L) {a x : V} (p : G.Walk a x) : a ∈ c.verts → u ∉ p.support →
    (∀ d ∈ p.darts, Adj (node u L) d.fst d.snd) → ∀ d ∈ p.darts, Adj c d.fst d.snd := by
  induction p with
  | nil => intro _ _ _ d hd; simp at hd
  | @cons a b x h p ih =>
    intro ha hu hd
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hu
    have hbu : b ≠ u := fun e => hu.2 (e ▸ SimpleGraph.Walk.start_mem_support p)
    have h0 : Adj (node u L) a b := hd ⟨(a, b), h⟩ (by simp)
    have h1 : Adj c a b := by
      rcases adj_node.1 h0 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨c', hc', h'⟩
      · exact absurd e.symm hu.1
      · exact absurd e hbu
      · rw [hg.eq_of_mem hc hc' ha h'.mem.1]; exact h'
    intro d hd'
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd'
    rcases hd' with rfl | hd'
    · exact h1
    · exact ih h1.mem.2 hu.2 (fun d hd'' => hd d (by simp [hd''])) d hd'

theorem long {G : SimpleGraph V} {S : Finset V} {u x : V} (p : G.Walk u x) : p.IsPath →
    ∀ t : RT V, Good t → t.root = u → (∀ d ∈ p.darts, Adj t d.fst d.snd) →
      (∀ y ∈ p.support, y ∉ S) → p.length + 1 ≤ val S t := by
  induction p with
  | nil =>
    intro _ t _ hr _ hS
    obtain ⟨v, L⟩ := t
    rw [root_node] at hr
    rw [val_node, if_neg (by rw [hr]; exact hS _ (by simp))]
    simp
  | @cons u w x h p ih =>
    intro hp t hg hr hd hS
    obtain ⟨v, L⟩ := t
    rw [root_node] at hr
    subst hr
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have h0 : Adj (node v L) v w := hd ⟨(v, w), h⟩ (by simp)
    have hwv : w ≠ v := fun e => hp.2 (e ▸ SimpleGraph.Walk.start_mem_support p)
    obtain ⟨c, hc, hcw⟩ : ∃ c ∈ L, w = c.root := by
      rcases adj_node.1 h0 with ⟨_, h'⟩ | ⟨e, _⟩ | ⟨c', hc', h'⟩
      · exact h'
      · exact absurd e hwv
      · exact absurd h'.mem.1 (hg.notMem hc')
    have h1 := stay hg hc p (by rw [hcw]; exact root_mem c) hp.2
      (fun d hd' => hd d (by simp [hd']))
    have h2 := ih hp.1 c (hg.kid hc) hcw.symm h1 (fun y hy => hS y (by simp [hy]))
    rw [val_node, if_neg (hS v (by simp)), SimpleGraph.Walk.length_cons]
    have := le_lmax (List.mem_map_of_mem (f := val S) hc)
    omega

theorem pvc_of_ok [Finite V] {G : SimpleGraph V} {S : Finset V} {t : RT V} (hg : Good t)
    (hall : ∀ x, x ∈ t.verts) (hA : ∀ a b, G.Adj a b → Adj t a b) (hok : ok B S t) :
    IsPVC G (B + 2) S := by
  have := Fintype.ofFinite V
  intro u x p hp hl
  by_contra hno
  push Not at hno
  obtain ⟨t', hr, hsame⟩ := exists_root B hg (hall u)
  have h1 := long p hp t' (hsame.good hg) hr
    (fun d _ => (hsame.adj _ _).1 (hA _ _ d.adj)) hno
  have h2 := (hsame.ok S).1 hok
  obtain ⟨v, L⟩ := t'
  rw [root_node] at hr
  have hv : v ∉ S := by rw [hr]; exact hno u (SimpleGraph.Walk.start_mem_support p)
  have h3 := (ok_node.1 h2).2.resolve_left hv
  have h4 : lmax (L.map (val S)) ≤ B := lmax_le fun a ha => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    exact h3.1 c hc
  rw [val_node, if_neg hv] at h1
  omega

end RT

open RT

/-- At most `18 * n ^ 3` slides, for every `k ≥ 2` and every tree. -/
theorem cubicBound : TreeBound 18 3 := by
  intro k hk V _ _ G hG X Y hXY
  obtain ⟨B, rfl⟩ : ∃ B, k = B + 2 := ⟨k - 2, by omega⟩
  obtain ⟨t, hg, hs, hall, hA⟩ := exists_rt hG
  have hok : ∀ S, IsPVC G (B + 2) S ↔ ok B S t := fun S =>
    ⟨fun h => ok_of_pvc h hg fun a b h => (hA a b).1 h,
      fun h => pvc_of_ok hg hall (fun a b h => (hA a b).2 h) h⟩
  have h1 : ∀ m (S T : Finset V), Route G (B + 2) m S T → W B t m S T := by
    intro m S T h
    induction h with
    | nil h => exact W.nil ((hok _).1 h) (Eqv.refl _ _)
    | cons h _ ih =>
      refine W.step ?_ ih
      obtain ⟨a1, a2, u, v, huv, hu, hv, rfl⟩ := h
      refine ⟨(hok _).1 a1, (hok _).1 a2, u, v, (hA u v).2 huv, hu, hv, ?_, by simp, ?_⟩
      · simp [huv.ne]
      · intro x _ hxu hxv; simp [hxu, hxv]
  have h2 : ∀ m (S T : Finset V), W B t m S T → ∃ n, n ≤ m ∧ Route G (B + 2) n S T := by
    intro m S T h
    induction h with
    | @nil m S T a1 a2 =>
      have e : S = T := Finset.ext fun x => a2 x (hall x)
      subst e
      exact ⟨0, Nat.zero_le _, Route.nil ((hok _).2 a1)⟩
    | @step m S S₁ T a1 _ ih =>
      obtain ⟨n, hn, hR⟩ := ih
      refine ⟨n + 1, by omega, Route.cons ?_ hR⟩
      obtain ⟨b1, b2, u, v, huv, hu, hv, hu', hv', hx⟩ := a1
      refine ⟨(hok _).2 b1, (hok _).2 b2, u, v, (hA u v).1 huv, hu, hv, ?_⟩
      ext x
      rw [Finset.mem_insert, Finset.mem_erase]
      by_cases hxv : x = v
      · simp [hxv, hv']
      · by_cases hxu : x = u
        · simp [hxu, hu', ((hA u v).1 huv).ne]
        · simp [hxv, hxu, hx x (hall x) hxu hxv]
  obtain ⟨m, hm⟩ := hXY
  obtain ⟨n, hn, hR⟩ := h2 _ _ _ (bound_fin hg (h1 m X Y hm))
  rw [hs] at hn
  exact ⟨n, hn, hR⟩

end TreeSlides

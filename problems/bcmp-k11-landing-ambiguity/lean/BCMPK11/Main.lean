import BCMPK11.Landing
import BCMPK11.K8.Backward

/-!
# The main theorem

* `hset_nonempty`: for every transducer `T`, a history consistent with `σ_T` reaches a pair
  `(position, run)` that some σ-history reaches.
* `run_mem_landings`, `residualIndex_le`: for the landing transducer, the run after a history of
  `σ_T` ending at `u` is a landing of `σ` at `u`; hence the residual index of `σ_T` at `u` is at
  most the number of landings of `σ` at `u`.
* `landing_winning`: `σ_T` is winning for the landing transducer (`BCMPK3.lemmaY1` and
  `no_drift_landing`).
* `landingBound`: the first conjunct, by the backward direction of the residual-index theorem.
* `public_pair`, `landings_public`: in a 3-public game, two histories ending at the same position
  both land at the initial position or land at the same node; so there are at most `|Q|` landings.
* `publicBound`, `main`.
-/

set_option autoImplicit false

namespace BCMPK11

open BCMP

section Reach

variable {D Q : Type} [Finite D] [Finite Q] {A : Arena D Q (Fin 3)}

/-- For every transducer `T`, a history consistent with `σ_T` reaches, with its run, a pair that
some σ-history reaches. -/
theorem hset_nonempty (σ : Strategy A .eve) {M : Type} (T : BCMPK3.Transducer A M) (k : ℕ) :
    ∀ h : List A.Edge, BCMPK8.IsSigmaHistory A (BCMPK3.sigmaT σ T).toStrategy h →
      h.length = k → (BCMPK3.Hset A σ T (A.endPos h) (T.run h)).Nonempty := by
  induction k with
  | zero =>
    intro h _ hl
    rw [List.length_eq_zero_iff.mp hl]
    exact ⟨[], isSigmaHistory_nil σ, rfl, rfl⟩
  | succ k ih =>
    intro h' hs hl
    obtain ⟨h, e, rfl, hh0, hl0, he⟩ := BCMPK3.history_snoc A h' k hs.1 hl
    have e1 : (h ++ [e]).take h.length = h := by simp
    have hs0 : BCMPK8.IsSigmaHistory A (BCMPK3.sigmaT σ T).toStrategy h := by
      have := BCMPK3.isSigmaHistory_take (BCMPK3.sigmaT σ T).toStrategy
        (show BCMPK3.IsSigmaHistory A _ (h ++ [e]) from hs) h.length
      rw [e1] at this
      exact this
    have hg := BCMPK3.greatest_of_nonempty σ T _ _ (ih h hs0 hl0)
    have key := BCMPK3.snoc_mem σ T _ _ _ hg.1 e he (fun ho => by
      have ho' : A.owner (A.endPos ((h ++ [e]).take h.length)) = .eve := by rw [e1]; exact ho
      have hm := hs.2 h.length (by simp) ho'
      have hlast : (h ++ [e])[h.length]'(by simp) = e := by simp
      rw [hlast] at hm
      rw [hm, BCMPK3.move_congr _ _ h e1 ho' ho]
      change BCMPK3.sigmaTChoose σ T (T.run h) (A.endPos h) ho = _
      unfold BCMPK3.sigmaTChoose
      exact dif_pos hg)
    have h1 : A.endPos (h ++ [e]) = e.target := by simp [Arena.endPos]
    have h2 : T.run (h ++ [e]) = T.upd (T.run h) e := by
      simp [BCMPK3.Transducer.run, List.foldl_append]
    rw [h1, h2]
    exact ⟨_, key⟩

/-- For the landing transducer, the run after a history of `σ_T` is a landing of `σ` at its end
position. -/
theorem run_mem_landings (σ : Strategy A .eve) (h : List A.Edge)
    (hs : BCMPK8.IsSigmaHistory A (BCMPK3.sigmaT σ (landingT A)).toStrategy h) :
    (landingT A).run h ∈ landings σ (A.endPos h) := by
  obtain ⟨g, hg, hv, hm⟩ := hset_nonempty σ (landingT A) h.length h hs rfl
  exact ⟨g, hg, hv, by rw [← landingT_run, hm]⟩

/-- The residual index of `σ_T` for the landing transducer is at most the number of landings. -/
theorem residualIndex_le (σ : Strategy A .eve) (u : Pos D Q) :
    BCMPK8.residualIndex (BCMPK3.sigmaT σ (landingT A)).toStrategy u ≤
      (landings σ u).encard := by
  set S := BCMPK3.sigmaT σ (landingT A)
  calc BCMPK8.residualIndex S.toStrategy u
      ≤ (BCMPK8.memResidual S u '' landings σ u).encard := by
        apply Set.encard_le_encard
        rintro r ⟨h, hs, hv, rfl⟩
        refine ⟨S.memory h, ?_, ?_⟩
        · rw [← hv]
          exact run_mem_landings σ h hs
        · rw [BCMPK8.residual_toStrategy, hv]
    _ ≤ (landings σ u).encard := Set.encard_image_le _ _

end Reach

/-- `σ_T` for the landing transducer is winning whenever `σ` is. -/
theorem landing_winning {D Q : Type} [Finite D] [Finite Q]
    (G : PrioritizedGame D Q 3) (hW0 : G.W 0 = Set.univ) (hW1 : G.W 1 = ∅)
    (σ : Strategy G.toGame.arena .eve) (hσ : G.toGame.IsWinning σ) :
    G.toGame.IsWinning (BCMPK3.sigmaT σ (landingT G.toGame.arena)).toStrategy := by
  classical
  have := Fintype.ofFinite D
  have := Fintype.ofFinite Q
  exact fun π hπ hc => BCMPK3.lemmaY1 D Q G hW0 hW1 σ hσ _ (landingT _) π hπ hc
    (no_drift_landing σ π hπ hc)

/-- The first conjunct: memory bounded by the number of landings. -/
theorem landingBound : LandingBound := by
  intro D Q _ _ _ _ G hW0 hW1 σ hσ c hc
  exact BCMPK8.backward G.toGame .eve c _ (landing_winning G hW0 hW1 σ hσ)
    fun u => (residualIndex_le σ u).trans (hc u)

section Public

variable {D Q : Type} {A : Arena D Q (Fin 3)}

/-- Two histories of the same length with the same directions, on whose edges label `2` means a
target node in `P`, both land at the initial position or land at the same node. -/
theorem public_pair (P : Set (List D)) (k : ℕ) : ∀ h1 h2 : List A.Edge,
    A.IsHistory h1 → A.IsHistory h2 → h1.length = k → h2.length = k →
    h1.map Arena.Edge.dir = h2.map Arena.Edge.dir →
    (∀ e ∈ h1, (e.label = 2 ↔ e.target.1 ∈ P)) → (∀ e ∈ h2, (e.label = 2 ↔ e.target.1 ∈ P)) →
    (lastLanding h1 = A.init ∧ lastLanding h2 = A.init) ∨
      (lastLanding h1).1 = (lastLanding h2).1 := by
  induction k with
  | zero =>
    intro h1 h2 _ _ l1 l2 _ _ _
    rw [List.length_eq_zero_iff.mp l1, List.length_eq_zero_iff.mp l2]
    exact Or.inl ⟨lastLanding_nil, lastLanding_nil⟩
  | succ k ih =>
    intro h1' h2' hh1 hh2 l1 l2 hd p1 p2
    obtain ⟨h1, e1, rfl, hh1', l1', he1⟩ := BCMPK3.history_snoc A h1' k hh1 l1
    obtain ⟨h2, e2, rfl, hh2', l2', he2⟩ := BCMPK3.history_snoc A h2' k hh2 l2
    simp only [List.map_append, List.map_cons, List.map_nil] at hd
    obtain ⟨hd0, hde⟩ := List.append_inj hd (by simp [l1', l2'])
    have hdir : e1.dir = e2.dir := by simpa using hde
    have hnode : e1.target.1 = e2.target.1 := by
      change e1.src.1 ++ [e1.dir] = e2.src.1 ++ [e2.dir]
      rw [he1, he2, BCMPK3.endPos_node A k h1 hh1' l1', BCMPK3.endPos_node A k h2 hh2' l2', hd0,
        hdir]
    have hlab : e1.label = 2 ↔ e2.label = 2 := by
      rw [p1 e1 (by simp), p2 e2 (by simp), hnode]
    rw [lastLanding_snoc, lastLanding_snoc]
    by_cases hl2 : e1.label = 2
    · right
      rw [if_pos hl2, if_pos (hlab.mp hl2)]
      exact hnode
    · rw [if_neg hl2, if_neg fun h => hl2 (hlab.mpr h)]
      exact ih h1 h2 hh1' hh2' l1' l2' hd0 (fun e he => p1 e (by simp [he]))
        (fun e he => p2 e (by simp [he]))

end Public

/-- In a 3-public game every strategy has at most `|Q|` landings at every position. -/
theorem landings_public {D Q : Type} [Fintype Q] (G : PrioritizedGame D Q 3)
    (P : Set (List D)) (hP : ThreePublic G P) (σ : Strategy G.toGame.arena .eve) (u : Pos D Q) :
    (landings σ u).encard ≤ Fintype.card Q := by
  by_cases hall : ∀ y ∈ landings σ u, y = G.toGame.arena.init
  · calc (landings σ u).encard ≤ ({G.toGame.arena.init} : Set (Pos D Q)).encard :=
          Set.encard_le_encard fun y hy => hall y hy
      _ = 1 := Set.encard_singleton _
      _ ≤ Fintype.card Q := by exact_mod_cast card_pos G
  · push Not at hall
    obtain ⟨y0, ⟨h0, hs0, hv0, rfl⟩, hne⟩ := hall
    have hsub : landings σ u ⊆ (fun q => ((lastLanding h0).1, q)) '' Set.univ := by
      rintro y ⟨h, hs, hv, rfl⟩
      refine ⟨(lastLanding h).2, trivial, ?_⟩
      have hl0 := BCMPK3.endPos_length _ h0.length h0 hs0.1 rfl
      have hl := BCMPK3.endPos_length _ h.length h hs.1 rfl
      rw [hv0] at hl0
      rw [hv] at hl
      have hd : h0.map Arena.Edge.dir = h.map Arena.Edge.dir := by
        have a := BCMPK3.endPos_node _ h0.length h0 hs0.1 rfl
        have b := BCMPK3.endPos_node _ h.length h hs.1 rfl
        rw [hv0] at a
        rw [hv] at b
        exact List.append_cancel_left (a.symm.trans b)
      rcases public_pair P h0.length h0 h hs0.1 hs.1 rfl (by omega) hd (hP h0 hs0.1)
        (hP h hs.1) with ⟨h1, -⟩ | hn
      · exact absurd h1 hne
      · exact Prod.ext hn rfl
    calc (landings σ u).encard ≤ ((fun q => ((lastLanding h0).1, q)) '' Set.univ).encard :=
          Set.encard_le_encard hsub
      _ ≤ (Set.univ : Set Q).encard := Set.encard_image_le _ _
      _ = Fintype.card Q := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]

/-- The second conjunct: at most `|Q|` memory states on 3-public games. -/
theorem publicBound : PublicBound := by
  intro D Q _ _ _ _ G hW0 hW1 P hP hw
  obtain ⟨σ, hσ⟩ := hw
  exact landingBound D Q G hW0 hW1 σ hσ _ (landings_public G P hP σ)

/-- **Main theorem.** -/
theorem main : Statement := ⟨landingBound, publicBound⟩

end BCMPK11

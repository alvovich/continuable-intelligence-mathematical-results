import BCMPK11.K3.Sanity
import BCMPK11.K3.Plays

/-!
# Basic lemmas for Lemma Y.1 and Theorem R

Here "the note" is the accompanying note on Theorem R (same authors).

1. `histKey_le_iff`: the key order is "prof 2 first, then prof 1", each lexicographic.
2. `hset_finite` (Lemma 12 of the note): with finite `D`, `Q`, every `H_σ(v, m)` is finite.
3. `rep_greatest_along` (Lemma 13 of the note): along every play consistent with `σ_T`, `repAt n`
is a greatest
   element of `H_σ(v_n, m_n)`; `move_along`: Eve's moves are `σ` applied to it.
4. `lemmaY1_imp_theoremR`: Theorem R follows from Lemma Y.1.
-/

set_option autoImplicit false

namespace BCMPK3

open BCMP BCMPK3

/-! ## 1. The order key -/

theorem histKey_le_iff {D Q : Type} {A : Arena D Q (Fin 3)} (h h' : List A.Edge) :
    histKey h' ≤ histKey h ↔
      LexLt (prof 2 h') (prof 2 h) ∨
        (prof 2 h' = prof 2 h ∧ ¬ LexLt (prof 1 h) (prof 1 h')) := by
  unfold histKey LexLt
  rw [Prod.Lex.toLex_le_toLex]
  simp only [toLex_inj]
  exact or_congr Iff.rfl (and_congr Iff.rfl not_lt.symm)

/-! ## 2. Finiteness of `H_σ(v, m)` -/

section Fin

variable {D Q : Type} [Finite D] [Finite Q] (A : Arena D Q (Fin 3))

theorem edges_from_finite (x : Pos D Q) : {e : A.Edge | e.src = x}.Finite := by
  refine Set.Finite.of_finite_image (f := fun e : A.Edge => (e.label, e.dir, e.tgt))
    (Set.toFinite _) ?_
  rintro ⟨s, l, d, p, hl⟩ hs ⟨s', l', d', p', hl'⟩ hs' he
  simp only [Set.mem_ofPred_eq] at hs hs'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  subst hs hs'
  rfl

omit [Finite D] [Finite Q] in
theorem history_snoc (h' : List A.Edge) (k : ℕ) (hh : A.IsHistory h') (hl : h'.length = k + 1) :
    ∃ (h : List A.Edge) (e : A.Edge), h' = h ++ [e] ∧ A.IsHistory h ∧ h.length = k ∧
      e.src = A.endPos h := by
  have hk : k < h'.length := by omega
  refine ⟨h'.take k, h'[k], ?_, ?_, ?_, ?_⟩
  · rw [List.take_append_getElem hk, List.take_of_length_le (by omega)]
  · intro i hi
    have hi' : i < h'.length := by simp at hi; omega
    have := hh i hi'
    rw [List.getElem_take, this, List.take_take]
    congr 2
    simp at hi; omega
  · simp; omega
  · exact hh k hk

theorem histories_finite (k : ℕ) : {h : List A.Edge | A.IsHistory h ∧ h.length = k}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton ([] : List A.Edge)).subset ?_
    rintro h ⟨-, hl⟩
    simpa using hl
  | succ k ih =>
    refine (ih.biUnion fun h _ => (edges_from_finite A (A.endPos h)).image
      (fun e => h ++ [e])).subset ?_
    rintro h' ⟨hh, hl⟩
    obtain ⟨h, e, rfl, hh0, hl0, he⟩ := history_snoc A h' k hh hl
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨h, ⟨hh0, hl0⟩, e, he, rfl⟩

omit [Finite D] [Finite Q] in
theorem endPos_length (k : ℕ) : ∀ h : List A.Edge, A.IsHistory h → h.length = k →
    (A.endPos h).1.length = A.init.1.length + k := by
  induction k with
  | zero =>
    intro h _ hl
    rw [List.length_eq_zero_iff.mp hl]
    simp [Arena.endPos]
  | succ k ih =>
    intro h' hh hl
    obtain ⟨h, e, rfl, hh0, hl0, he⟩ := history_snoc A h' k hh hl
    have h1 : A.endPos (h ++ [e]) = e.target := by simp [Arena.endPos]
    rw [h1]
    change (e.src.1 ++ [e.dir]).length = _
    rw [List.length_append, he, ih h hh0 hl0]
    simp only [List.length_singleton]
    omega

theorem hset_finite (σ : Strategy A .eve) {M : Type} (T : Transducer A M) (v : Pos D Q) (m : M) :
    (Hset A σ T v m).Finite := by
  refine (histories_finite A (v.1.length - A.init.1.length)).subset ?_
  rintro h ⟨⟨hh, -⟩, hv, -⟩
  refine ⟨hh, ?_⟩
  have := endPos_length A h.length h hh rfl
  rw [hv] at this
  omega

end Fin

/-! ## 3. Along plays of `σ_T` the representative is a greatest σ-history -/

section Along

variable {D Q : Type} [Finite D] [Finite Q] {A : Arena D Q (Fin 3)}

omit [Finite D] [Finite Q] in
theorem move_congr {pl : Player} (σ : Strategy A pl) (h1 h2 : List A.Edge) (e : h1 = h2)
    (ho1 : A.owner (A.endPos h1) = pl) (ho2 : A.owner (A.endPos h2) = pl) :
    σ.move h1 ho1 = σ.move h2 ho2 := by
  subst e; rfl

theorem greatest_of_nonempty (σ : Strategy A .eve) {M : Type} (T : Transducer A M)
    (v : Pos D Q) (m : M) (hne : (Hset A σ T v m).Nonempty) :
    IsGreatestKey (Hset A σ T v m) (rep σ T v m) := by
  obtain ⟨h, hmem, hmax⟩ := Set.exists_max_image _ histKey (hset_finite A σ T v m) hne
  exact rep_isGreatestKey σ T m v ⟨h, hmem, hmax⟩

omit [Finite D] [Finite Q] in
theorem snoc_mem (σ : Strategy A .eve) {M : Type} (T : Transducer A M) (v : Pos D Q) (m : M)
    (g : List A.Edge) (hg : g ∈ Hset A σ T v m) (e : A.Edge) (hsrc : e.src = v)
    (hmove : ∀ ho : A.owner v = .eve, e = σ.move g (by rw [hg.2.1]; exact ho)) :
    g ++ [e] ∈ Hset A σ T e.target (T.upd m e) := by
  obtain ⟨⟨hh, hs⟩, hv, hm⟩ := hg
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i g.length with hlt | hge
    · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
      exact hh i hlt
    · have hi : i = g.length := by omega
      subst hi
      simp [hsrc, hv]
  · intro i hi ho
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i g.length with hlt | hge
    · rw [List.getElem_append_left hlt]
      rw [hs i hlt (by rwa [List.take_append_of_le_length hlt.le] at ho)]
      exact move_congr σ _ _ (List.take_append_of_le_length hlt.le).symm _ _
    · have hi' : i = g.length := by omega
      subst hi'
      have ho' : A.owner v = .eve := by simpa [hv] using ho
      rw [move_congr σ _ g (by simp) ho (by rw [hv]; exact ho')]
      have hlast : (g ++ [e])[g.length] = e := by simp
      rw [hlast]
      exact hmove ho'
  · simp [Arena.endPos]
  · simp [Transducer.run, List.foldl_append, ← hm]

theorem rep_greatest_along (σ : Strategy A .eve) {M : Type} (T : Transducer A M)
    (π : ℕ → A.Edge) (hπ : A.IsPlay π) (hc : (sigmaT σ T).toStrategy.Consistent π) :
    ∀ n, IsGreatestKey (Hset A σ T (A.endPos (A.hist π n)) (T.run (A.hist π n)))
      (repAt σ T π n) := by
  intro n
  apply greatest_of_nonempty
  induction n with
  | zero =>
    refine ⟨[], ⟨⟨fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp)⟩, ?_, ?_⟩⟩
    · simp [Arena.hist]
    · simp [Arena.hist]
  | succ n ih =>
    have hg := greatest_of_nonempty σ T _ _ ih
    refine ⟨rep σ T (A.endPos (A.hist π n)) (T.run (A.hist π n)) ++ [π n], ?_⟩
    have key := snoc_mem σ T _ _ _ hg.1 (π n) (src_eq_endPos A hπ n) (fun ho => by
      rw [hc n ho]
      change sigmaTChoose σ T (T.run (A.hist π n)) (A.endPos (A.hist π n)) ho = _
      unfold sigmaTChoose
      rw [dif_pos hg])
    rw [endPos_hist_succ, hist_succ]
    simpa [Transducer.run, List.foldl_append] using key

/-- On plays of `σ_T`, every move of Eve is `σ` applied to the representative: the fixed edge
`fallbackEdge` is never played. -/
theorem move_along (σ : Strategy A .eve) {M : Type} (T : Transducer A M)
    (π : ℕ → A.Edge) (hπ : A.IsPlay π) (hc : (sigmaT σ T).toStrategy.Consistent π) (n : ℕ)
    (ho : A.owner (A.endPos (A.hist π n)) = .eve) :
    π n = σ.move (repAt σ T π n) (by rw [(rep_greatest_along σ T π hπ hc n).1.2.1]; exact ho) := by
  rw [hc n ho]
  change sigmaTChoose σ T (T.run (A.hist π n)) (A.endPos (A.hist π n)) ho = _
  unfold sigmaTChoose
  exact dif_pos (rep_greatest_along σ T π hπ hc n)

end Along

/-! ## 4. Theorem R from Lemma Y.1 -/

theorem memChoose_congr {D Q Λ : Type} {A : Arena D Q Λ} {pl : Player} {M : Type}
    (S : MemStrategy A pl M) (m m' : M) (v v' : Pos D Q) (hm : m = m') (hv : v = v')
    (ho : A.owner v = pl) (ho' : A.owner v' = pl) : S.choose m v ho = S.choose m' v' ho' := by
  subst hm hv; rfl

theorem lemmaY1_imp_theoremR : LemmaY1 → TheoremR := by
  intro hY D Q _ _ _ _ G hW0 hW1 c
  constructor
  · rintro ⟨M, _, hM, S, hS⟩
    refine ⟨S.toStrategy, hS, M, inferInstance, hM, ⟨S.init, S.update⟩, ?_⟩
    intro π hπ hc hd
    have hcS : S.toStrategy.Consistent π := by
      intro n ho
      rw [move_along S.toStrategy ⟨S.init, S.update⟩ π hπ hc n ho]
      have hr := rep_greatest_along S.toStrategy ⟨S.init, S.update⟩ π hπ hc n
      exact memChoose_congr S _ _ _ _ hr.1.2.2 hr.1.2.1 _ _
    obtain ⟨i, ⟨hi, hmax⟩, hb⟩ := hS π hπ hcS
    obtain ⟨h1, h2, -⟩ := hd
    have hle : (1 : Fin 3) ≤ i := hmax 1 h1
    fin_cases i
    · exact absurd hle (by decide)
    · simp [hW1] at hb
    · exact h2 hi
  · rintro ⟨σ, hσ, M, _, hM, T, hT⟩
    exact ⟨M, inferInstance, hM, sigmaT σ T, fun π hπ hc =>
      hY D Q G hW0 hW1 σ hσ M T π hπ hc (hT π hπ hc)⟩


end BCMPK3

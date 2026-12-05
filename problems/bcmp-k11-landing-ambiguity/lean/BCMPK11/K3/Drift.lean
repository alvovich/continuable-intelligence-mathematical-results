import BCMPK11.K3.LexLimit
import BCMPK11.K3.Konig

/-!
# Lemma Y.1 (Lemmas 14, 17, 18 and Theorem 5 of the note)

Here "the note" is the accompanying note on Theorem R (same authors).

Along a play `π` consistent with `σ_T`, write `h_n = repAt σ T π n`.

* `repAt_length`, `repAt_dir`: `h_n` has length `n` and follows the directions of `π`.
* Lemma 14 of the note (`prof2_mono`, `prof2_strict`, `prof1_mono`, `prof1_strict`): `prof 2 h_n` is
  lexicographically nondecreasing, strictly increasing at each step of label `2`; where
  `prof 2 h_{n+1} = prof 2 h_n`, the second key `prof 1` does not decrease, and increases strictly
  at each step of label `1`.
* Lemma 17 of the note (`y15_branch`): if label `2` occurs infinitely often on `π`, the limit of
  `prof 2 h_n` has infinitely many `true`, Kőnig gives a σ-play on the branch of `π` with
  infinitely many labels `2`, and since `σ` wins, the branch lies in `W 2`.
* Lemma 18 of the note, contrapositive (`y17_false`): if label `1` occurs infinitely often and
  `prof 2 h_n` increases
  strictly only finitely often, then the second key converges to a limit with infinitely many
  `true`, and Kőnig gives a σ-play whose maximal label seen infinitely often is `1`; it lies in
  `W 1 = ∅`, a contradiction.
* `lemmaY1`: Lemma Y.1 (the case of maximal label `0` is won through `W 0 = univ`).
-/

set_option autoImplicit false

namespace BCMPK3

open BCMP

/-! ## Profiles of a one-edge extension, histories along a play -/

section Prof

variable {D Q : Type} {A : Arena D Q (Fin 3)}

theorem prof_of_ge (r : Fin 3) (h : List A.Edge) (i : ℕ) (hi : h.length ≤ i) :
    prof r h i = false := by
  unfold prof
  rw [dif_neg (by omega)]

theorem prof_of_lt (r : Fin 3) (h : List A.Edge) (i : ℕ) (hi : i < h.length) :
    prof r h i = decide ((h[i]'hi).label = r) := by
  unfold prof
  rw [dif_pos hi]

theorem prof_snoc_of_lt (r : Fin 3) (h : List A.Edge) (e : A.Edge) (i : ℕ) (hi : i < h.length) :
    prof r (h ++ [e]) i = prof r h i := by
  rw [prof_of_lt r (h ++ [e]) i (by simp; omega), prof_of_lt r h i hi,
    List.getElem_append_left hi]

theorem prof_snoc_length (r : Fin 3) (h : List A.Edge) (e : A.Edge) :
    prof r (h ++ [e]) h.length = decide (e.label = r) := by
  rw [prof_of_lt r (h ++ [e]) h.length (by simp)]
  simp

/-- Appending an edge does not decrease a profile (the new bit sits where the old one was
`false`). -/
theorem prof_le_snoc (r : Fin 3) (h : List A.Edge) (e : A.Edge) :
    toLex (prof r h) ≤ toLex (prof r (h ++ [e])) := by
  rw [← not_lt]
  intro hlt
  obtain ⟨i, -, h1, h2⟩ := (lexLt_iff _ _).1 hlt
  rcases Nat.lt_or_ge i h.length with hi | hi
  · rw [prof_snoc_of_lt r h e i hi, h2] at h1
    exact absurd h1 (by decide)
  · rw [prof_of_ge r h i hi] at h2
    exact absurd h2 (by decide)

/-- Appending an edge of label `r` increases the profile `prof r` strictly. -/
theorem prof_lt_snoc (r : Fin 3) (h : List A.Edge) (e : A.Edge) (he : e.label = r) :
    toLex (prof r h) < toLex (prof r (h ++ [e])) :=
  (lexLt_iff _ _).2 ⟨h.length, fun j hj => (prof_snoc_of_lt r h e j hj).symm,
    prof_of_ge r h h.length le_rfl, by rw [prof_snoc_length]; simp [he]⟩

/-- The node of the end position of a history is the initial node followed by the directions. -/
theorem endPos_node (A : Arena D Q (Fin 3)) (k : ℕ) : ∀ h : List A.Edge, A.IsHistory h →
    h.length = k → (A.endPos h).1 = A.init.1 ++ h.map Arena.Edge.dir := by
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
    change e.src.1 ++ [e.dir] = _
    rw [he, ih h hh0 hl0]
    simp

/-- The first `n` edges of a play form a history. -/
theorem hist_isHistory {π : ℕ → A.Edge} (hπ : A.IsPlay π) (n : ℕ) :
    A.IsHistory (A.hist π n) := by
  intro i hi
  have hi' : i < n := by simpa [Arena.hist] using hi
  have e : (A.hist π n).take i = A.hist π i := by
    apply List.ext_getElem
    · simp only [Arena.hist, List.length_take, List.length_map, List.length_range]
      omega
    · intro j h1 h2
      simp [Arena.hist]
  have g : (A.hist π n)[i]'hi = π i := by simp [Arena.hist]
  rw [g, e]
  exact src_eq_endPos A hπ i

/-- Plays with the same directions have the same branch. -/
theorem branch_congr {ρ π : ℕ → A.Edge} (h : ∀ n, (ρ n).dir = (π n).dir) :
    A.branch ρ = A.branch π := by
  funext n
  unfold Arena.branch
  split_ifs
  · rfl
  · rw [h]

theorem fin3_le_two (a : Fin 3) : a ≤ 2 := by
  fin_cases a <;> decide

theorem fin3_le_one_of_ne_two (a : Fin 3) (h : a ≠ 2) : a ≤ 1 := by
  revert h
  fin_cases a <;> decide

theorem fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> decide

end Prof

/-! ## The representatives along a play of `σ_T` -/

section Along

variable {D Q : Type} [Finite D] [Finite Q] {A : Arena D Q (Fin 3)} (σ : Strategy A .eve)
  {M : Type} (T : Transducer A M) {π : ℕ → A.Edge} (hπ : A.IsPlay π)
  (hc : (sigmaT σ T).toStrategy.Consistent π)

include hπ hc

theorem repAt_length (n : ℕ) : (repAt σ T π n).length = n := by
  have hg := rep_greatest_along σ T π hπ hc n
  have h1 := endPos_length A (repAt σ T π n).length _ hg.1.1.1 rfl
  have h2 := endPos_length A n (A.hist π n) (hist_isHistory hπ n) (by simp [Arena.hist])
  rw [hg.1.2.1] at h1
  omega

theorem repAt_dir (n i : ℕ) (hi : i < (repAt σ T π n).length) :
    ((repAt σ T π n)[i]'hi).dir = (π i).dir := by
  have hg := rep_greatest_along σ T π hπ hc n
  have h1 := endPos_node A (repAt σ T π n).length _ hg.1.1.1 rfl
  have h2 := endPos_node A n (A.hist π n) (hist_isHistory hπ n) (by simp [Arena.hist])
  rw [hg.1.2.1, h2] at h1
  have heq := List.append_cancel_left h1
  have hlen := repAt_length σ T hπ hc n
  have := List.getElem_of_eq heq
    (by simp only [Arena.hist, List.length_map, List.length_range]; omega :
      i < ((A.hist π n).map Arena.Edge.dir).length)
  simpa [Arena.hist] using this.symm

theorem snoc_mem_along (n : ℕ) :
    repAt σ T π n ++ [π n] ∈
      Hset A σ T (A.endPos (A.hist π (n + 1))) (T.run (A.hist π (n + 1))) := by
  have hg := rep_greatest_along σ T π hπ hc n
  have key := snoc_mem σ T _ _ _ hg.1 (π n) (src_eq_endPos A hπ n)
    (fun ho => move_along σ T π hπ hc n ho)
  rw [endPos_hist_succ, hist_succ]
  simpa [Transducer.run, List.foldl_append] using key

theorem key_le_along (n : ℕ) :
    histKey (repAt σ T π n ++ [π n]) ≤ histKey (repAt σ T π (n + 1)) :=
  (rep_greatest_along σ T π hπ hc (n + 1)).2 _ (snoc_mem_along σ T hπ hc n)

theorem prof2_snoc_le (n : ℕ) :
    toLex (prof 2 (repAt σ T π n ++ [π n])) ≤ toLex (prof 2 (repAt σ T π (n + 1))) := by
  rcases (histKey_le_iff _ _).1 (key_le_along σ T hπ hc n) with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq (congrArg toLex h)

/-- **Lemma 14 of the note**, main key: `prof 2 h_n ≤lex prof 2 h_{n+1}`. -/
theorem prof2_mono (n : ℕ) :
    toLex (prof 2 (repAt σ T π n)) ≤ toLex (prof 2 (repAt σ T π (n + 1))) :=
  (prof_le_snoc 2 _ (π n)).trans (prof2_snoc_le σ T hπ hc n)

/-- **Lemma 14 of the note**, strict at a step of label `2`. -/
theorem prof2_strict (n : ℕ) (hl : (π n).label = 2) :
    toLex (prof 2 (repAt σ T π n)) < toLex (prof 2 (repAt σ T π (n + 1))) :=
  (prof_lt_snoc 2 _ (π n) hl).trans_le (prof2_snoc_le σ T hπ hc n)

theorem prof1_snoc_le (n : ℕ) (heq : prof 2 (repAt σ T π (n + 1)) = prof 2 (repAt σ T π n)) :
    toLex (prof 1 (repAt σ T π n ++ [π n])) ≤ toLex (prof 1 (repAt σ T π (n + 1))) := by
  have h1 := prof_le_snoc 2 (repAt σ T π n) (π n)
  have h2 := prof2_snoc_le σ T hπ hc n
  rw [heq] at h2
  have h3 : prof 2 (repAt σ T π n ++ [π n]) = prof 2 (repAt σ T π (n + 1)) := by
    rw [heq]
    exact toLex_inj.1 (le_antisymm h2 h1)
  rcases (histKey_le_iff _ _).1 (key_le_along σ T hπ hc n) with h | ⟨-, h⟩
  · exact absurd h (by rw [h3]; exact lt_irrefl _)
  · exact not_lt.1 h

/-- **Lemma 14 of the note**, second key: where the main key does not move, `prof 1` does not
decrease. -/
theorem prof1_mono (n : ℕ) (heq : prof 2 (repAt σ T π (n + 1)) = prof 2 (repAt σ T π n)) :
    toLex (prof 1 (repAt σ T π n)) ≤ toLex (prof 1 (repAt σ T π (n + 1))) :=
  (prof_le_snoc 1 _ (π n)).trans (prof1_snoc_le σ T hπ hc n heq)

/-- **Lemma 14 of the note**, second key, strict at a step of label `1`. -/
theorem prof1_strict (n : ℕ) (heq : prof 2 (repAt σ T π (n + 1)) = prof 2 (repAt σ T π n))
    (hl : (π n).label = 1) :
    toLex (prof 1 (repAt σ T π n)) < toLex (prof 1 (repAt σ T π (n + 1))) :=
  (prof_lt_snoc 1 _ (π n) hl).trans_le (prof1_snoc_le σ T hπ hc n heq)

/-- Prefixes of representatives feed Kőnig's lemma: the prefix of length `L ≤ n` of `h_n` is a
σ-history along the directions of `π`, with the label constraint checked on its edges. -/
theorem kgood_rep (ψ : ℕ → Fin 3 → Prop) (L n : ℕ) (hLn : L ≤ n)
    (hψ : ∀ i (hi : i < (repAt σ T π n).length), i < L → ψ i ((repAt σ T π n)[i]'hi).label) :
    KGood σ (fun i => (π i).dir) ψ L ((repAt σ T π n).take L) := by
  have hg := rep_greatest_along σ T π hπ hc n
  have hlen := repAt_length σ T hπ hc n
  refine ⟨isSigmaHistory_take σ hg.1.1 L, by rw [List.length_take, hlen, Nat.min_eq_left hLn],
    fun i hi => ?_⟩
  have hiL : i < L := by simp at hi; omega
  have hin : i < (repAt σ T π n).length := by rw [hlen]; omega
  rw [List.getElem_take]
  exact ⟨repAt_dir σ T hπ hc n i hin, hψ i hin hiL⟩

/-- **Lemma 17 of the note.** If label `2` occurs infinitely often on `π`, and `σ` wins, then the
branch
of `π` lies in `W 2`. -/
theorem y15_branch (W : Fin 3 → Set (Branch D))
    (hσ : ∀ ρ : ℕ → A.Edge, A.IsPlay ρ → σ.Consistent ρ →
      ∃ i, IsMaxInfOften (fun n => (ρ n).label) i ∧ A.branch ρ ∈ W i)
    (hinf : InfOften (fun n => (π n).label) 2) : A.branch π ∈ W 2 := by
  let f : ℕ → ℕ → Bool := fun n => prof 2 (repAt σ T π n)
  have hmono : Monotone fun n => toLex (f n) := monotone_nat_of_le_succ (prof2_mono σ T hπ hc)
  obtain ⟨α, hconv, hdom⟩ := lex_limit f hmono
  have hαinf : {j | α j = true}.Infinite :=
    infinite_true_of_frequently_lt f α hconv hdom fun N => by
      obtain ⟨n, hn, hl⟩ := (infOften_iff_forall_exists _ _).1 hinf N
      exact ⟨n, hn, prof2_strict σ T hπ hc n hl⟩
  obtain ⟨ρ, hρ, hρc, hρl⟩ := konig_play σ (fun i => (π i).dir)
    (fun i l => decide (l = 2) = α i) fun L => by
      obtain ⟨N, hN⟩ := hconv L
      refine ⟨_, kgood_rep σ T hπ hc _ L (max L N) (le_max_left _ _) fun i hi hiL => ?_⟩
      rw [← prof_of_lt]
      exact hN _ (le_max_right _ _) i hiL
  have hρ2 : InfOften (fun n => (ρ n).label) 2 := by
    unfold InfOften
    convert hαinf using 1
    ext n
    simp only [Set.mem_ofPred_eq, ← (hρl n).2, decide_eq_true_iff]
  obtain ⟨i, hi, hb⟩ := hσ ρ hρ hρc
  have hi2 : i = 2 :=
    hi.unique (isMaxInfOften_of_eventually_le 0 (fun n _ => fin3_le_two _) hρ2)
  rw [hi2, branch_congr (fun n => (hρl n).1)] at hb
  exact hb

/-- **Lemma 18 of the note, contrapositive.** If label `1` occurs infinitely often on `π` and the
main key increases
strictly only finitely often, then `σ` does not win (with `W 1 = ∅`): a contradiction. -/
theorem y17_false (W : Fin 3 → Set (Branch D))
    (hσ : ∀ ρ : ℕ → A.Edge, A.IsPlay ρ → σ.Consistent ρ →
      ∃ i, IsMaxInfOften (fun n => (ρ n).label) i ∧ A.branch ρ ∈ W i)
    (hW1 : W 1 = ∅) (hinf1 : InfOften (fun n => (π n).label) 1)
    (hfin : ¬ {n | LexLt (prof 2 (repAt σ T π n)) (prof 2 (repAt σ T π (n + 1)))}.Infinite) :
    False := by
  let f : ℕ → ℕ → Bool := fun n => prof 2 (repAt σ T π n)
  have hmono : Monotone fun n => toLex (f n) := monotone_nat_of_le_succ (prof2_mono σ T hπ hc)
  obtain ⟨N0, hN0⟩ := eventually_const_of_finite_lt f hmono hfin
  have hstep : ∀ n ≥ N0, prof 2 (repAt σ T π (n + 1)) = prof 2 (repAt σ T π n) :=
    fun n hn => (hN0 (n + 1) (by omega)).trans (hN0 n hn).symm
  let g : ℕ → ℕ → Bool := fun k => prof 1 (repAt σ T π (k + N0))
  have hgmono : Monotone fun k => toLex (g k) := monotone_nat_of_le_succ fun k => by
    change toLex (prof 1 (repAt σ T π (k + N0))) ≤ toLex (prof 1 (repAt σ T π (k + 1 + N0)))
    rw [show k + 1 + N0 = k + N0 + 1 by omega]
    exact prof1_mono σ T hπ hc (k + N0) (hstep _ (by omega))
  obtain ⟨β, hconv, hdom⟩ := lex_limit g hgmono
  have hβinf : {j | β j = true}.Infinite :=
    infinite_true_of_frequently_lt g β hconv hdom fun N => by
      obtain ⟨n, hn, hl⟩ := (infOften_iff_forall_exists _ _).1 hinf1 (N + N0)
      refine ⟨n - N0, by omega, ?_⟩
      change toLex (prof 1 (repAt σ T π (n - N0 + N0))) <
        toLex (prof 1 (repAt σ T π (n - N0 + 1 + N0)))
      rw [show n - N0 + N0 = n by omega, show n - N0 + 1 + N0 = n + 1 by omega]
      exact prof1_strict σ T hπ hc n (hstep n (by omega)) hl
  obtain ⟨ρ, hρ, hρc, hρl⟩ := konig_play σ (fun i => (π i).dir)
    (fun i l => decide (l = 2) = f N0 i ∧ decide (l = 1) = β i) fun L => by
      obtain ⟨N, hN⟩ := hconv L
      refine ⟨_, kgood_rep σ T hπ hc _ L (max L N + N0)
        ((le_max_left L N).trans (Nat.le_add_right _ _)) fun i hi hiL => ⟨?_, ?_⟩⟩
      · rw [← prof_of_lt]
        exact congrFun (hN0 _ (Nat.le_add_left _ _)) i
      · rw [← prof_of_lt]
        exact hN _ (le_max_right _ _) i hiL
  have hρ1 : InfOften (fun n => (ρ n).label) 1 := by
    unfold InfOften
    convert hβinf using 1
    ext n
    simp only [Set.mem_ofPred_eq, ← (hρl n).2.2, decide_eq_true_iff]
  have hle : ∀ n ≥ N0, (ρ n).label ≤ 1 := fun n hn => fin3_le_one_of_ne_two _ fun h2 => by
    have h : decide ((ρ n).label = 2) = prof 2 (repAt σ T π N0) n := (hρl n).2.1
    rw [h2, prof_of_ge 2 _ n (by rw [repAt_length σ T hπ hc]; exact hn)] at h
    exact absurd h (by decide)
  obtain ⟨i, hi, hb⟩ := hσ ρ hρ hρc
  have hi1 : i = 1 := hi.unique (isMaxInfOften_of_eventually_le N0 hle hρ1)
  rw [hi1, hW1] at hb
  exact Set.notMem_empty _ hb

end Along

/-- **Lemma Y.1.** -/
theorem lemmaY1 : LemmaY1 := by
  intro D Q _ _ _ _ G hW0 hW1 σ hσ M T π hπ hc hnd
  have hσ' : ∀ ρ : ℕ → G.toGame.arena.Edge, G.toGame.arena.IsPlay ρ → σ.Consistent ρ →
      ∃ i, IsMaxInfOften (fun n => (ρ n).label) i ∧ G.toGame.arena.branch ρ ∈ G.W i :=
    fun ρ h1 h2 => hσ ρ h1 h2
  change ∃ i, IsMaxInfOften (fun n => (π n).label) i ∧ G.toGame.arena.branch π ∈ G.W i
  obtain ⟨i, hi, -⟩ := exists_unique_isMaxInfOften (fun n => (π n).label)
  refine ⟨i, hi, ?_⟩
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [hW0]
    trivial
  · exfalso
    refine y17_false σ T hπ hc G.W hσ' hW1 hi.1 fun hinf => hnd ⟨hi.1, fun h2 => ?_, hinf⟩
    exact absurd (hi.2 2 h2) (by decide)
  · exact y15_branch σ T hπ hc G.W hσ' hi.1

end BCMPK3

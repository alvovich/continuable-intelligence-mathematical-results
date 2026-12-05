import BCMPK11.Sanity
import BCMPK11.K3.Main

/-!
# The landing transducer and the absence of phantom drift

* `landingT`: the transducer with memory `Pos D Q` that stores the last landing; its run is
  `lastLanding` (`landingT_run`).
* `label_two_lt_depth`, `prof2_eq_false_of_ge`: in a history, every edge with label `2` sits at an
  index below the depth of the last landing, so the profile of priority 3 vanishes from that depth
  on.
* `no_drift_landing`: no play consistent with `σ_T` for the landing transducer is a phantom-drift
  play. After the last edge with label `2` the run is a constant `y`; the profiles of priority 3 of
  the representatives then lie in the finite set of functions vanishing from the depth of `y`, and
  they are monotone (`BCMPK3.prof2_mono`), so they increase strictly only finitely often.
-/

set_option autoImplicit false

namespace BCMPK11

open BCMP

section Transducer

variable {D Q : Type} {A : Arena D Q (Fin 3)}

/-- The landing transducer: memory `Pos D Q`, initial state `A.init`; an edge with label `2`
writes its target, every other edge keeps the state. -/
def landingT (A : Arena D Q (Fin 3)) : BCMPK3.Transducer A (Pos D Q) :=
  ⟨A.init, fun m e => if e.label = 2 then e.target else m⟩

theorem lastLanding_snoc (h : List A.Edge) (e : A.Edge) :
    lastLanding (h ++ [e]) = if e.label = 2 then e.target else lastLanding h := by
  unfold lastLanding
  rw [List.filter_append]
  by_cases he : e.label = 2
  · simp [he]
  · simp [he]

/-- The run of the landing transducer is the last landing. -/
theorem landingT_run (h : List A.Edge) : (landingT A).run h = lastLanding h := by
  induction h using List.reverseRecOn with
  | nil => rw [lastLanding_nil]; rfl
  | append_singleton h e ih =>
    rw [lastLanding_snoc, ← ih]
    simp [BCMPK3.Transducer.run, List.foldl_append, landingT]

end Transducer

section Depth

variable {D Q : Type} {A : Arena D Q (Fin 3)}

/-- In a history, every edge with label `2` sits below the depth of the last landing: its index is
less than `|node(lastLanding h)| - |node(init)|`. -/
theorem label_two_lt_depth (k : ℕ) : ∀ h : List A.Edge, A.IsHistory h → h.length = k →
    ∀ (i : ℕ) (hi : i < h.length), (h[i]'hi).label = 2 →
      i < (lastLanding h).1.length - A.init.1.length := by
  induction k with
  | zero =>
    intro h _ hl i hi
    omega
  | succ k ih =>
    intro h' hh hl i hi hlab
    obtain ⟨h, e, rfl, hh0, hl0, he⟩ := BCMPK3.history_snoc A h' k hh hl
    rw [lastLanding_snoc]
    have hlen := BCMPK3.endPos_length A k h hh0 hl0
    simp only [List.length_append, List.length_singleton] at hi
    by_cases h2 : e.label = 2
    · rw [if_pos h2]
      change i < (e.src.1 ++ [e.dir]).length - A.init.1.length
      rw [he, List.length_append, hlen, List.length_singleton]
      omega
    · rw [if_neg h2]
      rcases Nat.lt_or_ge i h.length with hlt | hge
      · rw [List.getElem_append_left hlt] at hlab
        exact ih h hh0 hl0 i hlt hlab
      · have hi' : i = h.length := by omega
        subst hi'
        exact absurd (by simpa using hlab) h2

/-- The profile of priority 3 of a history vanishes from the depth of its last landing on. -/
theorem prof2_eq_false_of_ge (h : List A.Edge) (hh : A.IsHistory h) (i : ℕ)
    (hi : (lastLanding h).1.length - A.init.1.length ≤ i) : BCMPK3.prof 2 h i = false := by
  unfold BCMPK3.prof
  split_ifs with hlt
  · have := label_two_lt_depth h.length h hh rfl i hlt
    simp only [decide_eq_false_iff_not]
    intro hl
    exact absurd (this hl) (by omega)
  · rfl

end Depth

section NoDrift

/-- Functions `ℕ → Bool` that vanish from `d` on form a finite set. -/
theorem finite_vanishing (d : ℕ) : {g : ℕ → Bool | ∀ i, d ≤ i → g i = false}.Finite := by
  refine (Set.finite_range fun (v : Fin d → Bool) (i : ℕ) =>
    if hi : i < d then v ⟨i, hi⟩ else false).subset ?_
  intro g hg
  refine ⟨fun i => g i, funext fun i => ?_⟩
  by_cases hi : i < d
  · simp [hi]
  · simp only [hi, dite_false]
    exact (hg i (by omega)).symm

variable {D Q : Type} [Finite D] [Finite Q] {A : Arena D Q (Fin 3)}

/-- **No phantom drift for the landing transducer.** -/
theorem no_drift_landing (σ : Strategy A .eve) (π : ℕ → A.Edge) (hπ : A.IsPlay π)
    (hc : (BCMPK3.sigmaT σ (landingT A)).toStrategy.Consistent π) :
    ¬ BCMPK3.IsPhantomDrift σ (landingT A) π := by
  rintro ⟨-, hfin, hdrift⟩
  obtain ⟨N, hN⟩ := (not_infOften_iff _ _).mp hfin
  set T := landingT A
  -- the run is constant from `N` on
  have hrun : ∀ n, N ≤ n → T.run (A.hist π n) = T.run (A.hist π N) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [BCMPK3.hist_succ]
      simp only [BCMPK3.Transducer.run, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (if (π n).label = 2 then (π n).target else T.run (A.hist π n)) = _
      rw [if_neg (hN n hn), ih]
      rfl
  set y := T.run (A.hist π N)
  set d := y.1.length - A.init.1.length
  -- from `N` on, the profile of the representative vanishes from `d` on
  have hvan : ∀ n, N ≤ n → BCMPK3.prof 2 (BCMPK3.repAt σ T π n) ∈
      {g : ℕ → Bool | ∀ i, d ≤ i → g i = false} := by
    intro n hn i hi
    have hg := BCMPK3.rep_greatest_along σ T π hπ hc n
    have hl : lastLanding (BCMPK3.repAt σ T π n) = y := by
      rw [← landingT_run, ← hrun n hn]
      exact hg.1.2.2
    refine prof2_eq_false_of_ge _ hg.1.1.1 i ?_
    rw [hl]
    exact hi
  have hmono : Monotone fun n => toLex (BCMPK3.prof 2 (BCMPK3.repAt σ T π n)) :=
    monotone_nat_of_le_succ (BCMPK3.prof2_mono σ T hπ hc)
  set s := {n | BCMPK3.LexLt (BCMPK3.prof 2 (BCMPK3.repAt σ T π n))
    (BCMPK3.prof 2 (BCMPK3.repAt σ T π (n + 1)))} ∩ Set.Ici N
  have hs : s.Infinite := by
    have : s = {n | BCMPK3.LexLt (BCMPK3.prof 2 (BCMPK3.repAt σ T π n))
        (BCMPK3.prof 2 (BCMPK3.repAt σ T π (n + 1)))} \ Set.Iio N := by
      ext n; simp [s, Set.mem_Ici, not_lt]
    rw [this]
    exact hdrift.sdiff (Set.finite_Iio N)
  refine Set.infinite_of_injOn_mapsTo (f := fun n => BCMPK3.prof 2 (BCMPK3.repAt σ T π (n + 1)))
    ?_ ?_ hs (finite_vanishing d)
  · intro n hn m hm hnm
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : toLex (BCMPK3.prof 2 (BCMPK3.repAt σ T π (n + 1))) ≤
          toLex (BCMPK3.prof 2 (BCMPK3.repAt σ T π m)) := hmono (by omega)
      have h2 := hm.1
      unfold BCMPK3.LexLt at h2
      simp only at hnm
      rw [hnm] at h1
      exact absurd (h1.trans_lt h2) (lt_irrefl _)
    · have h1 : toLex (BCMPK3.prof 2 (BCMPK3.repAt σ T π (m + 1))) ≤
          toLex (BCMPK3.prof 2 (BCMPK3.repAt σ T π n)) := hmono (by omega)
      have h2 := hn.1
      unfold BCMPK3.LexLt at h2
      simp only at hnm
      rw [← hnm] at h1
      exact absurd (h1.trans_lt h2) (lt_irrefl _)
  · intro n hn
    exact hvan (n + 1) (by have := hn.2; simp only [Set.mem_Ici] at this; omega)

end NoDrift

end BCMPK11

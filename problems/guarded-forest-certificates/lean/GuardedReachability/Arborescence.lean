import GuardedReachability.Forests
import Mathlib.Dynamics.PeriodicPts.Defs

namespace GuardedReachability

variable {V : Type*} [DecidableEq V]

/-- Install the sole outgoing edge of the good root. The bad root remains
fixed in the successor map. -/
def attachGoodRoot (next : V → V) (good start : V) (v : V) : V :=
  if v = good then start else next v

theorem attach_preserves_avoiding_good {next : V → V} {good start v : V}
    (hfixed : next good = good) (n : ℕ) (h : (next^[n]) v ≠ good) :
    (attachGoodRoot next good start)^[n] v = (next^[n]) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply'] at h ⊢
    have hprior : (next^[n]) v ≠ good := fun e => h (e ▸ hfixed)
    rw [ih hprior, attachGoodRoot, if_neg hprior]

theorem attach_reaches_good {next : V → V} {good start v : V}
    (hfixed : next good = good) (h : ∃ n : ℕ, (next^[n]) v = good) :
    ∃ n : ℕ, (attachGoodRoot next good start)^[n] v = good := by
  classical
  have hit := Nat.find_spec h
  cases hn : Nat.find h with
  | zero =>
    refine ⟨0, ?_⟩
    rwa [hn] at hit
  | succ n =>
    have prior : (next^[n]) v ≠ good := by
      intro e
      have hle := Nat.find_min' h e
      rw [hn] at hle
      exact Nat.not_succ_le_self n hle
    have heq := attach_preserves_avoiding_good (start := start) hfixed n prior
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply', heq, attachGoodRoot, if_neg prior]
    rwa [hn, Function.iterate_succ_apply'] at hit

/-- With two roots, adding the good-to-start edge yields a bad-rooted
arborescence precisely when the old start drained to the bad root. -/
theorem attach_arborescence_iff {next : V → V} {good bad start : V}
    (hgb : good ≠ bad) (hsb : start ≠ bad)
    (hgood : next good = good) (hbad : next bad = bad)
    (hforest : ∀ v, ∃ n : ℕ, (next^[n]) v = good ∨ (next^[n]) v = bad) :
    (∀ v, ∃ n : ℕ, (attachGoodRoot next good start)^[n] v = bad) ↔
      ∃ n : ℕ, (next^[n]) start = bad := by
  constructor
  · intro htree
    by_contra! hno
    obtain ⟨n, h⟩ := hforest start
    have hhit : (next^[n]) start = good := h.resolve_right (hno n)
    obtain ⟨k, hk⟩ := attach_reaches_good (start := start) hgood ⟨n, hhit⟩
    let f := attachGoodRoot next good start
    have hcycle : Function.IsPeriodicPt f (k + 1) start := by
      change (f^[k + 1]) start = start
      rw [Function.iterate_succ_apply', hk]
      simp [f, attachGoodRoot]
    obtain ⟨m, hm⟩ := htree start
    have hfb : f bad = bad := by simp [f, attachGoodRoot, Ne.symm hgb, hbad]
    have hlarge : m ≤ (k + 1) * (m + 1) := by
      calc
        m ≤ m + 1 := Nat.le_succ m
        _ = 1 * (m + 1) := (one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le k))
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hlarge
    have hback := hcycle.mul_const (m + 1)
    change (f^[(k + 1) * (m + 1)]) start = start at hback
    rw [hj, Nat.add_comm m j, Function.iterate_add_apply, hm,
      Function.iterate_fixed hfb] at hback
    exact hsb hback.symm
  · rintro ⟨k, hk⟩ v
    have hnew := attach_preserves_avoiding_good (start := start) hgood k
      (hk ▸ Ne.symm hgb)
    obtain ⟨n, hn⟩ := hforest v
    rcases hn with hg | hb
    · obtain ⟨j, hj⟩ := attach_reaches_good (start := start) hgood ⟨n, hg⟩
      refine ⟨k + (j + 1), ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_succ_apply', hj]
      simpa [attachGoodRoot, hk] using hnew
    · exact ⟨n, (attach_preserves_avoiding_good (start := start) hgood n
        (hb ▸ Ne.symm hgb)).trans hb⟩

/-- Delete the artificial edge by restoring the good root as a fixed point. -/
def detachGoodRoot (next : V → V) (good : V) : V → V :=
  attachGoodRoot next good good

theorem detach_attach {next : V → V} {good start : V} (hgood : next good = good) :
    detachGoodRoot (attachGoodRoot next good start) good = next := by
  funext v
  by_cases h : v = good
  · subst v
    simp [detachGoodRoot, attachGoodRoot, hgood]
  · simp [detachGoodRoot, attachGoodRoot, h]

theorem attach_detach {next : V → V} {good start : V} (hedge : next good = start) :
    attachGoodRoot (detachGoodRoot next good) good start = next := by
  funext v
  by_cases h : v = good
  · subst v
    simp [attachGoodRoot, hedge]
  · simp [detachGoodRoot, attachGoodRoot, h]

/-- Restoring the good root in a bad-rooted arborescence yields a forest.
The path may first hit the restored root, or follow the old path to bad. -/
theorem detach_forest {next : V → V} {good bad : V}
    (htree : ∀ v, ∃ n : ℕ, (next^[n]) v = bad) :
    ∀ v, ∃ n : ℕ, ((detachGoodRoot next good)^[n]) v = good ∨
      ((detachGoodRoot next good)^[n]) v = bad := by
  intro v
  obtain ⟨n, hn⟩ := htree v
  have step (j : ℕ) :
      ((detachGoodRoot next good)^[j]) v = good ∨
      ((detachGoodRoot next good)^[j]) v = (next^[j]) v := by
    induction j with
    | zero => exact Or.inr rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      rcases ih with hg | he
      · left
        rw [hg]
        simp [detachGoodRoot, attachGoodRoot]
      · by_cases hg : (next^[j]) v = good
        · left
          rw [he]
          simp [detachGoodRoot, attachGoodRoot, hg]
        · right
          rw [he]
          simp [detachGoodRoot, attachGoodRoot, hg]
  rcases step n with hg | he
  · exact ⟨n, Or.inl hg⟩
  · exact ⟨n, Or.inr (he.trans hn)⟩

/-- Deleting the artificial edge of an arborescence recovers a bad forest. -/
theorem detach_start_drains_bad {next : V → V} {good bad start : V}
    (hgb : good ≠ bad) (hsb : start ≠ bad) (hbad : next bad = bad)
    (hedge : next good = start) (htree : ∀ v, ∃ n : ℕ, (next^[n]) v = bad) :
    ∃ n : ℕ, ((detachGoodRoot next good)^[n]) start = bad := by
  have hfixed : detachGoodRoot next good good = good := by
    simp [detachGoodRoot, attachGoodRoot]
  have hbad' : detachGoodRoot next good bad = bad := by
    simp [detachGoodRoot, attachGoodRoot, Ne.symm hgb, hbad]
  apply (attach_arborescence_iff hgb hsb hfixed hbad' (detach_forest htree)).mp
  rwa [attach_detach hedge]

end GuardedReachability

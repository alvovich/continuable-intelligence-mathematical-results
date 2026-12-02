import RealAlgebraicEffective.CompiledTermOperations
import RealAlgebraicEffective.ErasedGuarded

/-! # Original guarded queries with proof-only model correspondence

Every executable operation is independent of the old model tree; the latter appears only in
its refinement theorem. All structural tests and parameter guards are unchanged.
-/

namespace RealAlgebraicEffective.CompiledQueries
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax CompiledPolynomial CompiledTermOperations

/-- The original three-way leading-coefficient sign distinction. -/
def signTree (p : TermData) : GuardCode ℚ :=
  .branch (negativeGuard p) (negativeGuard_isQF p) (fun _ => .leaf (-1))
    (fun _ => .branch (zeroGuard p) (zeroGuard_isQF p) (fun _ => .leaf 0) (fun _ => .leaf 1))

theorem signTree_represents (p : TermData) :
    (signTree p).Represents (ExecutableQuery.signTree p.raw) := by
  have h := GuardCode.branch_represents (negativeGuard p) (negativeGuard_isQF p)
    _ _ _ _ (fun _ => GuardCode.leaf_represents (-1 : ℚ))
    (fun _ => GuardCode.branch_represents (zeroGuard p) (zeroGuard_isQF p)
      _ _ _ _ (fun _ => GuardCode.leaf_represents (0 : ℚ))
      (fun _ => GuardCode.leaf_represents (1 : ℚ)))
  exact h.congr (by simp only [negativeGuard_raw, zeroGuard_raw, ExecutableQuery.signTree])

/-- The old degree recursion, with deferred guarded children. -/
def jumpAux : ℕ → TermData → GuardCode ℚ :=
  Nat.rec (fun _ => .leaf 0) (fun _ rec p =>
    if termDegree p = 0 then .leaf 0 else
      .branch (zeroGuard p) (zeroGuard_isQF p)
        (fun _ => rec (eraseLeadingTerm p))
        (fun _ => if Odd (termDegree p) then signTree p else .leaf 0))

theorem jumpAux_represents (n : ℕ) (p : TermData) :
    (jumpAux n p).Represents (ExecutableQuery.jumpAux n p.raw) := by
  induction n generalizing p with
  | zero => exact GuardCode.leaf_represents 0
  | succ n ih =>
    change GuardCode.Represents (if termDegree p = 0 then .leaf 0 else
      .branch (zeroGuard p) (zeroGuard_isQF p)
        (fun _ => jumpAux n (eraseLeadingTerm p))
        (fun _ => if Odd (termDegree p) then signTree p else .leaf 0)) _
    rw [ExecutableQuery.jumpAux]
    simp only [← termDegree_eq]
    by_cases h : termDegree p = 0
    · simpa only [if_pos h] using GuardCode.leaf_represents (0 : ℚ)
    · simp only [if_neg h]
      have hy := ih (eraseLeadingTerm p)
      rw [eraseLeadingTerm_raw] at hy
      have hn : (if Odd (termDegree p) then signTree p else GuardCode.leaf 0).Represents
          (if Odd (termDegree p) then ExecutableQuery.signTree p.raw else Guarded.leaf 0) := by
        by_cases ho : Odd (termDegree p)
        · simpa only [if_pos ho] using signTree_represents p
        · simpa only [if_neg ho] using GuardCode.leaf_represents (0 : ℚ)
      have hb := GuardCode.branch_represents (zeroGuard p) (zeroGuard_isQF p)
        _ _ _ _ (fun _ => hy) (fun _ => hn)
      exact hb.congr (by simp only [zeroGuard_raw])

def jumpTree (p : TermData) : GuardCode ℚ := jumpAux (termDegree p + 1) p

theorem jumpTree_represents (p : TermData) :
    (jumpTree p).Represents (ExecutableQuery.jumpTree p.raw) := by
  simpa only [jumpTree, ExecutableQuery.jumpTree, termDegree_eq] using
    jumpAux_represents (termDegree p + 1) p

/-- The old reciprocal Cauchy recursion, with no runtime model argument. -/
def cauchyAux : ℕ → TermData → TermData → GuardCode ℚ :=
  Nat.rec (fun _ _ => .leaf 0) (fun _ rec p q =>
    if termDegree p = 0 then .leaf 0 else
      .branch (zeroGuard p) (zeroGuard_isQF p)
        (fun _ => rec (eraseLeadingTerm p) q)
        (fun _ =>
          let w := evenAux p (termDegree q + 1) q
          GuardCode.map₂ (· - ·) (jumpTree (.mul p w.remainder)) (rec w.remainder p)))

theorem cauchyAux_represents (n : ℕ) (p q : TermData) :
    (cauchyAux n p q).Represents (ExecutableQuery.cauchyAux n p.raw q.raw) := by
  induction n generalizing p q with
  | zero => exact GuardCode.leaf_represents 0
  | succ n ih =>
    change GuardCode.Represents (if termDegree p = 0 then .leaf 0 else
      let w := evenAux p (termDegree q + 1) q
      .branch (zeroGuard p) (zeroGuard_isQF p)
        (fun _ => cauchyAux n (eraseLeadingTerm p) q)
        (fun _ => GuardCode.map₂ (· - ·) (jumpTree (.mul p w.remainder))
          (cauchyAux n w.remainder p))) _
    rw [ExecutableQuery.cauchyAux]
    simp only [← termDegree_eq]
    by_cases h : termDegree p = 0
    · simpa only [if_pos h] using GuardCode.leaf_represents (0 : ℚ)
    · simp only [if_neg h]
      let w := evenAux p (termDegree q + 1) q
      have hw := evenAux_raw p q (termDegree q + 1)
      have hr := congrArg ExecutableSupport.EvenRemainder.remainder hw
      change w.remainder.raw = _ at hr
      have hy := ih (eraseLeadingTerm p) q
      rw [eraseLeadingTerm_raw] at hy
      have hn := GuardCode.map₂_represents (fun a b : ℚ => a - b)
        (jumpTree_represents (.mul p w.remainder)) (ih w.remainder p)
      have hb := GuardCode.branch_represents (zeroGuard p) (zeroGuard_isQF p)
        _ _ _ _ (fun _ => hy) (fun _ => hn)
      exact hb.congr (by simp only [zeroGuard_raw, TermData.mul, hr])

def cauchyTree (p q : TermData) : GuardCode ℚ := cauchyAux (termDegree p + 1) p q

theorem cauchyTree_represents (p q : TermData) :
    (cauchyTree p q).Represents (ExecutableQuery.cauchyTree p.raw q.raw) := by
  simpa only [cauchyTree, ExecutableQuery.cauchyTree, termDegree_eq] using
    cauchyAux_represents (termDegree p + 1) p q

def rootTree (p q : TermData) : GuardCode ℚ := cauchyTree p (.mul (derivativeTerm p) q)

theorem rootTree_represents (p q : TermData) :
    (rootTree p q).Represents (ExecutableQuery.rootTree p.raw q.raw) := by
  exact (cauchyTree_represents p (.mul (derivativeTerm p) q)).congr
    (by simp only [ExecutableQuery.rootTree, TermData.mul, derivativeTerm_raw])

/-- Full real-parameter Cauchy semantics, inherited from the existing theorem. -/
theorem cauchyTree_evalExact {A : Type*} [Ring A] [LinearOrder A]
    (e : A →+* ℝ) (he : StrictMono e) (env : ℕ → A) (p q : TermData) :
    (cauchyTree p q).evalExact env = some
      (Submission.Helpers.cauchyIndex (Submission.Helpers.specialize (e ∘ env)
        (Submission.Helpers.termPoly p.raw)) (Submission.Helpers.specialize (e ∘ env)
        (Submission.Helpers.termPoly q.raw))) := by
  rw [GuardCode.evalExact_correct e he env (cauchyTree_represents p q),
    ExecutableQuery.cauchyTree_correct]

end RealAlgebraicEffective.CompiledQueries

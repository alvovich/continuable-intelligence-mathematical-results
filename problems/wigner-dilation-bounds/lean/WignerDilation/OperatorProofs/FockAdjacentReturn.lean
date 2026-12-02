import WignerDilation.OperatorProofs.FockStack

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

variable {D I : Type*} [DecidableEq I]

/-- Execute a color-valued stack word from right to left, as operator multiplication does. -/
def fockStackRun (f : D → WordStackOp I) (l : List D) (s : Option (List I)) :
    Option (List I) :=
  l.foldr (fun x t ↦ t.bind (f x).eval) s

theorem fockStackRun_append (f : D → WordStackOp I) (l r : List D)
    (s : Option (List I)) :
    fockStackRun f (l ++ r) s = fockStackRun f l (fockStackRun f r s) := by
  simp only [fockStackRun, List.foldr_append]

theorem fockStackRun_cons (f : D → WordStackOp I) (x : D) (l : List D)
    (s : Option (List I)) :
    fockStackRun f (x :: l) s = (fockStackRun f l s).bind (f x).eval := rfl

private theorem exists_adjacent_of_successful_stackRun (f : D → WordStackOp I) (l : List D)
    {s : List I} (hs : fockStackRun f l (some []) = some s) :
    (∀ x ∈ l, ∃ i, f x = .push i) ∨
      ∃ l₁ l₂ x y i, l = l₁ ++ x :: y :: l₂ ∧ f x = .pop i ∧ f y = .push i := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    rw [fockStackRun_cons] at hs
    cases ht : fockStackRun f l (some []) with
    | none => simp [ht] at hs
    | some t =>
      rw [ht] at hs
      rcases ih ht with hPush | ⟨l₁, l₂, y, z, i, hL, hY, hZ⟩
      · cases hX : f x with
        | push i =>
          left
          intro y hY
          rcases List.mem_cons.mp hY with rfl | hY
          · exact ⟨i, hX⟩
          · exact hPush y hY
        | pop i =>
          right
          cases l with
          | nil =>
            have ht0 : t = [] := by simpa [fockStackRun] using ht.symm
            simp [ht0, hX, WordStackOp.eval] at hs
          | cons y u =>
            obtain ⟨j, hY⟩ := hPush y List.mem_cons_self
            rw [fockStackRun_cons, hY] at ht
            cases hu : fockStackRun f u (some []) with
            | none => simp [hu] at ht
            | some v =>
              have ht' : j :: v = t := by simpa [hu, WordStackOp.eval] using ht
              have hEq : i = j := by
                by_contra hNe
                simp [ht'.symm, hX, WordStackOp.eval, hNe] at hs
              exact ⟨[], u, x, y, i, rfl, hX, hEq ▸ hY⟩
      · exact Or.inr ⟨x :: l₁, l₂, y, z, i, congrArg (List.cons x) hL, hY, hZ⟩

private theorem length_fockStackRun_of_pushes (f : D → WordStackOp I) (l : List D)
    (hPush : ∀ x ∈ l, ∃ i, f x = .push i) :
    ∃ s, fockStackRun f l (some []) = some s ∧ s.length = l.length := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨i, hI⟩ := hPush x List.mem_cons_self
    obtain ⟨t, ht, hL⟩ := ih (fun y hy ↦ hPush y (List.mem_cons_of_mem _ hy))
    refine ⟨i :: t, ?_, ?_⟩
    · simp [fockStackRun_cons, ht, hI, WordStackOp.eval]
    · simpa only [List.length_cons] using congrArg Nat.succ hL

/-- A nonempty returning stack word contains an adjacent compatible pop-push pair. -/
theorem exists_adjacent_of_returning_stackRun (f : D → WordStackOp I) (l : List D)
    (hl : l ≠ []) (h : fockStackRun f l (some []) = some []) :
    ∃ l₁ l₂ x y i, l = l₁ ++ x :: y :: l₂ ∧ f x = .pop i ∧ f y = .push i := by
  rcases exists_adjacent_of_successful_stackRun f l h with hPush | hh
  · obtain ⟨s, hs, hL⟩ := length_fockStackRun_of_pushes f l hPush
    apply False.elim
    have hs0 : s = [] := Option.some.inj (hs.symm.trans h)
    apply hl
    rw [hs0, List.length_nil] at hL
    exact List.length_eq_zero_iff.mp hL.symm
  · exact hh

/-- The adjacent pair can be deleted while preserving the full stack map. -/
theorem fockStackRun_delete_adjacent (f : D → WordStackOp I) (l₁ l₂ : List D) (x y : D)
    (i : I) (hx : f x = .pop i) (hy : f y = .push i) (s : Option (List I)) :
    fockStackRun f (l₁ ++ x :: y :: l₂) s = fockStackRun f (l₁ ++ l₂) s := by
  simp only [fockStackRun_append, fockStackRun_cons, hx, hy]
  congr 1
  cases fockStackRun f l₂ s <;> simp [WordStackOp.eval]

end WignerDilation.OperatorProofs

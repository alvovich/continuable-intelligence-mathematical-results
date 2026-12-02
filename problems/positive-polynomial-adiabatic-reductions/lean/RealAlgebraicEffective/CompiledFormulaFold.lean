import RealAlgebraicEffective.CompiledSyntax

/-! # Formula folds with represented atomic terms

The formula height already bounds every atomic term. Atomic metadata is reconstructed by the
same proved term fold at that inherited bound, never by an unproved or external cutoff.
-/

namespace RealAlgebraicEffective.CompiledSyntax
open LeanEval.ProgramVerification.RealClosedFieldQE

/-- Constructor-preserving term reconstruction at a supplied internal structural bound. -/
def rebuildTermFuel (n : ℕ) (t : Term) : TermData :=
  termFuel .var .const (fun _ _ => .add) (fun _ _ => .mul) (fun _ => .neg) n t

theorem rebuildTermFuel_raw (n : ℕ) (t : Term) (h : termDepth t ≤ n) :
    (rebuildTermFuel n t).raw = t := by
  rw [rebuildTermFuel, termFuel_eq_rec _ _ _ _ _ _ h]
  clear h
  induction t with
  | var i => rfl
  | const z => rfl
  | add a b ha hb => exact congrArg₂ Term.add ha hb
  | mul a b ha hb => exact congrArg₂ Term.mul ha hb
  | neg a ha => exact congrArg Term.neg ha

/-- One formula layer; the available height also determines the atomic term folds. -/
def formulaDataLayer {A : Type*} (lt eq : TermData → TermData → A) (fals : A)
    (imp : A → A → A) (all : A → A) (n : ℕ) (rec : Formula → A) : Formula → A
  | .lt a b => lt (rebuildTermFuel n a) (rebuildTermFuel n b)
  | .eq a b => eq (rebuildTermFuel n a) (rebuildTermFuel n b)
  | .fals => fals
  | .imp a b => imp (rec a) (rec b)
  | .all a => all (rec a)

def formulaDataFuel {A : Type*} (lt eq : TermData → TermData → A) (fals : A)
    (imp : A → A → A) (all : A → A) : ℕ → Formula → A :=
  Nat.rec (fun _ => fals) (fun n rec => formulaDataLayer lt eq fals imp all n rec)

def formulaDataFold {A : Type*} (lt eq : TermData → TermData → A) (fals : A)
    (imp : A → A → A) (all : A → A) (f : FormulaData) : A :=
  formulaDataFuel lt eq fals imp all f.height f.raw

/-- Exact fold fusion; consumers supply only their constructor equations, not an oracle. -/
theorem formulaDataFuel_fusion {A B : Type*} (decode : A → B)
    (lt eq : TermData → TermData → A) (fals : A) (imp : A → A → A) (all : A → A)
    (rlt req : Term → Term → B) (rfals : B) (rimp : B → B → B) (rall : B → B)
    (hlt : ∀ a b, decode (lt a b) = rlt a.raw b.raw)
    (heq : ∀ a b, decode (eq a b) = req a.raw b.raw)
    (hfals : decode fals = rfals)
    (himp : ∀ a b, decode (imp a b) = rimp (decode a) (decode b))
    (hall : ∀ a, decode (all a) = rall (decode a))
    (f : Formula) {n : ℕ} (hn : formulaDepth f ≤ n) :
    decode (formulaDataFuel lt eq fals imp all n f) =
      Formula.rec rlt req rfals (fun _ _ => rimp) (fun _ => rall) f := by
  induction f generalizing n with
  | lt a b =>
    cases n with
    | zero => simp [formulaDepth] at hn
    | succ n =>
      have ha : termDepth a ≤ n := by simp [formulaDepth] at hn ⊢; omega
      have hb : termDepth b ≤ n := by simp [formulaDepth] at hn ⊢; omega
      change decode (lt (rebuildTermFuel n a) (rebuildTermFuel n b)) = _
      rw [hlt, rebuildTermFuel_raw n a ha, rebuildTermFuel_raw n b hb]
  | eq a b =>
    cases n with
    | zero => simp [formulaDepth] at hn
    | succ n =>
      have ha : termDepth a ≤ n := by simp [formulaDepth] at hn ⊢; omega
      have hb : termDepth b ≤ n := by simp [formulaDepth] at hn ⊢; omega
      change decode (eq (rebuildTermFuel n a) (rebuildTermFuel n b)) = _
      rw [heq, rebuildTermFuel_raw n a ha, rebuildTermFuel_raw n b hb]
  | fals =>
    cases n <;> exact hfals
  | imp a b ha hb =>
    cases n with
    | zero => simp [formulaDepth] at hn
    | succ n =>
      have hna : formulaDepth a ≤ n := by simp [formulaDepth] at hn ⊢; omega
      have hnb : formulaDepth b ≤ n := by simp [formulaDepth] at hn ⊢; omega
      change decode (imp (formulaDataFuel lt eq fals imp all n a)
        (formulaDataFuel lt eq fals imp all n b)) = _
      rw [himp, ha hna, hb hnb]
  | all a ha =>
    cases n with
    | zero => simp [formulaDepth] at hn
    | succ n =>
      have hna : formulaDepth a ≤ n := by simp [formulaDepth] at hn ⊢; omega
      change decode (all (formulaDataFuel lt eq fals imp all n a)) = _
      rw [hall, ha hna]

theorem formulaDataFold_fusion {A B : Type*} (decode : A → B)
    (lt eq : TermData → TermData → A) (fals : A) (imp : A → A → A) (all : A → A)
    (rlt req : Term → Term → B) (rfals : B) (rimp : B → B → B) (rall : B → B)
    (hlt : ∀ a b, decode (lt a b) = rlt a.raw b.raw)
    (heq : ∀ a b, decode (eq a b) = req a.raw b.raw)
    (hfals : decode fals = rfals)
    (himp : ∀ a b, decode (imp a b) = rimp (decode a) (decode b))
    (hall : ∀ a, decode (all a) = rall (decode a)) (f : FormulaData) :
    decode (formulaDataFold lt eq fals imp all f) =
      Formula.rec rlt req rfals (fun _ _ => rimp) (fun _ => rall) f.raw :=
  formulaDataFuel_fusion decode lt eq fals imp all rlt req rfals rimp rall
    hlt heq hfals himp hall f.raw f.valid.le

end RealAlgebraicEffective.CompiledSyntax

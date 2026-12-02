import WignerDilation.OperatorProofs.WickLinearForms
import WignerDilation.OperatorProofs.CycleAssignments

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

variable {D I : Type*} {a : Perm D}

theorem sameCycle_of_two_pow {x y : D} (ha : a ^ 2 = 1) (hxy : a.SameCycle x y) :
    y = x ∨ y = a x := by
  obtain ⟨n, rfl⟩ := hxy
  rw [zpow_eq_zpow_emod' n ha]
  have hh : n % (2 : ℤ) = 0 ∨ n % (2 : ℤ) = 1 := by omega
  rcases hh with h | h <;> simp [h]

abbrev PairOrbit (a : Perm D) := Quotient (Perm.SameCycle.setoid a)

abbrev pairOrbit (a : Perm D) (x : D) : PairOrbit a := Quotient.mk _ x

theorem pairOrbit_partner (x : D) : pairOrbit a (a x) = pairOrbit a x :=
  Quotient.sound ((show a.SameCycle x (a x) from ⟨1, by simp⟩).symm)

/-- Select a dart from each pair orbit. -/
noncomputable def pairOrbitRep (q : PairOrbit a) : D := Quotient.out q

theorem pairOrbit_pairOrbitRep (q : PairOrbit a) : pairOrbit a (pairOrbitRep q) = q :=
  Quotient.out_eq q

private noncomputable def pairedDart (p : PairOrbit a × Bool) : D :=
  if p.2 then a (pairOrbitRep p.1) else pairOrbitRep p.1

private theorem pairOrbit_pairedDart (p : PairOrbit a × Bool) :
    pairOrbit a (pairedDart p) = p.1 := by
  rcases p with ⟨q,b⟩
  cases b <;> simp [pairedDart, pairOrbit_partner, pairOrbit_pairOrbitRep]

private theorem pairedDart_bijective (h : IsWickPair a) : Function.Bijective (@pairedDart D a) := by
  constructor
  · rintro ⟨q,b⟩ ⟨r,c⟩ he
    have hr : q = r := by simpa only [pairOrbit_pairedDart] using congrArg (pairOrbit a) he
    subst r
    cases b <;> cases c
    · rfl
    · exact (h.2 _ he.symm).elim
    · exact (h.2 _ he).elim
    · rfl
  · intro x
    let q := pairOrbit a x
    have hsame : a.SameCycle (pairOrbitRep q) x := Quotient.exact (pairOrbit_pairOrbitRep q)
    rcases sameCycle_of_two_pow h.1 hsame with hx | hx
    · exact ⟨(q,false), hx.symm⟩
    · exact ⟨(q,true), hx.symm⟩

/-- Each Wick orbit has exactly the representative dart and its partner. -/
noncomputable def wickDartEquiv (h : IsWickPair a) : (PairOrbit a × Bool) ≃ D :=
  Equiv.ofBijective pairedDart (pairedDart_bijective h)

theorem wickDartEquiv_pairOrbit {h : IsWickPair a} (q : PairOrbit a × Bool) :
    pairOrbit a (wickDartEquiv h q) = q.1 :=
  pairOrbit_pairedDart q

theorem wickDartEquiv_false {h : IsWickPair a} (q : PairOrbit a) :
    wickDartEquiv h (q,false) = pairOrbitRep q := rfl

theorem wickDartEquiv_true {h : IsWickPair a} (q : PairOrbit a) :
    wickDartEquiv h (q,true) = a (pairOrbitRep q) := rfl

open Classical in
/-- All colors of a single Wick pairing contract independently over its genuine pairs. -/
theorem sum_compatible_wick_coefficients [Fintype D] [Fintype I]
    (h : IsWickPair a) (B : D → I → ℂ) :
    (∑ c : D → I, if ∀ x, c (a x) = c x then ∏ e, B e (c e) else 0) =
      ∏ q : PairOrbit a, ∑ i : I, B (pairOrbitRep q) i * B (a (pairOrbitRep q)) i := by
  classical
  rw [Fintype.prod_sum (fun q i ↦ B (pairOrbitRep q) i * B (a (pairOrbitRep q)) i)]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_attach]
  let S : Finset (D → I) := Finset.univ.filter (fun c ↦ ∀ x, c (a x) = c x)
  let E : {c : D → I // c ∈ S} ≃ (PairOrbit a → I) :=
    (Equiv.subtypeEquivRight (by simp [S])).trans (orbitAssignmentEquiv a)
  change (∑ c : {c : D → I // c ∈ S}, ∏ e, B e (c.1 e)) = _
  refine Fintype.sum_equiv E _ _ fun c ↦ ?_
  rw [← (wickDartEquiv h).prod_comp]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro q _
  rw [Fintype.prod_bool]
  have hc : ∀ e, c.1 (a e) = c.1 e := by simpa [S] using (Finset.mem_filter.mp c.2).2
  have hE : E c q = c.1 (pairOrbitRep q) := by
    calc
      _ = E c (pairOrbit a (pairOrbitRep q)) :=
        congrArg (E c) (pairOrbit_pairOrbitRep q).symm
      _ = _ := rfl
  simp [wickDartEquiv, pairedDart, hc, hE, mul_comm]

end WignerDilation.OperatorProofs

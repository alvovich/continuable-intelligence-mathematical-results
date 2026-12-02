import TwoMoveBipartite.WitnessSearch
import TwoMoveBipartite.Skeleton

/-! # Return an actual shortest route of length at most two -/

namespace TwoMoveBipartite

open Finset
open scoped symmDiff

variable {n : ℕ}

def upperWitness (g : ListedGraph n) (R P Q : Mask n) : Option (Mask n) :=
  if P.subsetOf Q then comparableUpper g R P Q
  else if Q.subsetOf P then comparableUpper g R Q P
  else incomparableUpper g R P Q

theorem middleOK_swap {g : ListedGraph n} {R P Q Z : Mask n}
    (h : middleOK g R Q P Z = true) : middleOK g R P Q Z = true := by
  obtain ⟨hu, hq, hp⟩ := (middleOK_correct _ _ _ _ _).mp h
  exact (middleOK_correct _ _ _ _ _).mpr ⟨hu, hp, hq⟩

theorem upperWitness_some {g : ListedGraph n} {R P Q Z : Mask n}
    (h : upperWitness g R P Q = some Z) : middleOK g R P Q Z = true := by
  unfold upperWitness at h
  split at h
  · exact comparableUpper_some h
  · split at h
    · exact middleOK_swap (comparableUpper_some h)
    · exact incomparableUpper_some h

theorem upperWitness_complete {g : ListedGraph n} {R P Q : Mask n}
    (hP : Upper g.toSimpleGraph R.selected P.selected)
    (hQ : Upper g.toSimpleGraph R.selected Q.selected)
    (mid : CommonUpper g.toSimpleGraph R.selected P.selected Q.selected) :
    ∃ Z, upperWitness g R P Q = some Z := by
  by_cases hpq : P.selected ⊆ Q.selected
  · obtain ⟨Z, hz⟩ := comparableUpper_complete hpq hQ mid
    exact ⟨Z, by rw [upperWitness, if_pos ((Mask.subsetOf_correct _ _).mpr hpq), hz]⟩
  · have neg : ¬ P.subsetOf Q = true := fun h => hpq ((Mask.subsetOf_correct _ _).mp h)
    by_cases hqp : Q.selected ⊆ P.selected
    · obtain ⟨Z, hsub, hu, hp, hq⟩ := mid
      have hmid : CommonUpper g.toSimpleGraph R.selected Q.selected P.selected :=
        ⟨Z, by simpa only [union_comm] using hsub, hu, hq, hp⟩
      obtain ⟨Z, hz⟩ := comparableUpper_complete hqp hP hmid
      exact ⟨Z, by rw [upperWitness, if_neg neg,
        if_pos ((Mask.subsetOf_correct _ _).mpr hqp), hz]⟩
    · have neg' : ¬ Q.subsetOf P = true := fun h => hqp ((Mask.subsetOf_correct _ _).mp h)
      obtain ⟨Z, hz⟩ := incomparableUpper_complete hP hQ hpq hqp mid
      exact ⟨Z, by rw [upperWitness, if_neg neg, if_neg neg', hz]⟩

private theorem opposite_middleOK {g : ListedGraph n} {R P Q Z : Mask n}
    (h : middleOK g R.opposite P.opposite Q.opposite Z = true) :
    middleOK g R P Q Z.opposite = true := by
  obtain ⟨up, hp, hq⟩ := (middleOK_correct _ _ _ _ _).mp h
  apply (middleOK_correct _ _ _ _ _).mpr
  simp only [Mask.opposite_selected] at up hp hq ⊢
  refine ⟨?_, ?_, ?_⟩
  · have hu := (upper_outside_iff R.selected (outside Z.selected)).mp
      (by simpa only [outside_outside] using up)
    exact hu
  · have hm := (outside_move_iff (G := g.toSimpleGraph)
      (P := P.selected) (Q := outside Z.selected)).mp (by
        simpa only [outside_outside] using hp)
    exact hm
  · have hm := (outside_move_iff (G := g.toSimpleGraph)
      (P := Q.selected) (Q := outside Z.selected)).mp (by
        simpa only [outside_outside] using hq)
    exact hm

def middleQueries (g : ListedGraph n) (R P Q : Mask n) :
    List (Unit → Option (Mask n)) :=
  [fun _ => intervalWitness g R P Q,
   fun _ => intervalWitness g R Q P,
   fun _ => upperWitness g R P Q,
   fun _ => (upperWitness g R.opposite P.opposite Q.opposite).map Mask.opposite]

/-- Try interval, common upper, and common lower options without holding candidate arrays. -/
def middleWitness (g : ListedGraph n) (R P Q : Mask n) : Option (Mask n) :=
  (middleQueries g R P Q).findSome? fun query => query ()

theorem middleWitness_some {g : ListedGraph n} {R P Q Z : Mask n}
    (h : middleWitness g R P Q = some Z) : middleOK g R P Q Z = true := by
  obtain ⟨query, hm, he⟩ := List.exists_of_findSome?_eq_some h
  simp only [middleQueries, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact intervalWitness_some he
  · exact middleOK_swap (intervalWitness_some he)
  · exact upperWitness_some he
  · obtain ⟨Z', hz', hEq⟩ := Option.map_eq_some_iff.mp he
    rw [← hEq]
    exact opposite_middleOK (upperWitness_some hz')

theorem middleWitness_complete {g : ListedGraph n} {R P Q : Mask n}
    (hG : Bipartition g.toSimpleGraph R.selected)
    (hP : Upper g.toSimpleGraph R.selected P.selected)
    (hQ : Upper g.toSimpleGraph R.selected Q.selected)
    (hne : P.selected ≠ Q.selected) (noEdge : ¬ Move g.toSimpleGraph P.selected Q.selected)
    (within : WithinTwo (Upper g.toSimpleGraph R.selected) g.toSimpleGraph P.selected Q.selected) :
    ∃ Z, middleWitness g R P Q = some Z := by
  apply Option.ne_none_iff_exists'.mp
  intro noneFound
  have hf := List.findSome?_eq_none_iff.mp noneFound
  have noRev : ¬ Move g.toSimpleGraph Q.selected P.selected := fun h => noEdge h.symm
  rcases (upper_two_cases hG hP hQ).mp within with heq | he | hi | hj | hu | hl
  · exact hne heq
  · exact noEdge he
  · obtain ⟨Z, hz⟩ := intervalWitness_complete hP hQ noEdge hi
    have hn := hf (fun _ => intervalWitness g R P Q) (by simp [middleQueries])
    rw [hz] at hn
    cases hn
  · obtain ⟨Z, hz⟩ := intervalWitness_complete hQ hP noRev hj
    have hn := hf (fun _ => intervalWitness g R Q P) (by simp [middleQueries])
    rw [hz] at hn
    cases hn
  · obtain ⟨Z, hz⟩ := upperWitness_complete hP hQ hu
    have hn := hf (fun _ => upperWitness g R P Q) (by simp [middleQueries])
    rw [hz] at hn
    cases hn
  · have h := (common_lower_as_upper (R := R.selected) (P := P.selected) (Q := Q.selected)).mp hl
    have p : Upper g.toSimpleGraph R.opposite.selected P.opposite.selected := by
      simpa only [Mask.opposite_selected] using (upper_outside_iff R.selected P.selected).mpr hP
    have q : Upper g.toSimpleGraph R.opposite.selected Q.opposite.selected := by
      simpa only [Mask.opposite_selected] using (upper_outside_iff R.selected Q.selected).mpr hQ
    have hh : CommonUpper g.toSimpleGraph R.opposite.selected
        P.opposite.selected Q.opposite.selected := by
      simpa only [Mask.opposite_selected] using h
    obtain ⟨Z, hz⟩ := upperWitness_complete p q hh
    have hn := hf (fun _ => (upperWitness g R.opposite P.opposite Q.opposite).map Mask.opposite)
      (by simp [middleQueries])
    rw [hz] at hn
    cases hn

/-- Encoding of a returned original zero-, one-, or two-move route. -/
inductive ShortRoute (n : ℕ) where
  | zero
  | one
  | two (middle : Mask n)
  deriving Repr

def ShortRoute.length : ShortRoute n → ℕ
  | .zero => 0
  | .one => 1
  | .two _ => 2

/-- Test zero and one first, and return a middle state in independent-set coordinates. -/
def listedShortestAtMostTwo (g : ListedGraph n) (R I J : Mask n) : Option (ShortRoute n) :=
  if I.same J then some .zero
  else if (I.flipped J).connected g then some .one
  else
    (middleWitness g R (I.flipped R) (J.flipped R)).map fun Z => .two (Z.flipped R)

end TwoMoveBipartite

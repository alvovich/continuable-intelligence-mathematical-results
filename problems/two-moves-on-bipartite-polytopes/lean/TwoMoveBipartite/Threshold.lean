import TwoMoveBipartite.Decision

namespace TwoMoveBipartite

open scoped symmDiff

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def WithinTwo (valid : Finset V → Prop) (G : SimpleGraph V) (P Q : Finset V) : Prop :=
  P = Q ∨ Move G P Q ∨ ∃ Z, valid Z ∧ Move G P Z ∧ Move G Q Z

def CommonUpper (G : SimpleGraph V) (R P Q : Finset V) : Prop :=
  ∃ Z, P ∪ Q ⊆ Z ∧ Upper G R Z ∧ Move G P Z ∧ Move G Q Z

def IntervalMiddle (G : SimpleGraph V) (R P Q : Finset V) : Prop :=
  ∃ Z, P ⊆ Z ∧ Z ⊆ Q ∧ Upper G R Z ∧ Move G P Z ∧ Move G Q Z

theorem upper_two_cases {R P Q : Finset V} (hG : Bipartition G R)
    (hP : Upper G R P) (hQ : Upper G R Q) :
    WithinTwo (Upper G R) G P Q ↔ P = Q ∨ Move G P Q ∨
      IntervalMiddle G R P Q ∨ IntervalMiddle G R Q P ∨ CommonUpper G R P Q ∨
      ∃ Z, Z ⊆ P ∧ Z ⊆ Q ∧ Upper G R Z ∧ Move G P Z ∧ Move G Q Z := by
  constructor
  · rintro (h | h | ⟨Z, hZ, hPZ, hQZ⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases move_comparable hG hP hZ hPZ with hp | hp <;>
        rcases move_comparable hG hQ hZ hQZ with hq | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨Z, Finset.union_subset hp hq, hZ, hPZ, hQZ⟩))))
      · exact Or.inr (Or.inr (Or.inl ⟨Z, hp, hq, hZ, hPZ, hQZ⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Z, hq, hp, hZ, hQZ, hPZ⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Z, hp, hq, hZ, hPZ, hQZ⟩))))
  · rintro (h | h | ⟨Z, _, _, hv, hp, hq⟩ | ⟨Z, _, _, hv, hq, hp⟩ |
      ⟨Z, _, hv, hp, hq⟩ | ⟨Z, _, _, hv, hp, hq⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    all_goals exact Or.inr (Or.inr ⟨Z, hv, hp, hq⟩)

theorem independent_two_iff_upper_two {R I J : Finset V} (hG : Bipartition G R) :
    WithinTwo (Independent G) G I J ↔ WithinTwo (Upper G R) G (I ∆ R) (J ∆ R) := by
  constructor
  · rintro (rfl | h | ⟨Z, hz, hi, hj⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ((flip_move_iff _ _ _).mpr h))
    · exact Or.inr (Or.inr ⟨Z ∆ R, upper_flip_iff_independent hG |>.mpr hz,
        (flip_move_iff _ _ _).mpr hi, (flip_move_iff _ _ _).mpr hj⟩)
  · rintro (h | h | ⟨Z, hz, hi, hj⟩)
    · exact Or.inl (by simpa only [flip_flip] using congrArg (fun X => X ∆ R) h)
    · exact Or.inr (Or.inl ((flip_move_iff _ _ _).mp h))
    · have hz' : Upper G R ((Z ∆ R) ∆ R) := by simpa only [flip_flip] using hz
      have hi' : Move G (I ∆ R) ((Z ∆ R) ∆ R) := by simpa only [flip_flip] using hi
      have hj' : Move G (J ∆ R) ((Z ∆ R) ∆ R) := by simpa only [flip_flip] using hj
      exact Or.inr (Or.inr ⟨Z ∆ R, (upper_flip_iff_independent hG).mp hz',
        (flip_move_iff _ _ _).mp hi', (flip_move_iff _ _ _).mp hj'⟩)

section Finite

variable [Fintype V]

def outside (S : Finset V) : Finset V := Finset.univ \ S

@[simp] theorem mem_outside {v : V} {S : Finset V} : v ∈ outside S ↔ v ∉ S := by
  simp [outside]

@[simp] theorem outside_outside (S : Finset V) : outside (outside S) = S := by
  ext v
  simp

theorem outside_antitone {P Q : Finset V} (h : P ⊆ Q) : outside Q ⊆ outside P :=
  fun _ hv => mem_outside.mpr (fun hp => mem_outside.mp hv (h hp))

theorem upper_outside_iff (R S : Finset V) :
    Upper G (outside R) (outside S) ↔ Upper G R S := by
  constructor
  · intro h a b he ha
    by_contra hb
    have ht := h ⟨he.1.symm, fun h => mem_outside.mp h he.2.2, mem_outside.mpr he.2.1⟩
      (mem_outside.mpr hb)
    exact mem_outside.mp ht ha
  · intro h a b he ha
    apply mem_outside.mpr
    intro hb
    have hR : a ∈ R := by simpa using he.2.1
    exact mem_outside.mp ha (h ⟨he.1.symm, mem_outside.mp he.2.2, hR⟩ hb)

theorem outside_move_iff (P Q : Finset V) : Move G (outside P) (outside Q) ↔ Move G P Q := by
  have he : outside P ∆ outside Q = P ∆ Q := by
    ext v
    simp only [Finset.mem_symmDiff, mem_outside, not_not]
    tauto
  simp [Move, he]

theorem common_lower_as_upper (R P Q : Finset V) :
    (∃ Z, Z ⊆ P ∧ Z ⊆ Q ∧ Upper G R Z ∧ Move G P Z ∧ Move G Q Z) ↔
      CommonUpper G (outside R) (outside P) (outside Q) := by
  constructor
  · rintro ⟨Z, hp, hq, hv, hm, hn⟩
    exact ⟨outside Z, Finset.union_subset (outside_antitone hp) (outside_antitone hq),
      (upper_outside_iff R Z).mpr hv, (outside_move_iff P Z).mpr hm,
      (outside_move_iff Q Z).mpr hn⟩
  · rintro ⟨Z, hZ, hv, hm, hn⟩
    let Y := outside Z
    have hp : Y ⊆ P := by
      simpa only [outside_outside] using outside_antitone (Finset.subset_union_left.trans hZ)
    have hq : Y ⊆ Q := by
      simpa only [outside_outside] using outside_antitone (Finset.subset_union_right.trans hZ)
    have hv' : Upper G (outside R) (outside Y) := by simpa only [Y, outside_outside] using hv
    have hm' : Move G (outside P) (outside Y) := by simpa only [Y, outside_outside] using hm
    have hn' : Move G (outside Q) (outside Y) := by simpa only [Y, outside_outside] using hn
    exact ⟨Y, hp, hq, (upper_outside_iff R Y).mp hv', (outside_move_iff P Y).mp hm',
      (outside_move_iff Q Y).mp hn'⟩

/-- The same upper-neighbor routine handles the reversed orientation. -/
theorem independent_two_cases {R I J : Finset V} (hG : Bipartition G R)
    (hI : Independent G I) (hJ : Independent G J) :
    WithinTwo (Independent G) G I J ↔
      let P := I ∆ R
      let Q := J ∆ R
      P = Q ∨ Move G P Q ∨ IntervalMiddle G R P Q ∨ IntervalMiddle G R Q P ∨
        CommonUpper G R P Q ∨ CommonUpper G (outside R) (outside P) (outside Q) := by
  dsimp only
  rw [independent_two_iff_upper_two hG, upper_two_cases hG
    ((upper_flip_iff_independent hG).mpr hI) ((upper_flip_iff_independent hG).mpr hJ),
    common_lower_as_upper]

/-- A whole optional component can serve as the common upper neighbor
of comparable endpoints. For incomparable endpoints both anchors are forced. -/
def UpperTest (G : SimpleGraph V) (R P Q : Finset V) : Prop :=
  if P ⊆ Q then
    ∃ a ∈ outside Q, Connected G ((Q \ P) ∪ component G (outside Q) a)
  else if Q ⊆ P then
    ∃ a ∈ outside P, Connected G ((P \ Q) ∪ component G (outside P) a)
  else
    ∃ a ∈ Q \ P, ∃ b ∈ P \ Q,
      let A := Q \ P
      let B := P \ Q
      let H := P ∪ Q
      let X := surviving G R H A B a b (outside H)
      (∀ v ∈ A, Within G (A ∪ X) a v) ∧ (∀ v ∈ B, Within G (B ∪ X) b v)

theorem common_upper_test_iff {R P Q : Finset V}
    (hP : Upper G R P) (hQ : Upper G R Q) :
    CommonUpper G R P Q ↔ UpperTest G R P Q := by
  unfold UpperTest
  by_cases hPQ : P ⊆ Q
  · rw [if_pos hPQ, CommonUpper, Finset.union_eq_right.mpr hPQ]
    exact common_upper_comparable hPQ hQ (fun {_} => mem_outside)
  · rw [if_neg hPQ]
    by_cases hQP : Q ⊆ P
    · rw [if_pos hQP, CommonUpper, Finset.union_eq_left.mpr hQP]
      have he : (∃ Z, P ⊆ Z ∧ Upper G R Z ∧ Move G P Z ∧ Move G Q Z) ↔
          ∃ Z, P ⊆ Z ∧ Upper G R Z ∧ Move G Q Z ∧ Move G P Z := by
        simp only [and_comm]
      rw [he]
      exact common_upper_comparable hQP hP (fun {_} => mem_outside)
    · rw [if_neg hQP]
      obtain ⟨a, haQ, haP⟩ := Finset.not_subset.mp hQP
      obtain ⟨b, hbP, hbQ⟩ := Finset.not_subset.mp hPQ
      have ha : a ∈ Q \ P := Finset.mem_sdiff.mpr ⟨haQ, haP⟩
      have hb : b ∈ P \ Q := Finset.mem_sdiff.mpr ⟨hbP, hbQ⟩
      exact ⟨fun h => ⟨a, ha, b, hb,
        (common_upper_pruning hP hQ ha hb (fun {_} => mem_outside)).mp h⟩,
        fun ⟨_, ha, _, hb, h⟩ =>
          (common_upper_pruning hP hQ ha hb (fun {_} => mem_outside)).mpr h⟩

/-- In the interval case the difference has at most two components.
Choosing one vertex of the nonempty difference specifies the same test. -/
def IntervalTest (G : SimpleGraph V) (P Q : Finset V) : Prop :=
  P ⊆ Q ∧ ∃ a ∈ Q \ P, Connected G ((Q \ P) \ component G (Q \ P) a)

omit [Fintype V] in
theorem interval_test_iff {R P Q : Finset V} (hP : Upper G R P) (hQ : Upper G R Q) :
    Move G P Q ∨ IntervalMiddle G R P Q ↔ Move G P Q ∨ IntervalTest G P Q := by
  constructor
  · rintro (h | ⟨Z, hPZ, hZQ, hv, hp, hq⟩)
    · exact Or.inl h
    have hPQ := hPZ.trans hZQ
    have hn : ¬Q ⊆ P := by
      intro hQP
      exact hp.ne (Finset.Subset.antisymm hPZ (hZQ.trans hQP))
    obtain ⟨a, haQ, haP⟩ := Finset.not_subset.mp hn
    have ha : a ∈ Q \ P := Finset.mem_sdiff.mpr ⟨haQ, haP⟩
    rcases (interval_two hPQ ha hP hQ).mp (Or.inr ⟨Z, hPZ, hZQ, hv, hp, hq⟩)
      with hd | hr
    · exact Or.inl (by simpa only [Move, diff_of_subset hPQ] using hd)
    · exact Or.inr ⟨hPQ, a, ha, hr⟩
  · rintro (h | ⟨hPQ, a, ha, hr⟩)
    · exact Or.inl h
    exact (interval_two hPQ ha hP hQ).mpr (Or.inr hr)

/-- The threshold-two criterion only uses the endpoint data, component
tests and the bounded pruning process. -/
theorem independent_two_test {R I J : Finset V} (hG : Bipartition G R)
    (hI : Independent G I) (hJ : Independent G J) :
    WithinTwo (Independent G) G I J ↔
      let P := I ∆ R
      let Q := J ∆ R
      P = Q ∨ Move G P Q ∨ IntervalTest G P Q ∨ IntervalTest G Q P ∨
        UpperTest G R P Q ∨ UpperTest G (outside R) (outside P) (outside Q) := by
  rw [independent_two_cases hG hI hJ]
  dsimp only
  have hP := (upper_flip_iff_independent hG).mpr hI
  have hQ := (upper_flip_iff_independent hG).mpr hJ
  rw [common_upper_test_iff hP hQ,
    common_upper_test_iff ((upper_outside_iff R _).mpr hP) ((upper_outside_iff R _).mpr hQ)]
  have hp := interval_test_iff hP hQ
  have hq := interval_test_iff hQ hP
  rw [show Move G (J ∆ R) (I ∆ R) ↔ Move G (I ∆ R) (J ∆ R) from ⟨Move.symm, Move.symm⟩]
    at hq
  constructor
  · rintro (h | h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases hp.mp (Or.inr h) with hm | hi
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr (Or.inl hi))
    · rcases hq.mp (Or.inr h) with hm | hi
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rintro (h | h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases hp.mpr (Or.inr h) with hm | hi
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr (Or.inl hi))
    · rcases hq.mpr (Or.inr h) with hm | hi
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

end Finite

end TwoMoveBipartite

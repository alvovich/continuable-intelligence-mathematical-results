import TwoMoveBipartite.ListedRoute

/-! # Exact length, original intermediate state, and geometric shortest route -/

namespace TwoMoveBipartite

open scoped symmDiff

variable {n : ℕ}

section Walk

variable {X : Type*} {K : SimpleGraph X} {x y : X}

private theorem walk_zero_of_eq (h : x = y) :
    ∃ p : K.Walk x y, p.length = 0 ∧ ∀ q : K.Walk x y, p.length ≤ q.length := by
  subst y
  exact ⟨.nil, rfl, fun _ => Nat.zero_le _⟩

private theorem walk_length_pos_of_ne (h : x ≠ y) (p : K.Walk x y) : 1 ≤ p.length := by
  cases p with
  | nil => exact (h rfl).elim
  | cons h p => simp only [SimpleGraph.Walk.length_cons]; omega

private theorem walk_length_two_of_not_adj (h : x ≠ y) (he : ¬ K.Adj x y) (p : K.Walk x y) :
    2 ≤ p.length := by
  cases p with
  | nil => exact (h rfl).elim
  | cons edge q =>
    cases q with
    | nil => exact (he edge).elim
    | cons _ q =>
      simp only [SimpleGraph.Walk.length_cons]
      omega

end Walk

/-- The data in the output are stated directly on independent sets of the original graph. -/
def ShortRoute.realizes (g : ListedGraph n) (I J : Mask n) : ShortRoute n → Prop
  | .zero => I.selected = J.selected
  | .one => Move g.toSimpleGraph I.selected J.selected
  | .two M => Independent g.toSimpleGraph M.selected ∧
      Move g.toSimpleGraph I.selected M.selected ∧ Move g.toSimpleGraph J.selected M.selected

theorem listedShortestAtMostTwo_sound {g : ListedGraph n} {R I J : Mask n} {result : ShortRoute n}
    (hR : Bipartition g.toSimpleGraph R.selected)
    (hi : Independent g.toSimpleGraph I.selected) (hj : Independent g.toSimpleGraph J.selected)
    (run : listedShortestAtMostTwo g R I J = some result) :
    result.realizes g I J ∧
      ∃ p : (polytopeSkeleton g.toSimpleGraph).Walk
        (asVertex g.toSimpleGraph ⟨I.selected, hi⟩) (asVertex g.toSimpleGraph ⟨J.selected, hj⟩),
        p.length = result.length ∧ ∀ q : (polytopeSkeleton g.toSimpleGraph).Walk
          (asVertex g.toSimpleGraph ⟨I.selected, hi⟩) (asVertex g.toSimpleGraph ⟨J.selected, hj⟩),
          p.length ≤ q.length := by
  let G := g.toSimpleGraph
  let VI := asVertex G ⟨I.selected, hi⟩
  let VJ := asVertex G ⟨J.selected, hj⟩
  unfold listedShortestAtMostTwo at run
  split at run
  · rename_i equal
    obtain rfl := Option.some.inj run
    have eq := (Mask.same_correct _ _).mp equal
    refine ⟨eq, ?_⟩
    have h : VI = VJ := congrArg (asVertex G) (Subtype.ext eq)
    exact walk_zero_of_eq h
  · rename_i notEqual
    have hne : VI ≠ VJ := fun e => notEqual ((Mask.same_correct _ _).mpr
      (congrArg Subtype.val (asVertex_injective G e)))
    split at run
    · rename_i adjacent
      obtain rfl := Option.some.inj run
      have h : Move G I.selected J.selected := by
        simpa only [Move, Mask.flipped_selected] using (Mask.connected_correct _ _).mp adjacent
      have edge : (polytopeSkeleton G).Adj VI VJ :=
        (asVertex_adj_iff G ⟨I.selected, hi⟩ ⟨J.selected, hj⟩).mpr h
      exact ⟨h, .cons edge .nil, rfl, fun q => walk_length_pos_of_ne hne q⟩
    · rename_i notAdjacent
      have noEdge : ¬ (polytopeSkeleton G).Adj VI VJ := by
        intro edge
        have h := (asVertex_adj_iff G ⟨I.selected, hi⟩ ⟨J.selected, hj⟩).mp edge
        exact notAdjacent ((Mask.connected_correct _ _).mpr (by
          simpa only [Move, Mask.flipped_selected] using h))
      obtain ⟨Z, hz, rfl⟩ := Option.map_eq_some_iff.mp run
      have good := (middleOK_correct _ _ _ _ _).mp (middleWitness_some hz)
      simp only [Mask.flipped_selected] at good
      have independent : Independent G (Z.flipped R).selected := by
        rw [Mask.flipped_selected, ← upper_flip_iff_independent hR, flip_flip]
        exact good.1
      have h₁ : Move G I.selected (Z.flipped R).selected := by
        rw [Mask.flipped_selected, ← flip_move_iff I.selected (Z.selected ∆ R.selected) R.selected,
          flip_flip]
        exact good.2.1
      have h₂ : Move G J.selected (Z.flipped R).selected := by
        rw [Mask.flipped_selected, ← flip_move_iff J.selected (Z.selected ∆ R.selected) R.selected,
          flip_flip]
        exact good.2.2
      let M : {I : Finset (Fin n) // Independent G I} := ⟨(Z.flipped R).selected, independent⟩
      have e₁ := (asVertex_adj_iff G ⟨I.selected, hi⟩ M).mpr h₁
      have e₂ := (asVertex_adj_iff G ⟨J.selected, hj⟩ M).mpr h₂
      exact ⟨⟨independent, h₁, h₂⟩, .cons e₁ (.cons e₂.symm .nil), rfl,
        fun q => walk_length_two_of_not_adj hne noEdge q⟩

theorem listedShortestAtMostTwo_none_iff {g : ListedGraph n} {R I J : Mask n}
    (hR : Bipartition g.toSimpleGraph R.selected)
    (hi : Independent g.toSimpleGraph I.selected) (hj : Independent g.toSimpleGraph J.selected) :
    listedShortestAtMostTwo g R I J = none ↔
      ¬ ∃ p : (polytopeSkeleton g.toSimpleGraph).Walk
        (asVertex g.toSimpleGraph ⟨I.selected, hi⟩) (asVertex g.toSimpleGraph ⟨J.selected, hj⟩),
        p.length ≤ 2 := by
  let P := I.flipped R
  let Q := J.flipped R
  constructor
  · intro no within
    have w := (polytope_walk_two_iff g.toSimpleGraph).mp within
    unfold listedShortestAtMostTwo at no
    split at no
    · contradiction
    · rename_i neq
      split at no
      · contradiction
      · rename_i nadj
        have hne : P.selected ≠ Q.selected := by
          intro h
          have eq := congrArg (fun S : Finset (Fin n) => S ∆ R.selected) h
          simp only [P, Q, Mask.flipped_selected, flip_flip] at eq
          exact neq ((Mask.same_correct _ _).mpr eq)
        have nedge : ¬ Move g.toSimpleGraph P.selected Q.selected := by
          intro h
          have he := (flip_move_iff I.selected J.selected R.selected).mp (by
            simpa only [P, Q, Mask.flipped_selected] using h)
          exact nadj ((Mask.connected_correct _ _).mpr
            (by simpa only [Move, Mask.flipped_selected] using he))
        have hp : Upper g.toSimpleGraph R.selected P.selected := by
          change Upper g.toSimpleGraph R.selected (I.flipped R).selected
          rw [Mask.flipped_selected, upper_flip_iff_independent hR]
          exact hi
        have hq : Upper g.toSimpleGraph R.selected Q.selected := by
          change Upper g.toSimpleGraph R.selected (J.flipped R).selected
          rw [Mask.flipped_selected, upper_flip_iff_independent hR]
          exact hj
        have options : WithinTwo (Upper g.toSimpleGraph R.selected) g.toSimpleGraph
            P.selected Q.selected := by
          simpa only [P, Q, Mask.flipped_selected] using
            (independent_two_iff_upper_two hR).mp w
        obtain ⟨Z, hz⟩ := middleWitness_complete hR hp hq hne nedge options
        change (middleWitness g R P Q).map (fun Z => ShortRoute.two (Z.flipped R)) = none at no
        rw [hz] at no
        cases no
  · intro no
    cases e : listedShortestAtMostTwo g R I J with
    | none => rfl
    | some res =>
      obtain ⟨_, p, h, _⟩ := listedShortestAtMostTwo_sound hR hi hj e
      have he : res.length ≤ 2 := by cases res <;> simp [ShortRoute.length]
      exact (no ⟨p, h ▸ he⟩).elim

end TwoMoveBipartite

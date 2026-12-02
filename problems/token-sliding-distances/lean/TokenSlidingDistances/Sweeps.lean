import TokenSlidingDistances.HalfGraph
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Rev

namespace TokenSlidingDistances

private def place {n : ℕ} (left : Bool) (x : Fin n) : Vertex n :=
  if left then .inl x else .inr x

private def pos {n : ℕ} : Vertex n → Fin n
  | .inl p => p
  | .inr p => p

private theorem pos_place {n : ℕ} (left : Bool) (x : Fin n) : pos (place left x) = x := by
  cases left <;> rfl

/-- An ordered list of coordinates and a split specify a full half-graph configuration. -/
def orderedState {k n : ℕ} (s : ℕ) (x : Fin k → Fin n) : Finset (Vertex n) :=
  Finset.univ.image (fun i => place (decide (i.val < s)) (x i))

private theorem place_injective {k n : ℕ} {x : Fin k → Fin n} (hx : StrictMono x) (s : ℕ) :
    Function.Injective (fun i => place (decide (i.val < s)) (x i)) := by
  intro i j h
  apply hx.injective
  simpa only [pos_place] using congrArg pos h

theorem orderedState_independent {k n s : ℕ} {x : Fin k → Fin n} (hx : StrictMono x) :
    Independent (halfGraph n) (orderedState s x) := by
  intro v hv w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
  by_cases hi : i.val < s <;> by_cases hj : j.val < s
  · simp [place, hi, hj, halfGraph]
  · have h : x i < x j := hx (show i < j by change i.val < j.val; omega)
    simpa [place, hi, hj, halfGraph, not_le] using h
  · have h : x j < x i := hx (show j < i by change j.val < i.val; omega)
    simpa [place, hi, hj, halfGraph, not_le] using h
  · simp [place, hi, hj, halfGraph]

/-- The boundary token crosses to the left and its coordinate can increase. -/
theorem ordered_up {k n s : ℕ} (hs : s < k) {x y : Fin k → Fin n}
    (hx : StrictMono x) (hy : StrictMono y)
    (hchange : ∀ i : Fin k, i.val ≠ s → x i = y i)
    (hup : x ⟨s, hs⟩ ≤ y ⟨s, hs⟩) :
    Slide (halfGraph n) 1 (orderedState s x) (orderedState (s + 1) y) := by
  let j : Fin k := ⟨s, hs⟩
  let fx : Fin k → Vertex n := fun i => place (decide (i.val < s)) (x i)
  let fy : Fin k → Vertex n := fun i => place (decide (i.val < s + 1)) (y i)
  let F := (Finset.univ.erase j).image fx
  have heq : (Finset.univ.erase j).image fy = F := by
    apply Finset.image_congr
    intro i hi
    have hn : i.val ≠ s := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have he : i.val < s + 1 ↔ i.val < s := by omega
    simp only [fy, fx, he, hchange i hn]
  have expand (f : Fin k → Vertex n) :
      Finset.univ.image f = insert (f j) ((Finset.univ.erase j).image f) := by
    rw [← Finset.image_insert, Finset.insert_erase (Finset.mem_univ j)]
  have fresh (f : Fin k → Vertex n) (hf : Function.Injective f) :
      f j ∉ (Finset.univ.erase j).image f := by
    intro h
    obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hi).1 (hf hij)
  have hX : orderedState s x = insert (fx j) F := expand fx
  have hY : orderedState (s + 1) y = insert (fy j) F :=
    (expand fy).trans (congrArg (insert (fy j)) heq)
  have hlegalX := (legal_insert_iff _ (fresh fx (place_injective hx s))).mp
    (hX ▸ orderedState_independent hx)
  have hlegalY := (legal_insert_iff _ (heq ▸ fresh fy (place_injective hy (s + 1)))).mp
    (hY ▸ orderedState_independent hy)
  refine ⟨F, fx j, fy j, hlegalX.1, ⟨rfl, hlegalX.2, hlegalY.2, ?_⟩, hX, hY⟩
  simpa [fx, fy, j, place, halfGraph] using hup

private theorem one {V : Type} {e : ℕ → V → V → Prop} {w : ℕ} {x y : V} (h : e w x y) :
    Walk e w x y := by
  simpa only [Nat.add_zero] using Walk.cons h (Walk.nil y)

private theorem fixed_up {n k a : ℕ} (ha : a ≤ k) {x : Fin k → Fin n} (hx : StrictMono x) :
    Walk (Slide (halfGraph n)) a (orderedState 0 x) (orderedState a x) := by
  induction a with
  | zero => exact Walk.nil _
  | succ a ih =>
    have h := one (ordered_up (by omega : a < k) hx hx (fun _ _ => rfl) le_rfl)
    simpa only [Nat.succ_eq_add_one] using (ih (by omega)).append h

private def lowerPrefix {n k : ℕ} (x y : Fin k → Fin n) (a : ℕ) (i : Fin k) : Fin n :=
  if i.val < a then min (x i) (y i) else x i

private theorem lowerPrefix_mono {n k : ℕ} {x y : Fin k → Fin n}
    (hx : StrictMono x) (hy : StrictMono y) (a : ℕ) :
    StrictMono (lowerPrefix x y a) := by
  intro i j hij
  have hv : i.val < j.val := hij
  have hxi := hx hij
  have hyi := hy hij
  by_cases hi : i.val < a <;> by_cases hj : j.val < a
  · simp only [lowerPrefix, if_pos hi, if_pos hj, lt_min_iff]
    exact ⟨lt_of_le_of_lt (min_le_left _ _) hxi, lt_of_le_of_lt (min_le_right _ _) hyi⟩
  · simp only [lowerPrefix, if_pos hi, if_neg hj]
    exact lt_of_le_of_lt (min_le_left _ _) hxi
  · omega
  · simpa only [lowerPrefix, if_neg hi, if_neg hj] using hxi

private def decreaseCount {n k : ℕ} (x y : Fin k → Fin n) (a : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < a ∧ y i < x i)).card

private theorem decreaseCount_step {n k a : ℕ} (ha : a < k) (x y : Fin k → Fin n) :
    decreaseCount x y (a + 1) = decreaseCount x y a +
      (if y ⟨a, ha⟩ < x ⟨a, ha⟩ then 1 else 0) := by
  let j : Fin k := ⟨a, ha⟩
  have hj : j.val = a := rfl
  unfold decreaseCount
  split
  · rename_i hd
    have he : Finset.univ.filter (fun i : Fin k => i.val < a + 1 ∧ y i < x i) =
        insert j (Finset.univ.filter (fun i : Fin k => i.val < a ∧ y i < x i)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hi, hx⟩
        by_cases hs : i.val < a
        · exact Or.inr ⟨hs, hx⟩
        · exact Or.inl (Fin.ext (by omega))
      · rintro (rfl | ⟨hi, hx⟩)
        · exact ⟨by omega, hd⟩
        · exact ⟨by omega, hx⟩
    rw [he, Finset.card_insert_of_notMem]
    intro h
    have := (Finset.mem_filter.mp h).2.1
    omega
  · rename_i hd
    change _ = (Finset.univ.filter (fun i : Fin k => i.val < a ∧ y i < x i)).card
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, hx⟩
      refine ⟨?_, hx⟩
      by_contra hn
      have he : i = j := Fin.ext (by omega)
      apply hd
      change y j < x j
      simpa only [he] using hx
    · rintro ⟨hi, hx⟩
      exact ⟨by omega, hx⟩

private theorem decrease_sweep {n k a : ℕ} (ha : a ≤ k) {x y : Fin k → Fin n}
    (hx : StrictMono x) (hy : StrictMono y) :
    Walk (Slide (halfGraph n)) (a + 2 * decreaseCount x y a) (orderedState 0 x)
      (orderedState a (lowerPrefix x y a)) := by
  induction a with
  | zero =>
    have he : lowerPrefix x y 0 = x := by funext i; simp [lowerPrefix]
    rw [he]
    simpa [decreaseCount] using Walk.nil (edge := Slide (halfGraph n)) (orderedState 0 x)
  | succ a ih =>
    have hak : a < k := by omega
    let j : Fin k := ⟨a, hak⟩
    let f := lowerPrefix x y a
    let g := lowerPrefix x y (a + 1)
    have hj : j.val = a := rfl
    have hf := lowerPrefix_mono hx hy a
    have hg := lowerPrefix_mono hx hy (a + 1)
    have hab : ∀ i : Fin k, i.val ≠ a → g i = f i := by
      intro i hi
      have he : i.val < a + 1 ↔ i.val < a := by omega
      simp only [g, f, lowerPrefix, he]
    have hfg : g j ≤ f j := by
      simp only [f, g, lowerPrefix, hj, lt_self_iff_false, if_false, Nat.lt_succ_self, if_true]
      exact min_le_left _ _
    have hbase := ih (by omega : a ≤ k)
    have hcount := decreaseCount_step hak x y
    by_cases hd : y j < x j
    · have p₁ := one (ordered_up hak hf hf (fun _ _ => rfl) le_rfl)
      have p₂ := one ((ordered_up hak hg hf hab hfg).reverse)
      have p₃ := one (ordered_up hak hg hg (fun _ _ => rfl) le_rfl)
      have hp := hbase.append ((p₁.append p₂).append p₃)
      have he : decreaseCount x y (a + 1) = decreaseCount x y a + 1 :=
        hcount.trans (by rw [if_pos hd])
      rwa [he, show a + 1 + 2 * (decreaseCount x y a + 1) =
        a + 2 * decreaseCount x y a + (1 + 1 + 1) by omega]
    · have heq : g = f := by
        funext i
        by_cases hi : i.val = a
        · have he : i = j := Fin.ext hi
          subst i
          simp only [f, g, lowerPrefix, hj, lt_self_iff_false, if_false, Nat.lt_succ_self, if_true]
          exact min_eq_left (le_of_not_gt hd)
        · exact hab i hi
      have p := one (ordered_up hak hf hf (fun _ _ => rfl) le_rfl)
      have hp := hbase.append p
      have he : decreaseCount x y (a + 1) = decreaseCount x y a :=
        hcount.trans (by rw [if_neg hd, Nat.add_zero])
      change Walk _ (a + 1 + 2 * decreaseCount x y (a + 1)) _ (orderedState (a + 1) g)
      rw [heq, he, show a + 1 + 2 * decreaseCount x y a =
        a + 2 * decreaseCount x y a + 1 by omega]
      exact hp

private theorem decreaseCount_add_le {n k : ℕ} (x y : Fin k → Fin n) :
    decreaseCount x y k + decreaseCount y x k ≤ k := by
  let D := (Finset.univ : Finset (Fin k)).filter (fun i => i.val < k ∧ y i < x i)
  let U := (Finset.univ : Finset (Fin k)).filter (fun i => i.val < k ∧ x i < y i)
  have hdis : Disjoint D U := by
    rw [Finset.disjoint_left]
    intro i hd hu
    exact (not_lt_of_ge (Finset.mem_filter.mp hu).2.2.le) (Finset.mem_filter.mp hd).2.2
  have hcard := Finset.card_le_univ (D ∪ U)
  change D.card + U.card ≤ k
  rw [← Finset.card_union_of_disjoint hdis]
  simpa only [Fintype.card_fin] using hcard

private theorem through_zero {n k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k)
    {x y : Fin k → Fin n} (hx : StrictMono x) (hy : StrictMono y) :
    ∃ l ≤ a + b + 4 * k, Walk (Slide (halfGraph n)) l (orderedState a x) (orderedState b y) := by
  have p₁ := (fixed_up ha hx).reverse (Slide.reverse _)
  have p₂ := decrease_sweep le_rfl hx hy
  have p₃ := (decrease_sweep le_rfl hy hx).reverse (Slide.reverse _)
  have p₄ := fixed_up hb hy
  have he : lowerPrefix y x k = lowerPrefix x y k := by
    funext i
    simp [lowerPrefix, i.isLt, min_comm]
  rw [he] at p₃
  have p := ((p₁.append p₂).append p₃).append p₄
  refine ⟨_, ?_, p⟩
  have hcount := decreaseCount_add_le x y
  omega

private def reflectVertex {n : ℕ} : Vertex n → Vertex n
  | .inl p => .inr p.rev
  | .inr p => .inl p.rev

private theorem reflect_involutive {n : ℕ} : Function.Involutive (@reflectVertex n) := by
  rintro (p | p) <;> simp [reflectVertex]

private theorem reflect_adj {n : ℕ} (x y : Vertex n) :
    (halfGraph n).Adj (reflectVertex x) (reflectVertex y) ↔ (halfGraph n).Adj x y := by
  rcases x with p | p <;> rcases y with q | q
  · rfl
  · exact Fin.rev_le_rev
  · exact Fin.rev_le_rev
  · rfl

private def reflect {n : ℕ} (I : Finset (Vertex n)) : Finset (Vertex n) :=
  I.image reflectVertex

private theorem reflect_slide {n w : ℕ} {I J : Finset (Vertex n)}
    (s : Slide (halfGraph n) w I J) : Slide (halfGraph n) w (reflect I) (reflect J) := by
  obtain ⟨F, x, y, hF, ⟨hw, hx, hy, hxy⟩, rfl, rfl⟩ := s
  have hlegal (v : Vertex n) (hv : Legal (halfGraph n) F v) :
      Legal (halfGraph n) (reflect F) (reflectVertex v) := by
    constructor
    · intro h
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h
      exact hv.1 (reflect_involutive.injective he ▸ hz)
    · intro z hz
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
      exact fun h => hv.2 hz' ((reflect_adj _ _).mp h)
  refine ⟨reflect F, reflectVertex x, reflectVertex y, ?_,
    ⟨hw, hlegal x hx, hlegal y hy, (reflect_adj _ _).mpr hxy⟩, ?_, ?_⟩
  · intro z hz w hw
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
    exact fun h => hF hz' hw' ((reflect_adj _ _).mp h)
  · exact Finset.image_insert _ _ _
  · exact Finset.image_insert _ _ _

private def reflectCoords {n k : ℕ} (x : Fin k → Fin n) (i : Fin k) : Fin n :=
  (x i.rev).rev

private theorem reflectCoords_mono {n k : ℕ} {x : Fin k → Fin n} (hx : StrictMono x) :
    StrictMono (reflectCoords x) :=
  fun _ _ h => Fin.rev_lt_rev.mpr (hx (Fin.rev_lt_rev.mpr h))

private theorem reflect_orderedState {n k a : ℕ} (ha : a ≤ k) (x : Fin k → Fin n) :
    reflect (orderedState a x) = orderedState (k - a) (reflectCoords x) := by
  have equiv (i : Fin k) : i.val < a ↔ ¬ i.rev.val < k - a := by
    have hi := i.isLt
    rw [Fin.val_rev]
    omega
  have hf (i : Fin k) :
      reflectVertex (place (decide (i.val < a)) (x i)) =
        place (decide (i.rev.val < k - a)) (reflectCoords x i.rev) := by
    have hi := equiv i
    by_cases hl : i.val < a
    · simp only [place, decide_eq_true_eq, if_pos hl, if_neg (hi.mp hl), reflectVertex,
        reflectCoords, Fin.rev_rev]
    · have hr : i.rev.val < k - a := Classical.not_not.mp (mt hi.mpr hl)
      simp only [place, decide_eq_true_eq, if_neg hl, if_pos hr, reflectVertex,
        reflectCoords, Fin.rev_rev]
  simp only [reflect, orderedState, Finset.image_image]
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.rev, (hf i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.rev, by simpa only [Fin.rev_rev] using hf i.rev⟩

private theorem reflect_twice {n : ℕ} (I : Finset (Vertex n)) :
    reflect (reflect I) = I := by
  simp only [reflect, Finset.image_image]
  have h : reflectVertex ∘ reflectVertex = @id (Vertex n) := funext reflect_involutive
  rw [h, Finset.image_id]

theorem orderedState_diameter {n k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k)
    {x y : Fin k → Fin n} (hx : StrictMono x) (hy : StrictMono y) :
    ∃ l ≤ 5 * k, Walk (Slide (halfGraph n)) l (orderedState a x) (orderedState b y) := by
  by_cases hab : a + b ≤ k
  · obtain ⟨l, hl, p⟩ := through_zero ha hb hx hy
    exact ⟨l, by omega, p⟩
  · obtain ⟨l, hl, p⟩ := through_zero (by omega : k - a ≤ k) (by omega : k - b ≤ k)
      (reflectCoords_mono hx) (reflectCoords_mono hy)
    rw [← reflect_orderedState ha, ← reflect_orderedState hb] at p
    have q := p.map reflect reflect_slide
    rw [reflect_twice, reflect_twice] at q
    exact ⟨l, by omega, q⟩

private theorem side_sorted {n : ℕ} {I : Finset (Vertex n)}
    (hI : Independent (halfGraph n) I) {v w : Vertex n} (hv : v ∈ I) (hw : w ∈ I)
    (h : pos v < pos w) (hleft : isLeft w = true) : isLeft v = true := by
  rcases v with p | p <;> rcases w with q | q
  · rfl
  · cases hleft
  · exact False.elim (hI hv hw (show p ≤ q from h.le))
  · cases hleft

private theorem pos_injOn {n : ℕ} {I : Finset (Vertex n)}
    (hI : Independent (halfGraph n) I) : Set.InjOn pos (I : Set (Vertex n)) := by
  rintro (p | p) hp (q | q) hq he
  · exact congrArg Sum.inl he
  · exact False.elim (hI hp hq (show q ≤ p from he.ge))
  · exact False.elim (hI hp hq (show p ≤ q from he.le))
  · exact congrArg Sum.inr he

theorem exists_orderedState {n k : ℕ} {I : Finset (Vertex n)}
    (hI : Independent (halfGraph n) I) (hcard : I.card = k) :
    ∃ a ≤ k, ∃ x : Fin k → Fin n, StrictMono x ∧ orderedState a x = I := by
  let P := I.image pos
  have hP : P.card = k := (Finset.card_image_of_injOn (pos_injOn hI)).trans hcard
  let x : Fin k ↪o Fin n := P.orderEmbOfFin hP
  have hx : ∀ i : Fin k, ∃ v ∈ I, pos v = x i := fun i =>
    Finset.mem_image.mp (P.orderEmbOfFin_mem hP i)
  choose v hv hpos using hx
  let L := (Finset.univ : Finset (Fin k)).filter (fun i => isLeft (v i) = true)
  let a := L.card
  have ha : a ≤ k := by simpa only [Fintype.card_fin] using Finset.card_le_univ L
  have hprefix (i : Fin k) : isLeft (v i) = true ↔ i.val < a := by
    have hclosed (j : Fin k) (hj : j < i) (hi : i ∈ L) : j ∈ L := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, side_sorted hI (hv j) (hv i)
        (by simpa only [hpos] using x.strictMono hj) (Finset.mem_filter.mp hi).2⟩
    have hinit (m : ℕ) (hm : m ≤ k) :
        ((Finset.univ : Finset (Fin k)).filter (fun j => j.val < m)).card = m := by
      let e : Fin m ↪ Fin k :=
        ⟨fun j => ⟨j.val, j.isLt.trans_le hm⟩,
          fun _ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)⟩
      have he : (Finset.univ.filter (fun j : Fin k => j.val < m)) = Finset.univ.map e := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hj
          exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
        · rintro ⟨l, he⟩
          exact (congrArg Fin.val he) ▸ l.isLt
      rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    constructor
    · intro hi
      have hiL : i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hsub : (Finset.univ.filter (fun j : Fin k => j.val < i.val + 1)) ⊆ L := by
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        by_cases he : j = i
        · exact he ▸ hiL
        · apply hclosed j _ hiL
          have hn : j.val ≠ i.val := fun h => he (Fin.ext h)
          change j.val < i.val
          omega
      have hbound := Finset.card_le_card hsub
      rw [hinit _ i.isLt] at hbound
      exact hbound
    · intro hi
      by_contra hnot
      have hsub : L ⊆ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hlt
        have hne : j.val ≠ i.val := by
          intro he
          exact hnot ((Fin.ext he : j = i) ▸ (Finset.mem_filter.mp hj).2)
        have hji : i < j := by change i.val < j.val; omega
        exact hnot (Finset.mem_filter.mp
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, side_sorted hI (hv i) (hv j)
            (by simpa only [hpos] using x.strictMono hji) (Finset.mem_filter.mp hj).2⟩ :
            i ∈ L)).2
      have hbound := Finset.card_le_card hsub
      rw [hinit _ i.isLt.le] at hbound
      exact (not_le_of_gt hi) hbound
  have hplace (i : Fin k) : place (decide (i.val < a)) (x i) = v i := by
    have he := hpos i
    have hs := hprefix i
    rcases hv' : v i with p | p
    · have hi := hs.mp (by rw [hv']; rfl)
      simp only [place, decide_eq_true_eq, if_pos hi]
      exact congrArg Sum.inl (he.symm.trans (congrArg pos hv'))
    · have hi : ¬ i.val < a := fun h => by
        have hbad := hs.mpr h
        rw [hv'] at hbad
        cases hbad
      simp only [place, decide_eq_true_eq, if_neg hi]
      exact congrArg Sum.inr (he.symm.trans (congrArg pos hv'))
  refine ⟨a, ha, x, x.strictMono, ?_⟩
  unfold orderedState
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact hplace i ▸ hv i
  · rw [Finset.card_image_of_injective _ (place_injective x.strictMono _),
      Finset.card_univ, Fintype.card_fin, hcard]

/-- Any two independent sets of size `k` in a half-graph are joined by at most `5*k` slides. -/
theorem halfGraph_diameter {n k : ℕ} {I J : Finset (Vertex n)}
    (hI : Independent (halfGraph n) I) (hJ : Independent (halfGraph n) J)
    (hcardI : I.card = k) (hcardJ : J.card = k) :
    ∃ l ≤ 5 * k, Walk (Slide (halfGraph n)) l I J := by
  obtain ⟨a, ha, x, hx, rfl⟩ := exists_orderedState hI hcardI
  obtain ⟨b, hb, y, hy, rfl⟩ := exists_orderedState hJ hcardJ
  exact orderedState_diameter ha hb hx hy

end TokenSlidingDistances

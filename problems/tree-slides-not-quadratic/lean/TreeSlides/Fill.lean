import TreeSlides.Basic

/-!
# The static data: values, needs and the filling order

In the filling order every child gets one unit first; after that the remaining capacities are filled
child by child in the order of the labels.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace TreeSlides

open Classical

namespace RT

variable {V : Type}

def tau (B : ℕ) : RT V → ℕ
  | node _ L =>
    if (∀ c : {x // x ∈ L}, tau B c.1 ≤ B) ∧
        (∀ c c' : {x // x ∈ L}, c.1.root ≠ c'.1.root → tau B c.1 + tau B c'.1 ≤ B)
      then 1 + lmax (L.attach.map fun c => tau B c.1) else 0
termination_by t => sizeOf t
decreasing_by
  all_goals
    have h : ∀ x : {x // x ∈ L}, sizeOf x.1 < sizeOf L := fun x => List.sizeOf_lt_of_mem x.2
    simp only [node.sizeOf_spec]
    exact Nat.lt_of_lt_of_le (h _) (by omega)

theorem tau_node (B : ℕ) (v : V) (L : List (RT V)) :
    tau B (node v L) = if Fits B L (tau B) then 1 + lmax (L.map (tau B)) else 0 := by
  have h : ((∀ c : {x // x ∈ L}, tau B c.1 ≤ B) ∧
      (∀ c c' : {x // x ∈ L}, c.1.root ≠ c'.1.root → tau B c.1 + tau B c'.1 ≤ B)) ↔
      Fits B L (tau B) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun c hc => h1 ⟨c, hc⟩, fun c hc c' hc' hr => h2 ⟨c, hc⟩ ⟨c', hc'⟩ hr⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun c => h1 c.1 c.2, fun c c' hr => h2 c.1 c.2 c'.1 c'.2 hr⟩
  rw [tau]
  simp only [h]
  rw [show (L.attach.map fun c => tau B c.1) = L.map (tau B) from by simp]

def le (B : ℕ) [LinearOrder V] (c c' : RT V) : Prop :=
  tau B c' < tau B c ∨ (tau B c = tau B c' ∧ c.root ≤ c'.root)

instance le_total' (B : ℕ) [LinearOrder V] : Std.Total (le (V := V) B) := ⟨by
  intro a b
  unfold le
  rcases lt_trichotomy (tau B a) (tau B b) with h | h | h
  · exact Or.inr (Or.inl h)
  · rcases le_total a.root b.root with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inl (Or.inl h)⟩

instance le_trans' (B : ℕ) [LinearOrder V] : IsTrans (RT V) (le B) := ⟨by
  intro a b c h1 h2
  unfold le at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨h1.trans h2, h1'.trans h2'⟩⟩

theorem le_tau {B : ℕ} [LinearOrder V] {c c' : RT V} (h : le B c c') : tau B c' ≤ tau B c := by
  rcases h with h | h
  · exact h.le
  · exact h.1.ge

variable [LinearOrder V] (B : ℕ)

/-- the children in the filling order -/
def sl (L : List (RT V)) : List (RT V) := L.insertionSort (le B)

theorem sl_perm (L : List (RT V)) : (sl B L).Perm L := List.perm_insertionSort _ _

theorem mem_sl {L : List (RT V)} {c : RT V} : c ∈ sl B L ↔ c ∈ L := (sl_perm B L).mem_iff

theorem sl_length (L : List (RT V)) : (sl B L).length = L.length := (sl_perm B L).length_eq

theorem sl_nodup {L : List (RT V)} (h : L.Nodup) : (sl B L).Nodup := (sl_perm B L).nodup_iff.2 h

theorem sl_sorted (L : List (RT V)) : (sl B L).Pairwise (le B) := List.pairwise_insertionSort _ _

/-- distinct labels of a list of trees -/
def Inj (L : List (RT V)) : Prop := ∀ c ∈ L, ∀ c' ∈ L, c.root = c'.root → c = c'

theorem sl_congr {L L' : List (RT V)} (hi : Inj L) (h : L.Perm L') : sl B L = sl B L' := by
  apply List.Perm.eq_of_pairwise (le := le B) _ (sl_sorted B L) (sl_sorted B L')
    (((sl_perm B L).trans h).trans (sl_perm B L').symm)
  intro a b ha hb h1 h2
  have ha' := (mem_sl B).1 ha
  have hb' := h.mem_iff.2 ((mem_sl B).1 hb)
  refine hi a ha' b hb' ?_
  unfold le at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · omega
  · omega
  · omega
  · exact le_antisymm h1.2 h2.2

/-- the uncovered children fit -/
def adm (L : List (RT V)) (g : RT V → ℕ) : Prop := Fits B L (fun c => if g c = 0 then tau B c else 0)

variable {B}

omit [LinearOrder V] in
theorem adm.mono {L : List (RT V)} {g g' : RT V → ℕ} (h : adm B L g) (hg : ∀ c ∈ L, g c ≤ g' c) :
    adm B L g' := by
  refine Fits.mono h ?_
  intro c hc
  have := hg c hc
  by_cases h0 : g' c = 0
  · rw [if_pos h0, if_pos (by omega)]
  · rw [if_neg h0]; exact Nat.zero_le _

omit [LinearOrder V] in
theorem adm_zero_iff {L : List (RT V)} : adm B L (fun _ => 0) ↔ Fits B L (tau B) := by
  simp [adm]

variable (B)

/-- how often a child is among the first `j` -/
def tops (L : List (RT V)) (j : ℕ) (c : RT V) : ℕ := ((sl B L).take j).count c

theorem exists_tops (L : List (RT V)) : ∃ j, adm B L (tops B L j) := by
  refine ⟨L.length, ?_⟩
  have h : ∀ c ∈ L, tops B L L.length c ≠ 0 := by
    intro c hc
    unfold tops
    rw [List.take_of_length_le (sl_length B L).le]
    exact (List.count_pos_iff.2 ((mem_sl B).2 hc)).ne'
  constructor
  · intro c hc; beta_reduce; rw [if_neg (h c hc)]; exact Nat.zero_le _
  · intro c hc c' hc' _; beta_reduce; rw [if_neg (h c hc), if_neg (h c' hc')]; exact Nat.zero_le _

/-- number of children that have to be covered -/
def dd (L : List (RT V)) : ℕ := Nat.find (exists_tops B L)

theorem dd_le_length (L : List (RT V)) : dd B L ≤ L.length := by
  refine Nat.find_min' _ ?_
  have h : ∀ c ∈ L, tops B L L.length c ≠ 0 := by
    intro c hc
    unfold tops
    rw [List.take_of_length_le (sl_length B L).le]
    exact (List.count_pos_iff.2 ((mem_sl B).2 hc)).ne'
  constructor
  · intro c hc; beta_reduce; rw [if_neg (h c hc)]; exact Nat.zero_le _
  · intro c hc c' hc' _; beta_reduce; rw [if_neg (h c hc), if_neg (h c' hc')]; exact Nat.zero_le _

/-- least number of tokens -/
def need : RT V → ℕ
  | node _ L => (L.map need).sum + dd B L

theorem need_node (v : V) (L : List (RT V)) : need B (node v L) = (L.map (need B)).sum + dd B L := by
  rw [need]

theorem need_lt_size (t : RT V) : need B t < size t := by
  induction t using ind with
  | h v L ih =>
    rw [need_node, size_node]
    have h1 := dd_le_length B L
    have h2 : (L.map (need B)).sum + L.length ≤ (L.map size).sum := by
      clear h1
      induction L with
      | nil => simp
      | cons c L ihL =>
        have h3 := ih c (by simp)
        have h4 := ihL (fun c hc => ih c (by simp [hc]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    omega

def cap (c : RT V) : ℕ := size c - need B c

theorem cap_pos (c : RT V) : 1 ≤ cap B c := by
  have := need_lt_size B c
  unfold cap; omega

def rle (c c' : RT V) : Prop := c.root ≤ c'.root

instance rle_total : Std.Total (rle (V := V)) := ⟨fun a b => le_total a.root b.root⟩

instance rle_trans : IsTrans (RT V) rle := ⟨fun _ _ _ h1 h2 => le_trans (α := V) h1 h2⟩

/-- the children in the order of the labels -/
def ol (L : List (RT V)) : List (RT V) := L.insertionSort rle

theorem ol_perm (L : List (RT V)) : (ol L).Perm L := List.perm_insertionSort _ _

theorem mem_ol {L : List (RT V)} {c : RT V} : c ∈ ol L ↔ c ∈ L := (ol_perm L).mem_iff

theorem ol_sorted (L : List (RT V)) : (ol L).Pairwise rle := List.pairwise_insertionSort _ _

theorem ol_nodup {L : List (RT V)} (h : L.Nodup) : (ol L).Nodup := (ol_perm L).nodup_iff.2 h

theorem ol_congr {L L' : List (RT V)} (hi : Inj L) (h : L.Perm L') : ol L = ol L' := by
  apply List.Perm.eq_of_pairwise (le := rle) _ (ol_sorted L) (ol_sorted L')
    (((ol_perm L).trans h).trans (ol_perm L').symm)
  intro a b ha hb h1 h2
  exact hi a (mem_ol.1 ha) b (h.mem_iff.2 (mem_ol.1 hb)) (le_antisymm (α := V) h1 h2)

/-- the filling order with repetitions -/
def seq (L : List (RT V)) : List (RT V) :=
  sl B L ++ (ol L).flatMap (fun c => List.replicate (cap B c - 1) c)

/-- the vector after `j` steps of the filling -/
def gs (L : List (RT V)) (j : ℕ) (c : RT V) : ℕ := ((seq B L).take j).count c

theorem gs_zero (L : List (RT V)) (c : RT V) : gs B L 0 c = 0 := by simp [gs]

theorem gs_mono (L : List (RT V)) {i j : ℕ} (h : i ≤ j) (c : RT V) : gs B L i c ≤ gs B L j c := by
  unfold gs
  exact List.Sublist.count_le _ (List.IsPrefix.sublist (List.take_prefix_take_left h))

theorem mem_seq {L : List (RT V)} {c : RT V} (h : c ∈ seq B L) : c ∈ L := by
  unfold seq at h
  rcases List.mem_append.1 h with h | h
  · exact (mem_sl B).1 h
  · obtain ⟨x, hx, hc⟩ := List.mem_flatMap.1 h
    rw [List.eq_of_mem_replicate hc]
    exact mem_ol.1 hx

theorem seq_length (L : List (RT V)) : (seq B L).length = (L.map (cap B)).sum := by
  unfold seq
  rw [List.length_append, List.length_flatMap, sl_length,
    ((ol_perm L).map fun c => (List.replicate (cap B c - 1) c).length).sum_eq]
  induction L with
  | nil => simp
  | cons c l ih =>
    have := cap_pos B c
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.length_replicate] at ih ⊢
    omega

omit [LinearOrder V] in
theorem sum_count {L : List (RT V)} (hL : L.Nodup) (l : List (RT V)) (hl : ∀ x ∈ l, x ∈ L) :
    (L.map (fun c => l.count c)).sum = l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 : (L.map (fun c => (x :: l).count c)).sum =
        (L.map (fun c => l.count c)).sum + (L.map (fun c => if x = c then 1 else 0)).sum := by
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro c _
      rw [List.count_cons]
      simp
    have h2 : (L.map (fun c => if x = c then 1 else 0)).sum = L.count x := by
      clear ih h1 hl hL
      induction L with
      | nil => simp
      | cons y L ih =>
        rw [List.map_cons, List.sum_cons, ih, List.count_cons, add_comm]
        by_cases hxy : x = y
        · simp [hxy]
        · simp [hxy, Ne.symm hxy]
    rw [h1, h2, ih (fun y hy => hl y (by simp [hy])),
      List.count_eq_one_of_mem hL (hl x (by simp)), List.length_cons]

theorem gs_sum {L : List (RT V)} (hL : L.Nodup) {j : ℕ} (hj : j ≤ (L.map (cap B)).sum) :
    (L.map (gs B L j)).sum = j := by
  have := sum_count hL ((seq B L).take j) (fun x hx => mem_seq B (List.mem_of_mem_take hx))
  rw [List.length_take, seq_length, min_eq_left hj] at this
  exact this

theorem gs_le_cap {L : List (RT V)} (hL : L.Nodup) (j : ℕ) (c : RT V) : gs B L j c ≤ cap B c := by
  have h1 : gs B L j c ≤ (seq B L).count c :=
    List.Sublist.count_le _ (List.take_sublist _ _)
  have h2 : ∀ l : List (RT V), l.Nodup →
      (l.flatMap (fun x => List.replicate (cap B x - 1) x)).count c ≤ cap B c - 1 ∧
      (c ∉ l → (l.flatMap (fun x => List.replicate (cap B x - 1) x)).count c = 0) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x l ih =>
      intro hn
      rw [List.nodup_cons] at hn
      obtain ⟨i1, i2⟩ := ih hn.2
      rw [List.flatMap_cons, List.count_append, List.count_replicate]
      by_cases hx : x = c
      · subst hx
        simp [i2 hn.1]
      · constructor
        · simpa [hx] using i1
        · intro hc
          simp only [List.mem_cons, not_or] at hc
          simp [hx, i2 hc.2]
  have h3 : (sl B L).count c ≤ 1 := List.nodup_iff_count_le_one.1 (sl_nodup B hL) c
  have h4 := (h2 _ (ol_nodup hL)).1
  have h5 := cap_pos B c
  unfold seq at h1
  rw [List.count_append] at h1
  omega

def inc (g : RT V → ℕ) (A : RT V) : RT V → ℕ := fun c => if c = A then g c + 1 else g c

def dec (g : RT V → ℕ) (A : RT V) : RT V → ℕ := fun c => if c = A then g c - 1 else g c

theorem gs_succ {L : List (RT V)} {j : ℕ} (hj : j < (L.map (cap B)).sum) :
    ∃ A ∈ L, gs B L (j + 1) = inc (gs B L j) A := by
  rw [← seq_length] at hj
  refine ⟨(seq B L)[j], mem_seq B (List.getElem_mem hj), ?_⟩
  funext c
  unfold gs inc
  rw [← List.take_append_getElem hj, List.count_append, List.count_singleton]
  by_cases h : c = (seq B L)[j]
  · simp [h]
  · simp [h, Ne.symm h]

theorem gs_eq_tops {L : List (RT V)} {j : ℕ} (hj : j ≤ L.length) (c : RT V) :
    gs B L j c = tops B L j c := by
  unfold gs tops seq
  rw [List.take_append_of_le_length (by rw [sl_length]; exact hj)]

theorem adm_gs_iff {L : List (RT V)} {j : ℕ} : adm B L (gs B L j) ↔ dd B L ≤ j := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    refine Nat.find_min (exists_tops B L) hlt ?_
    refine h.mono fun c _ => ?_
    rw [gs_eq_tops B (by have := dd_le_length B L; omega)]
  · intro h
    have h0 : adm B L (tops B L (dd B L)) := Nat.find_spec (exists_tops B L)
    refine h0.mono fun c _ => ?_
    rw [← gs_eq_tops B (dd_le_length B L)]
    exact gs_mono B L h c

theorem dd_eq_zero_iff {L : List (RT V)} : dd B L = 0 ↔ Fits B L (tau B) := by
  rw [← adm_zero_iff, ← Nat.le_zero, ← adm_gs_iff]
  have : gs B L 0 = fun _ => 0 := by funext c; exact gs_zero B L c
  rw [this]

omit [LinearOrder V] in
theorem exists_zero {L l : List (RT V)} (hL : L.Nodup) (hl : l.Nodup) (hs : ∀ x ∈ l, x ∈ L)
    {g : RT V → ℕ} (h : (L.map g).sum < l.length) : ∃ x ∈ l, g x = 0 := by
  by_contra hc
  push Not at hc
  rw [← List.sum_toFinset g hL, ← List.toFinset_card_of_nodup hl] at h
  have h1 : l.toFinset.card ≤ ∑ x ∈ l.toFinset, g x := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun x hx => Nat.one_le_iff_ne_zero.2 (hc x (List.mem_toFinset.1 hx))
  have h2 : ∑ x ∈ l.toFinset, g x ≤ ∑ x ∈ L.toFinset, g x :=
    Finset.sum_le_sum_of_subset fun x hx =>
      List.mem_toFinset.2 (hs x (List.mem_toFinset.1 hx))
  exact absurd (lt_of_lt_of_le h (h1.trans h2)) (lt_irrefl _)

theorem tops_dom {L : List (RT V)} {j : ℕ} {c c' : RT V} (hc : c ∈ (sl B L).take j) (hc' : c' ∈ L)
    (hn : c' ∉ (sl B L).take j) : tau B c' ≤ tau B c := by
  have h1 := sl_sorted B L
  have h2 : c' ∈ (sl B L).drop j := by
    have := (mem_sl B).2 hc'
    rw [← List.take_append_drop j (sl B L)] at this
    rcases List.mem_append.1 this with h | h
    · exact absurd h hn
    · exact h
  rw [← List.take_append_drop j (sl B L), List.pairwise_append] at h1
  exact le_tau (h1.2.2 c hc c' h2)

/-- An admissible vector has at least `dd` units. -/
theorem dd_le_sum {L : List (RT V)} (hL : L.Nodup) (hi : Inj L) {g : RT V → ℕ} (hg : adm B L g) :
    dd B L ≤ (L.map g).sum := by
  refine Nat.find_min' _ ?_
  set s := (L.map g).sum with hs
  have hz : ∀ c, tops B L s c = 0 → c ∉ (sl B L).take s := fun c h =>
    List.count_eq_zero.1 h
  have hlen : ∀ c ∈ L, c ∉ (sl B L).take s → ((sl B L).take s).length = s := by
    intro c hc hn
    rw [List.length_take, min_eq_left]
    by_contra hlt
    push Not at hlt
    rw [List.take_of_length_le hlt.le, mem_sl] at hn
    exact hn hc
  have hnd : ((sl B L).take s).Nodup := (sl_nodup B hL).sublist (List.take_sublist _ _)
  have hsub : ∀ x ∈ (sl B L).take s, x ∈ L := fun x hx => (mem_sl B).1 (List.mem_of_mem_take hx)
  have h1 : ∀ c ∈ L, tops B L s c = 0 → tau B c ≤ B := by
    intro c hc h0
    have hn := hz c h0
    obtain ⟨x, hx, hx0⟩ := exists_zero (l := c :: (sl B L).take s) (g := g) hL
      (List.nodup_cons.2 ⟨hn, hnd⟩)
      (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hc
        · exact hsub x hx)
      (by rw [List.length_cons, hlen c hc hn]; omega)
    have hxL : x ∈ L := by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hc
      · exact hsub x hx
    have hB : tau B x ≤ B := by simpa [hx0] using hg.1 x hxL
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hB
    · exact (tops_dom B hx hc hn).trans hB
  have h2 : ∀ c ∈ L, ∀ c' ∈ L, c.root ≠ c'.root → tops B L s c = 0 → tops B L s c' = 0 →
      tau B c + tau B c' ≤ B := by
    intro c hc c' hc' hne h0 h0'
    have hn := hz c h0
    have hn' := hz c' h0'
    have hcc : c ≠ c' := fun e => hne (by rw [e])
    set l := c :: c' :: (sl B L).take s with hl
    have hlnd : l.Nodup := by
      rw [hl, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, hn', hnd⟩
      simp only [List.mem_cons, not_or]
      exact ⟨hcc, hn⟩
    have hlL : ∀ x ∈ l, x ∈ L := by
      intro x hx
      rw [hl, List.mem_cons, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact hc
      · exact hc'
      · exact hsub x hx
    have hll : l.length = s + 2 := by
      rw [hl, List.length_cons, List.length_cons, hlen c hc hn]
    obtain ⟨x, hx, hx0⟩ := exists_zero (l := l) (g := g) hL hlnd hlL (by omega)
    obtain ⟨y, hy, hy0⟩ := exists_zero (l := l.erase x) (g := g) hL (hlnd.erase x)
      (fun y hy => hlL y (List.mem_of_mem_erase hy))
      (by rw [List.length_erase_of_mem hx, hll]; omega)
    have hxy : y ≠ x := fun e => (hlnd.mem_erase_iff.1 hy).1 e
    have hyl : y ∈ l := List.mem_of_mem_erase hy
    have hB : tau B x + tau B y ≤ B := by
      have := hg.2 x (hlL x hx) y (hlL y hyl) (fun e => hxy (hi x (hlL x hx) y (hlL y hyl) e).symm)
      simpa [hx0, hy0] using this
    rw [hl, List.mem_cons, List.mem_cons] at hx hyl
    have hd : ∀ z ∈ (sl B L).take s, tau B c ≤ tau B z ∧ tau B c' ≤ tau B z := fun z hz =>
      ⟨tops_dom B hz hc hn, tops_dom B hz hc' hn'⟩
    rcases hx with rfl | rfl | hx <;> rcases hyl with rfl | rfl | hy'
    · exact absurd rfl hxy
    · exact hB
    · have := hd y hy'; omega
    · omega
    · exact absurd rfl hxy
    · have := hd y hy'; omega
    · have := hd x hx; omega
    · have := hd x hx; omega
    · have := hd x hx; have := hd y hy'; omega
  constructor
  · intro c hc
    beta_reduce
    by_cases h : tops B L s c = 0
    · rw [if_pos h]; exact h1 c hc h
    · rw [if_neg h]; exact Nat.zero_le _
  · intro c hc c' hc' hne
    beta_reduce
    by_cases h : tops B L s c = 0 <;> by_cases h' : tops B L s c' = 0
    · rw [if_pos h, if_pos h']; exact h2 c hc c' hc' hne h h'
    · rw [if_pos h, if_neg h']; simpa using h1 c hc h
    · rw [if_neg h, if_pos h']; simpa using h1 c' hc' h'
    · rw [if_neg h, if_neg h']; exact Nat.zero_le _

/-- some slide of the root is possible -/
def Free (L : List (RT V)) (g : RT V → ℕ) : Prop := adm B L g ∨ ∃ c ∈ L, adm B L (inc g c)

omit [LinearOrder V] in
theorem first_zero {g : RT V → ℕ} : ∀ l : List (RT V), (∃ x ∈ l, g x = 0) →
    ∃ a A b, l = a ++ A :: b ∧ g A = 0 ∧ ∀ x ∈ a, g x ≠ 0
  | [], h => by simp at h
  | y :: l, h => by
    by_cases hy : g y = 0
    · exact ⟨[], y, l, rfl, hy, by simp⟩
    · obtain ⟨x, hx, hx0⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hx0 hy
      · obtain ⟨a, A, b, h1, h2, h3⟩ := first_zero l ⟨x, hx, hx0⟩
        refine ⟨y :: a, A, b, by rw [h1]; rfl, h2, ?_⟩
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hy
        · exact h3 z hz

omit [LinearOrder V] in
theorem sum_lt_of_le {L : List (RT V)} {f g : RT V → ℕ} (h : ∀ c ∈ L, f c ≤ g c) {A : RT V}
    (hA : A ∈ L) (hlt : f A < g A) : (L.map f).sum < (L.map g).sum :=
  List.sum_lt_sum _ _ (fun c hc => h c hc) ⟨A, hA, hlt⟩

/-- Exchange: a free vector `g` with sum `j` other than the filling vector `gs B L j` is below it at
some child `A` and above it at some child `C`, and one more unit at `A` keeps it admissible. -/
theorem exchange {L : List (RT V)} (hL : L.Nodup) (hi : Inj L) {g : RT V → ℕ} (hf : Free B L g)
    {j : ℕ} (hj : j ≤ (L.map (cap B)).sum) (hs : (L.map g).sum = j)
    (hne : ∃ c ∈ L, g c ≠ gs B L j c) :
    ∃ A ∈ L, ∃ C ∈ L, g A < gs B L j A ∧ gs B L j C < g C ∧ adm B L (inc g A) := by
  have hgs := gs_sum B hL hj
  obtain ⟨c, hc, hcne⟩ := hne
  have hA : ∃ A ∈ L, g A < gs B L j A := by
    by_contra hno
    push Not at hno
    have := sum_lt_of_le (f := gs B L j) (g := g) hno hc (lt_of_le_of_ne (hno c hc) (Ne.symm hcne))
    omega
  have hC : ∃ C ∈ L, gs B L j C < g C := by
    by_contra hno
    push Not at hno
    have := sum_lt_of_le (f := g) (g := gs B L j) hno hc (lt_of_le_of_ne (hno c hc) hcne)
    omega
  obtain ⟨C, hCL, hC⟩ := hC
  suffices h : ∃ A ∈ L, g A < gs B L j A ∧ adm B L (inc g A) by
    obtain ⟨A, hAL, h1, h2⟩ := h
    exact ⟨A, hAL, C, hCL, h1, hC, h2⟩
  obtain ⟨A₁, hA₁L, hA₁⟩ := hA
  have hincle : ∀ A, ∀ c ∈ L, g c ≤ inc g A c := by
    intro A c _
    unfold inc; split <;> omega
  by_cases ha : adm B L g
  · exact ⟨A₁, hA₁L, hA₁, ha.mono (hincle A₁)⟩
  obtain ⟨c₀, hc₀, hadm⟩ : ∃ c ∈ L, adm B L (inc g c) := hf.resolve_left ha
  have hg0 : g c₀ = 0 := by
    by_contra h0
    apply ha
    refine Fits.mono hadm fun x _ => ?_
    unfold inc
    by_cases hx : x = c₀
    · subst hx; simp [h0]
    · simp [hx]
  obtain ⟨a, A, b, hsl, hA0, hab⟩ := first_zero (g := g) (sl B L) ⟨c₀, (mem_sl B).2 hc₀, hg0⟩
  have hAL : A ∈ L := (mem_sl B).1 (by rw [hsl]; simp)
  refine ⟨A, hAL, ?_, ?_⟩
  · by_contra hge
    have hgA : gs B L j A = 0 := by omega
    have hjl : j ≤ a.length := by
      by_contra hlt
      push Not at hlt
      unfold gs seq at hgA
      rw [List.count_eq_zero] at hgA
      apply hgA
      rw [hsl, List.append_assoc, List.cons_append, List.mem_take_iff_getElem]
      refine ⟨a.length, ?_, ?_⟩
      · simp; omega
      · simp
    have hmem : ∀ x, gs B L j x ≠ 0 → x ∈ a ∧ gs B L j x ≤ 1 := by
      intro x hx
      unfold gs seq at hx ⊢
      rw [hsl, List.append_assoc, List.take_append_of_le_length hjl] at hx ⊢
      have hxa := List.mem_of_mem_take (List.count_pos_iff.1 (Nat.pos_of_ne_zero hx))
      refine ⟨hxa, ?_⟩
      have hn := sl_nodup B hL
      rw [hsl] at hn
      exact List.nodup_iff_count_le_one.1
        (hn.sublist ((List.take_sublist _ _).trans (List.sublist_append_left _ _))) x
    have h1 := hmem A₁ (by omega)
    have h2 := hab A₁ h1.1
    omega
  · have hdom : tau B c₀ ≤ tau B A := by
      by_cases he : c₀ = A
      · rw [he]
      · have h1 := sl_sorted B L
        have h2 : c₀ ∈ b := by
          have := (mem_sl B).2 hc₀
          rw [hsl, List.mem_append, List.mem_cons] at this
          rcases this with h | h | h
          · exact absurd hg0 (hab c₀ h)
          · exact absurd h he
          · exact h
        rw [hsl, List.pairwise_append] at h1
        exact le_tau ((List.pairwise_cons.1 h1.2.1).1 c₀ h2)
    have hw : ∀ c ∈ L, c ≠ c₀ → g c = 0 → tau B c ≤ B := by
      intro c hc hcn h0
      have := hadm.1 c hc
      simpa [inc, hcn, h0] using this
    have hw2 : ∀ c ∈ L, ∀ c' ∈ L, c ≠ c₀ → c' ≠ c₀ → g c = 0 → g c' = 0 → c.root ≠ c'.root →
        tau B c + tau B c' ≤ B := by
      intro c hc c' hc' hcn hcn' h0 h0' hr
      have := hadm.2 c hc c' hc' hr
      simpa [inc, hcn, hcn', h0, h0'] using this
    have hu : ∀ c ∈ L, c ≠ A → g c = 0 → tau B c ≤ B := by
      intro c hc hcA h0
      by_cases hcn : c = c₀
      · subst hcn
        exact hdom.trans (hw A hAL (Ne.symm hcA) hA0)
      · exact hw c hc hcn h0
    have hu2 : ∀ c ∈ L, ∀ c' ∈ L, c ≠ A → c' ≠ A → g c = 0 → g c' = 0 → c.root ≠ c'.root →
        tau B c + tau B c' ≤ B := by
      intro c hc c' hc' hcA hcA' h0 h0' hr
      have hcc : c ≠ c' := fun e => hr (by rw [e])
      by_cases hcn : c = c₀
      · subst hcn
        have hr' : A.root ≠ c'.root := fun e => hcA' (hi A hAL c' hc' e).symm
        have := hw2 A hAL c' hc' (Ne.symm hcA) (Ne.symm hcc) hA0 h0' hr'
        omega
      · by_cases hcn' : c' = c₀
        · subst hcn'
          have hr' : c.root ≠ A.root := fun e => hcA (hi c hc A hAL e)
          have := hw2 c hc A hAL hcn (Ne.symm hcA') h0 hA0 hr'
          omega
        · exact hw2 c hc c' hc' hcn hcn' h0 h0' hr
    have hval : ∀ c, (if inc g A c = 0 then tau B c else 0) =
        if c ≠ A ∧ g c = 0 then tau B c else 0 := by
      intro c
      unfold inc
      by_cases hcA : c = A
      · simp [hcA]
      · simp [hcA]
    unfold adm
    simp only [hval]
    constructor
    · intro c hc
      beta_reduce
      split
      · rename_i h; exact hu c hc h.1 h.2
      · exact Nat.zero_le _
    · intro c hc c' hc' hr
      beta_reduce
      split <;> split
      · rename_i h h'; exact hu2 c hc c' hc' h.1 h'.1 h.2 h'.2 hr
      · rename_i h _; simpa using hu c hc h.1 h.2
      · rename_i _ h'; simpa using hu c' hc' h'.1 h'.2
      · exact Nat.zero_le _

theorem gs_congr {L L' : List (RT V)} (hi : Inj L) (h : L.Perm L') (j : ℕ) :
    gs B L j = gs B L' j := by
  funext c
  unfold gs seq
  rw [sl_congr B hi h, ol_congr hi h]

theorem dd_congr {L L' : List (RT V)} (hi : Inj L) (h : L.Perm L') : dd B L = dd B L' := by
  apply le_antisymm
  · rw [← adm_gs_iff, gs_congr B hi h]
    have := (adm_gs_iff B (L := L') (j := dd B L')).2 le_rfl
    exact Fits.subset this h.subset
  · rw [← adm_gs_iff, ← gs_congr B hi h]
    have := (adm_gs_iff B (L := L) (j := dd B L)).2 le_rfl
    exact Fits.subset this h.symm.subset

/-- A child that is not yet filled can be skipped. -/
theorem gs_skip {L : List (RT V)} {c : RT V} {j : ℕ}
    (h : gs B (c :: L) j c = 0) : gs B (c :: L) j = gs B L j := by
  have e1 : sl B (c :: L) = ((sl B L).takeWhile fun b => ¬ le B c b) ++ c ::
      (sl B L).dropWhile fun b => ¬ le B c b :=
    List.insertionSort_cons_eq_take_drop _ _ _
  have e2 : sl B L = ((sl B L).takeWhile fun b => ¬ le B c b) ++
      (sl B L).dropWhile fun b => ¬ le B c b := (List.takeWhile_append_dropWhile).symm
  set a := (sl B L).takeWhile fun b => ¬ le B c b
  set b := (sl B L).dropWhile fun b => ¬ le B c b
  have hja : j ≤ a.length := by
    by_contra hlt
    push Not at hlt
    unfold gs seq at h
    rw [List.count_eq_zero] at h
    apply h
    rw [e1, List.append_assoc, List.cons_append, List.mem_take_iff_getElem]
    refine ⟨a.length, ?_, ?_⟩
    · simp; omega
    · simp
  funext x
  unfold gs seq
  rw [e1, List.append_assoc, List.take_append_of_le_length hja]
  nth_rewrite 1 [e2]
  rw [List.append_assoc, List.take_append_of_le_length hja]

/-- Without the child `c` the filling is that of the other children. -/
theorem gs_restrict {c : RT V} {L : List (RT V)} (hL : (c :: L).Nodup) (hi : Inj (c :: L)) (j : ℕ)
    {x : RT V} (hx : x ≠ c) : gs B (c :: L) j x = gs B L (j - gs B (c :: L) j c) x := by
  have hc : c ∉ L := (List.nodup_cons.1 hL).1
  have hi' : Inj L := fun a ha b hb => hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
  have hfL : (c :: L).filter (fun y => decide (y ≠ c)) = L := by
    rw [List.filter_cons_of_neg (by simp), List.filter_eq_self]
    intro y hy
    simp only [decide_eq_true_eq]
    exact fun e => hc (e ▸ hy)
  have e1 : (sl B (c :: L)).filter (fun y => decide (y ≠ c)) = sl B L := by
    apply List.Perm.eq_of_pairwise (le := le B) _ ((sl_sorted B _).filter _) (sl_sorted B L)
    · refine ((sl_perm B (c :: L)).filter _).trans ?_
      rw [hfL]
      exact (sl_perm B L).symm
    · intro a b ha hb h1 h2
      have ha' := (mem_sl B).1 (List.mem_of_mem_filter ha)
      have hb' := List.mem_cons_of_mem c ((mem_sl B).1 hb)
      refine hi a ha' b hb' ?_
      unfold le at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · omega
      · omega
      · omega
      · exact le_antisymm h1.2 h2.2
  have e2 : (ol (c :: L)).filter (fun y => decide (y ≠ c)) = ol L := by
    apply List.Perm.eq_of_pairwise (le := rle) _ ((ol_sorted _).filter _) (ol_sorted L)
    · refine ((ol_perm (c :: L)).filter _).trans ?_
      rw [hfL]
      exact (ol_perm L).symm
    · intro a b ha hb h1 h2
      exact hi a (mem_ol.1 (List.mem_of_mem_filter ha)) b (List.mem_cons_of_mem c (mem_ol.1 hb))
        (le_antisymm (α := V) h1 h2)
  have e3 : ∀ l : List (RT V), (l.flatMap (fun y => List.replicate (cap B y - 1) y)).filter
      (fun y => decide (y ≠ c)) =
      (l.filter (fun y => decide (y ≠ c))).flatMap (fun y => List.replicate (cap B y - 1) y) := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [List.flatMap_cons, List.filter_append, ih]
      by_cases hy : y = c
      · rw [List.filter_cons_of_neg (by simp [hy]), List.filter_eq_nil_iff.2, List.nil_append]
        intro z hz
        rw [List.eq_of_mem_replicate hz]
        simp [hy]
      · rw [List.filter_cons_of_pos (by simp [hy]), List.flatMap_cons, List.filter_eq_self.2]
        intro z hz
        rw [List.eq_of_mem_replicate hz]
        simp [hy]
  have e4 : (seq B (c :: L)).filter (fun y => decide (y ≠ c)) = seq B L := by
    unfold seq
    rw [List.filter_append, e1, e3, e2]
  have key : ∀ (l : List (RT V)) (j : ℕ), (l.take j).filter (fun y => decide (y ≠ c)) =
      (l.filter (fun y => decide (y ≠ c))).take (j - (l.take j).count c) := by
    intro l
    induction l with
    | nil => intro j; simp
    | cons y l ih =>
      intro j
      rcases j with _ | j
      · simp
      · rw [List.take_succ_cons]
        by_cases hy : y = c
        · rw [List.filter_cons_of_neg (by simp [hy]), List.filter_cons_of_neg (by simp [hy]), ih,
            hy, List.count_cons_self]
          congr 1; omega
        · rw [List.filter_cons_of_pos (by simp [hy]), List.filter_cons_of_pos (by simp [hy]), ih,
            List.count_cons_of_ne hy]
          have : (l.take j).count c ≤ j := by
            refine (List.count_le_length).trans ?_
            rw [List.length_take]; exact min_le_left _ _
          rw [show j + 1 - (l.take j).count c = j - (l.take j).count c + 1 by omega,
            List.take_succ_cons]
  unfold gs
  rw [← e4, ← key, List.count_filter (by simp [hx])]

/-- A child gets a second unit only if the children with smaller labels are full. -/
theorem gs_full {L : List (RT V)} (hL : L.Nodup) {j : ℕ} {x y : RT V} (hy : y ∈ L)
    (hlt : y.root < x.root) (h : 2 ≤ gs B L j x) : gs B L j y = cap B y := by
  apply le_antisymm (gs_le_cap B hL j y)
  obtain ⟨p, q, hpq⟩ := List.append_of_mem (mem_ol.2 hy)
  have hn := ol_nodup hL
  rw [hpq] at hn
  have hxq : x ∉ p ++ [y] := by
    intro hmem
    have hs := ol_sorted L
    rw [hpq, List.pairwise_append] at hs
    rcases List.mem_append.1 hmem with hp | hp
    · have h1 : rle x y := hs.2.2 x hp y (by simp)
      exact absurd hlt (not_lt.2 h1)
    · rw [List.mem_singleton] at hp
      subst hp
      exact lt_irrefl _ hlt
  set P := sl B L ++ (p ++ [y]).flatMap (fun c => List.replicate (cap B c - 1) c) with hP
  have hseq : seq B L = P ++ q.flatMap (fun c => List.replicate (cap B c - 1) c) := by
    rw [hP]
    unfold seq
    rw [hpq, List.append_assoc, ← List.flatMap_append]
    simp
  have hPx : P.count x ≤ 1 := by
    have h0 : ((p ++ [y]).flatMap (fun c => List.replicate (cap B c - 1) c)).count x = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      obtain ⟨z, hz, hxz⟩ := List.mem_flatMap.1 hmem
      exact hxq (List.eq_of_mem_replicate hxz ▸ hz)
    rw [hP, List.count_append, h0, add_zero]
    exact List.nodup_iff_count_le_one.1 (sl_nodup B hL) x
  have hjl : P.length ≤ j := by
    by_contra hlt'
    push Not at hlt'
    unfold gs at h
    rw [hseq, List.take_append_of_le_length hlt'.le] at h
    have := List.Sublist.count_le x (List.take_sublist j P)
    omega
  have hsub : P.count y ≤ gs B L j y := by
    unfold gs
    rw [hseq]
    refine List.Sublist.count_le y ?_
    have h1 : P = (P ++ q.flatMap (fun c => List.replicate (cap B c - 1) c)).take P.length := by
      simp
    nth_rewrite 1 [h1]
    exact (List.take_prefix_take_left hjl).sublist
  refine le_trans ?_ hsub
  rw [hP, List.count_append, List.flatMap_append, List.count_append]
  have h1 : 1 ≤ (sl B L).count y := List.count_pos_iff.2 ((mem_sl B).2 hy)
  have h2 : ([y].flatMap (fun c => List.replicate (cap B c - 1) c)).count y = cap B y - 1 := by
    simp
  omega

end RT

end TreeSlides

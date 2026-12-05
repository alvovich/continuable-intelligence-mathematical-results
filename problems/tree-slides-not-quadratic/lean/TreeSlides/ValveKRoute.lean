import TreeSlides.ValveK

/-!
# The routes through the valves
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace TreeSlides

namespace ValveK

variable {K r : ℕ}

abbrev Reach (S T : Finset (VV K r)) : Prop := Reachable (G K r) (r + 4) S T

theorem Reach.refl {S : Finset (VV K r)} (h : IsPVC (G K r) (r + 4) S) : Reach S S := ⟨0, Route.nil h⟩

theorem Route.trans' {m m' : ℕ} {S T U : Finset (VV K r)} (h : Route (G K r) (r + 4) m S T)
    (h' : Route (G K r) (r + 4) m' T U) : Route (G K r) (r + 4) (m + m') S U := by
  induction h with
  | nil _ => rw [Nat.zero_add]; exact h'
  | @cons m S T U h1 _ ih => rw [Nat.add_right_comm]; exact Route.cons h1 (ih h')

theorem Reach.trans {S T U : Finset (VV K r)} (h : Reach S T) (h' : Reach T U) : Reach S U := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  exact ⟨_, Route.trans' h h'⟩

theorem slide_symm {S T : Finset (VV K r)} (h : Slide (G K r) (r + 4) S T) : Slide (G K r) (r + 4) T S := by
  obtain ⟨h1, h2, u, v, hadj, hu, hv, rfl⟩ := h
  refine ⟨h2, h1, v, u, hadj.symm, by simp, ?_, ?_⟩
  · simp [hadj.ne]
  · ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases h1 : x = u
    · subst h1; simp [hu]
    · by_cases h2 : x = v
      · subst h2; simp [h1, hv]
      · simp [h1, h2]

theorem Reach.one {S T : Finset (VV K r)} (h : Slide (G K r) (r + 4) S T) : Reach S T :=
  ⟨1, Route.cons h (Route.nil h.2.1)⟩

theorem Reach.symm {S T : Finset (VV K r)} (h : Reach S T) : Reach T S := by
  obtain ⟨m, h⟩ := h
  induction h with
  | nil h => exact Reach.refl h
  | cons h1 _ ih => exact ih.trans (Reach.one (slide_symm h1))

/-- move one token -/
def mv (a b : VV K r) (S : Finset (VV K r)) : Finset (VV K r) := insert b (S.erase a)

theorem mv_mv {a b d : VV K r} {S : Finset (VV K r)} (ha : a ∈ S) (hb : b ∉ S ∨ b = a) :
    mv b d (mv a b S) = mv a d S := by
  unfold mv
  rcases hb with hb | rfl
  · rw [Finset.erase_insert (by simp [hb])]
  · rw [Finset.insert_erase ha]

theorem mem_mv {a b d : VV K r} {S : Finset (VV K r)} : d ∈ mv a b S ↔ d = b ∨ (d ≠ a ∧ d ∈ S) := by
  simp [mv]

def AllZ (S : Finset (VV K r)) : Prop := ∀ s a, n s a .z ∈ S

theorem AllZ.safe {S : Finset (VV K r)} (h : AllZ S) : Safe S := fun s a => Or.inl (h s a)

theorem AllZ.mv {S : Finset (VV K r)} (h : AllZ S) {u v : VV K r} (hu : ∀ s a, u ≠ n s a .z) :
    AllZ (mv u v S) := fun s a => mem_mv.2 (Or.inr ⟨(hu s a).symm, h s a⟩)

/-- a token that is not on a spine vertex `n s a .z` slides -/
theorem move {S : Finset (VV K r)} (h : AllZ S) {u v : VV K r} (hadj : (G K r).Adj u v)
    (hz : ∀ s a, u ≠ n s a .z) (hu : u ∈ S) (hv : v ∉ S) : Reach S (mv u v S) :=
  Reach.one ⟨h.safe.pvc, (h.mv hz).safe.pvc, u, v, hadj, hu, hv, rfl⟩

theorem pred_ne_z (s : Bool) (a : Fin K) (s' : Bool) (a' : Fin K) : (pred s a : VV K r) ≠ n s' a' .z := by
  rcases pred_cases s a with ⟨_, h⟩ | ⟨b, _, h⟩ <;> rw [h]
  · rcases cend_cases (K := K) (r := r) s with h | h <;> rw [h] <;> simp
  · simp

theorem cend_ne (s : Bool) (s' : Bool) (a' : Fin K) (l : Lab r) : (cend s : VV K r) ≠ n s' a' l := by
  rcases cend_cases (K := K) (r := r) s with h | h <;> rw [h] <;> simp

theorem pred_ne_q (s : Bool) (a : Fin K) (s' : Bool) (a' : Fin K) : (pred s a : VV K r) ≠ n s' a' (.q 0) := by
  rcases pred_cases s a with ⟨_, h⟩ | ⟨b, _, h⟩ <;> rw [h]
  · exact cend_ne _ _ _ _
  · simp

theorem pred_ne_x (s : Bool) (a : Fin K) (s' : Bool) (a' : Fin K) : (pred s a : VV K r) ≠ n s' a' .x := by
  rcases pred_cases s a with ⟨_, h⟩ | ⟨b, _, h⟩ <;> rw [h]
  · exact cend_ne _ _ _ _
  · simp

/-- The spine vertex passes its token to `t` and gets a new one from the vertex before it. -/
theorem shove {S : Finset (VV K r)} (h : AllZ S) {s : Bool} {a : Fin K} {t : VV K r}
    (hadj : (G K r).Adj (n s a .z) t) (ht : t ∉ S) (hp : pred s a ∈ S)
    (hq : n s a (.q 0) ∈ S ∨ t = n s a (.q 0)) :
    (∃ Y, Reach S Y ∧ n s a .z ∉ Y) ∧ Reach S (mv (pred s a) t S) := by
  set Y := insert t (S.erase (n s a .z)) with hY
  have hne : t ≠ n s a .z := hadj.ne.symm
  have hzY : n s a .z ∉ Y := by simp [hY, hne.symm]
  have hpY : pred s a ∈ Y := by simp [hY, hp, pred_ne_z]
  have hqY : n s a (.q 0) ∈ Y := by
    rcases hq with hq | hq
    · simp [hY, hq]
    · simp [hY, hq]
  have hsafe : Safe Y := by
    intro s' a'
    by_cases e : (n s' a' .z : VV K r) = n s a .z
    · right
      simp only [n, Sum.inr.injEq, Prod.mk.injEq, and_true] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨hqY, hpY⟩
    · left
      rw [hY, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨e, h s' a'⟩
  have h1 : Slide (G K r) (r + 4) S Y := ⟨h.safe.pvc, hsafe.pvc, n s a .z, t, hadj, h s a, ht, rfl⟩
  have e : insert (n s a .z) (Y.erase (pred s a)) = mv (pred s a) t S := by
    ext x
    rw [mem_mv, Finset.mem_insert, Finset.mem_erase, hY, Finset.mem_insert, Finset.mem_erase]
    have ht' : t ≠ pred s a := fun e => ht (e ▸ hp)
    by_cases hx : x = n s a .z
    · subst hx
      simp [h s a, (pred_ne_z s a s a).symm]
    · by_cases hxt : x = t
      · subst hxt; simp [ht']
      · simp [hx, hxt]
  have hall : AllZ (mv (pred s a) t S) := h.mv fun s' a' => pred_ne_z s a s' a'
  have h2 : Slide (G K r) (r + 4) Y (mv (pred s a) t S) :=
    ⟨hsafe.pvc, hall.safe.pvc, pred s a, n s a .z, Or.inr (E.z s a), hpY, hzY, e.symm⟩
  exact ⟨⟨Y, Reach.one h1, hzY⟩, (Reach.one h1).trans (Reach.one h2)⟩

/-- A token passes the loaded valves of a side. -/
theorem pass {S : Finset (VV K r)} (h : AllZ S) {s : Bool} (hc : cend s ∈ S) :
    ∀ (w : ℕ) (a : Fin K), a.1 = w → (∀ b : Fin K, b.1 < w → n s b (.q 0) ∈ S ∧ n s b .x ∉ S ∧
      n s b .y ∉ S) → Reach S (mv (cend s) (pred s a) S) := by
  intro w
  induction w with
  | zero =>
    intro a ha _
    rcases pred_cases s a with ⟨_, hp⟩ | ⟨b, hb, _⟩
    · rw [hp]
      unfold mv
      rw [Finset.insert_erase hc]
      exact Reach.refl h.safe.pvc
    · omega
  | succ w ih =>
    intro a ha hb
    rcases pred_cases s a with ⟨h0, _⟩ | ⟨b, hba, hp⟩
    · omega
    · rw [hp]
      have hbr : b.1 = w := by omega
      obtain ⟨hq, hx, hy⟩ := hb b (by omega)
      have h1 := ih b hbr fun b' hb' => hb b' (by omega)
      set S' := mv (cend s) (pred s b) S with hS'
      have hall : AllZ S' := h.mv fun s' a' => cend_ne s s' a' .z
      have hpb : pred s b ∉ S ∨ (pred s b : VV K r) = cend s := by
        rcases pred_cases s b with ⟨_, e⟩ | ⟨d, hd, e⟩
        · exact Or.inr e
        · left; rw [e]; exact (hb d (by omega)).2.2
      have hx' : n s b .x ∉ S' := by
        rw [hS', mem_mv]
        rintro (e | ⟨_, e⟩)
        · exact pred_ne_x s b s b e.symm
        · exact hx e
      have hq' : n s b (.q 0) ∈ S' := mem_mv.2 (Or.inr ⟨(cend_ne s s b (.q 0)).symm, hq⟩)
      have h2 := (shove hall (t := n s b .x) (Or.inr (E.x s b)) hx' (mem_mv.2 (Or.inl rfl))
        (Or.inl hq')).2
      rw [hS', mv_mv hc hpb] at h2
      have hall2 : AllZ (mv (cend s) (n s b .x) S) := h.mv fun s' a' => cend_ne s s' a' .z
      have h3 := move hall2 (u := n s b .x) (v := n s b .y) (Or.inr (E.y s b)) (by simp)
        (mem_mv.2 (Or.inl rfl)) (by
          rw [mem_mv]
          rintro (e | ⟨_, e⟩)
          · simp at e
          · exact hy e)
      rw [mv_mv hc (Or.inl hx)] at h3
      exact (h1.trans h2).trans h3

/-- the side of lock `t` -/
def sg (t : ℕ) : Bool := decide (t % 2 = 0)

theorem sg_succ (t : ℕ) : sg (t + 1) = !sg t := by
  unfold sg
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have : (t + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (t + 1) % 2 = 0 := by omega
    simp [h, this]

/-- `x` tokens on the side `s` and `y` tokens on the other side -/
def ff (s : Bool) (x y : ℕ) : Bool → ℕ := fun b => if b = s then x else y

theorem ff_not (s : Bool) (x y : ℕ) : ff (!s) x y = ff s y x := by
  funext b; cases s <;> cases b <;> simp [ff]

/-- the tokens of the state with loaded valves `a < f s` and hidden tokens of the locks `≥ t` -/
def stp (m : ℕ) (f : Bool → ℕ) (t : ℕ) : VV K r → Bool
  | Sum.inl _ => false
  | Sum.inr (s, a, l) => decide (l = .z ∨ (l = .q 0 ∧ a.1 < f s) ∨
      (l = .x ∧ m + t ≤ a.1 + 1 ∧ s = sg (a.1 + 1 - m)))

def St (m : ℕ) (f : Bool → ℕ) (t : ℕ) : Finset (VV K r) := Finset.univ.filter fun v => stp m f t v

variable {m : ℕ}

theorem mem_St {f : Bool → ℕ} {t : ℕ} {v : VV K r} : v ∈ St m f t ↔ stp m f t v = true := by
  simp [St]

theorem St_allZ (f : Bool → ℕ) (t : ℕ) : AllZ (St (K := K) (r := r) m f t) := by
  intro s a; rw [mem_St]; simp [stp]

theorem c_notMem_St (f : Bool → ℕ) (t : ℕ) (i : Fin (r + 3)) : c i ∉ St (K := K) (r := r) m f t := by
  rw [mem_St]; simp [stp]

theorem cend_notMem_St (f : Bool → ℕ) (t : ℕ) (s : Bool) : cend s ∉ St (K := K) (r := r) m f t := by
  rcases cend_cases (K := K) (r := r) s with h | h <;> rw [h] <;> exact c_notMem_St f t _

theorem AllZ.insert {S : Finset (VV K r)} (h : AllZ S) (v : VV K r) : AllZ (insert v S) :=
  fun s a => Finset.mem_insert_of_mem (h s a)

theorem mv_insert {a b : VV K r} {S : Finset (VV K r)} (ha : a ∉ S) :
    mv a b (insert a S) = insert b S := by
  unfold mv; rw [Finset.erase_insert ha]

/-- preparation for `pass` -/
theorem pass_hyp {s : Bool} {f : Bool → ℕ} {t w : ℕ} (hr : w ≤ f s) (hrt : w < m + t) (b : Fin K)
    (hb : b.1 < w) : n s b (.q 0) ∈ insert (cend s) (St (K := K) (r := r) m f t) ∧
      n s b .x ∉ insert (cend s) (St (K := K) (r := r) m f t) ∧
      n s b .y ∉ insert (cend s) (St (K := K) (r := r) m f t) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.mem_insert, mem_St]
    right
    simp only [stp, decide_eq_true_eq]
    right; left; exact ⟨trivial, by omega⟩
  · rw [Finset.mem_insert, mem_St]
    rintro (e | e)
    · exact cend_ne _ _ _ _ e.symm
    · simp [stp] at e; omega
  · rw [Finset.mem_insert, mem_St]
    rintro (e | e)
    · exact cend_ne _ _ _ _ e.symm
    · simp [stp] at e

/-- loading valve `a` -/
theorem load {s : Bool} {f f' : Bool → ℕ} {t : ℕ} (a : Fin K) (ha : f s = a.1)
    (hat : a.1 < m + t) (h1 : f' s = a.1 + 1) (h2 : f' (!s) = f (!s)) :
    (∃ Y, Reach (insert (cend s) (St (K := K) (r := r) m f t)) Y ∧ n s a .z ∉ Y) ∧
      Reach (insert (cend s) (St (K := K) (r := r) m f t)) (St m f' t) := by
  have hall := (St_allZ (K := K) (r := r) (m := m) f t).insert (cend s)
  have hc : cend s ∈ insert (cend s) (St (K := K) (r := r) m f t) := Finset.mem_insert_self _ _
  have h3 := pass hall hc a.1 a rfl (pass_hyp ha.ge hat)
  have hall2 := hall.mv (u := cend s) (v := pred s a) fun s' a' => cend_ne s s' a' .z
  have hq : n s a (.q 0) ∉ mv (cend s) (pred s a) (insert (cend s) (St (K := K) (r := r) m f t)) := by
    rw [mem_mv, Finset.mem_insert, mem_St]
    rintro (e | ⟨_, e | e⟩)
    · exact pred_ne_q _ _ _ _ e.symm
    · exact cend_ne _ _ _ _ e.symm
    · simp [stp, ha] at e
  obtain ⟨⟨Y, hY, hYz⟩, h4⟩ := shove hall2 (t := n s a (.q 0)) (Or.inr (E.q0 s a)) hq
    (mem_mv.2 (Or.inl rfl)) (Or.inr rfl)
  refine ⟨⟨Y, h3.trans hY, hYz⟩, ?_⟩
  have hp : pred s a ∉ insert (cend s) (St (K := K) (r := r) m f t) ∨ (pred s a : VV K r) = cend s := by
    rcases pred_cases s a with ⟨_, e⟩ | ⟨d, hd, e⟩
    · exact Or.inr e
    · left; rw [e]; exact (pass_hyp ha.ge hat d (by omega)).2.2
  rw [mv_mv hc hp, mv_insert (b := n s a (.q 0)) (cend_notMem_St f t s)] at h4
  have e : insert (n s a (.q 0)) (St (K := K) (r := r) m f t) = St m f' t := by
    ext v
    rw [Finset.mem_insert, mem_St, mem_St]
    rcases v with i | ⟨s', a', l⟩
    · simp [stp]
    · simp only [stp, decide_eq_true_eq, n, Sum.inr.injEq, Prod.mk.injEq]
      by_cases hl : l = .q 0
      · subst hl
        by_cases hs : s' = s
        · subst hs
          rw [ha, h1]
          simp [Fin.ext_iff]; omega
        · have : s' = !s := by cases s <;> cases s' <;> simp_all
          subst this
          rw [h2]; simp
      · simp [hl]
  rw [e] at h4
  exact h3.trans h4

/-- the hidden token of lock `t` is brought to the center -/
theorem extract {f : Bool → ℕ} {t : ℕ} (a : Fin K) (ha : a.1 + 1 = m + t)
    (hf : f (sg t) = a.1 + 1) :
    Reach (St m f t) (insert (cend (sg t)) (St (K := K) (r := r) m f (t + 1))) := by
  set s := sg t with hs
  have hall := (St_allZ (K := K) (r := r) (m := m) f (t + 1)).insert (cend s)
  have hc : cend s ∈ insert (cend s) (St (K := K) (r := r) m f (t + 1)) := Finset.mem_insert_self _ _
  have h3 := pass hall hc a.1 a rfl (pass_hyp (by omega) (by omega))
  have hall2 := hall.mv (u := cend s) (v := pred s a) fun s' a' => cend_ne s s' a' .z
  have hx0 : n s a .x ∉ insert (cend s) (St (K := K) (r := r) m f (t + 1)) := by
    rw [Finset.mem_insert, mem_St]
    rintro (e | e)
    · exact cend_ne _ _ _ _ e.symm
    · simp [stp] at e; omega
  have hx : n s a .x ∉ mv (cend s) (pred s a) (insert (cend s) (St (K := K) (r := r) m f (t + 1))) := by
    rw [mem_mv]
    rintro (e | ⟨_, e⟩)
    · exact pred_ne_x _ _ _ _ e.symm
    · exact hx0 e
  have hq : n s a (.q 0) ∈ mv (cend s) (pred s a) (insert (cend s) (St (K := K) (r := r) m f (t + 1))) := by
    rw [mem_mv, Finset.mem_insert, mem_St]
    right
    refine ⟨(cend_ne _ _ _ _).symm, Or.inr ?_⟩
    simp only [stp, decide_eq_true_eq]
    right; left; exact ⟨trivial, by omega⟩
  have h4 := (shove hall2 (t := n s a .x) (Or.inr (E.x s a)) hx (mem_mv.2 (Or.inl rfl))
    (Or.inl hq)).2
  have hp : pred s a ∉ insert (cend s) (St (K := K) (r := r) m f (t + 1)) ∨ (pred s a : VV K r) = cend s := by
    rcases pred_cases s a with ⟨_, e⟩ | ⟨d, hd, e⟩
    · exact Or.inr e
    · left; rw [e]; exact (pass_hyp (w := a.1) (by omega) (by omega) d (by omega)).2.2
  rw [mv_mv hc hp, mv_insert (b := n s a .x) (cend_notMem_St f (t + 1) s)] at h4
  have e : insert (n s a .x) (St (K := K) (r := r) m f (t + 1)) = St m f t := by
    ext v
    rw [Finset.mem_insert, mem_St, mem_St]
    rcases v with i | ⟨s', a', l⟩
    · simp [stp]
    · simp only [stp, decide_eq_true_eq, n, Sum.inr.injEq, Prod.mk.injEq]
      by_cases hl : l = .x
      · subst hl
        by_cases haa : a' = a
        · subst haa
          rw [show a'.1 + 1 - m = t by omega, ← hs]
          have h1 : ¬ (m + (t + 1) ≤ a'.1 + 1) := by omega
          have h2 : m + t ≤ a'.1 + 1 := by omega
          simp [h1, h2]
        · have : a'.1 ≠ a.1 := fun e => haa (Fin.ext e)
          have h1 : m + (t + 1) ≤ a'.1 + 1 ↔ m + t ≤ a'.1 + 1 := by omega
          simp [haa, h1]
      · simp [hl]
  rw [e] at h4
  exact (h3.trans h4).symm

/-- a token crosses the center -/
theorem cross {S : Finset (VV K r)} (h : AllZ S) (hc : ∀ i, c i ∉ S) (s : Bool) :
    Reach (insert (cend s) S) (insert (cend (!s)) S) := by
  have key : ∀ i : ℕ, ∀ hi : i < r + 3, Reach (insert (c 0) S) (insert (c ⟨i, hi⟩) S) := by
    intro i
    induction i with
    | zero => intro _; exact Reach.refl (h.insert (c 0)).safe.pvc
    | succ i ih =>
      intro hi
      have h1 := move (h.insert (c ⟨i, by omega⟩)) (u := c ⟨i, by omega⟩) (v := c ⟨i + 1, hi⟩)
        (Or.inr (E.cc ⟨i, by omega⟩)) (by simp) (by simp)
        (by
          rw [Finset.mem_insert]
          rintro (e | e)
          · simp at e
          · exact hc _ e)
      rw [mv_insert (hc _)] at h1
      exact (ih (by omega)).trans h1
  have key2 : Reach (insert (c 0) S) (insert (c (Fin.last _)) S) := key (r + 2) (by omega)
  cases s
  · simpa [cend] using key2
  · simpa [cend] using key2.symm

/-- one loaded valve less on the side `s`, one more on the other side -/
theorem transfer {s : Bool} {x y t : ℕ} (hx : x < m + t) (hy : y < m + t) (hxK : x < K)
    (hyK : y < K) :
    Reach (St (K := K) (r := r) m (ff s (x + 1) y) t) (insert (cend (!s)) (St m (ff s x y) t)) ∧
      Reach (St (K := K) (r := r) m (ff s (x + 1) y) t) (St m (ff s x (y + 1)) t) := by
  have hn : (!s) ≠ s := by cases s <;> simp
  have h1 := (load (K := K) (r := r) (m := m) (s := s) (f := ff s x y) (f' := ff s (x + 1) y) (t := t)
    ⟨x, hxK⟩ (by simp [ff]) hx (by simp [ff]) (by simp [ff])).2
  have h2 := cross (St_allZ (K := K) (r := r) (m := m) (ff s x y) t) (c_notMem_St _ _) s
  have h3 := (load (K := K) (r := r) (m := m) (s := !s) (f := ff s x y) (f' := ff s x (y + 1)) (t := t)
    ⟨y, hyK⟩ (by simp [ff]) hy (by simp [ff]) (by simp [ff])).2
  exact ⟨h1.symm.trans h2, (h1.symm.trans h2).trans h3⟩

theorem transfer_all {s : Bool} {t : ℕ} : ∀ x y : ℕ, x + y ≤ m + t → x + y ≤ K →
    Reach (St (K := K) (r := r) m (ff s x y) t) (St m (ff s 0 (x + y)) t) := by
  intro x
  induction x with
  | zero =>
    intro y _ _
    rw [Nat.zero_add]
    exact Reach.refl (St_allZ _ _).safe.pvc
  | succ x ih =>
    intro y h1 h2
    have h3 := (transfer (K := K) (r := r) (m := m) (s := s) (x := x) (y := y) (t := t) (by omega) (by omega)
      (by omega) (by omega)).2
    have h4 := ih (y + 1) (by omega) (by omega)
    rw [show x + (y + 1) = x + 1 + y by omega] at h4
    exact h3.trans h4

/-- the first state -/
def X (K r m : ℕ) : Finset (VV K r) := St m (ff true (m + 1) 0) 1

theorem phase (hm : 1 ≤ m) : ∀ t : ℕ, 1 ≤ t → m + t ≤ K + 1 → ∃ x y, 1 ≤ x ∧ x + y = m + t ∧
    Reach (X K r m) (St m (ff (!sg t) x y) t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro hK
    exact ⟨m + 1, 0, by omega, by omega, Reach.refl (St_allZ _ _).safe.pvc⟩
  | succ t ht ih =>
    intro hK
    obtain ⟨x, y, _, hxy, hR⟩ := ih (by omega)
    have h1 := transfer_all (K := K) (r := r) (m := m) (s := !sg t) (t := t) x y (by omega) (by omega)
    rw [hxy, ff_not (sg t) 0 (m + t)] at h1
    have hlt : m + t - 1 < K := by omega
    have h2 := extract (K := K) (r := r) (m := m) (f := ff (sg t) (m + t) 0) (t := t) ⟨m + t - 1, hlt⟩
      (by simp only; omega) (by simp [ff]; omega)
    have h3 := cross (St_allZ (K := K) (r := r) (m := m) (ff (sg t) (m + t) 0) (t + 1)) (c_notMem_St _ _)
      (sg t)
    have h4 := (load (K := K) (r := r) (m := m) (s := !sg t) (f := ff (sg t) (m + t) 0)
      (f' := ff (sg t) (m + t) 1) (t := t + 1) ⟨0, by omega⟩ (by simp [ff]) (by simp)
      (by simp [ff]) (by simp [ff])).2
    refine ⟨m + t, 1, by omega, by omega, ?_⟩
    rw [sg_succ, Bool.not_not]
    exact (((hR.trans h1).trans h2).trans h3).trans h4

/-- Lock `t` can be opened. -/
theorem exists_open (hm : 1 ≤ m) (t : ℕ) (ht : 1 ≤ t) (hK : m + t ≤ K) (a : Fin K)
    (ha : a.1 + 1 = m + t) : ∃ Y, Reach (X K r m) Y ∧ n (sg t) a .z ∉ Y := by
  obtain ⟨x, y, hx, hxy, hR⟩ := phase (K := K) (r := r) hm t ht (by omega)
  have h0 : ∀ x' y' : ℕ, 1 ≤ x' → x' + y' = m + t → Reach (X K r m) (St m (ff (!sg t) x' y') t) →
      Reach (X K r m) (St m (ff (!sg t) 1 (m + t - 1)) t) := by
    intro x' 
    induction x' with
    | zero => intro y' h; omega
    | succ x' ih =>
      intro y' _ hs hR
      rcases Nat.eq_zero_or_pos x' with h | h
      · subst h
        rw [show m + t - 1 = y' by omega]
        exact hR
      · refine ih (y' + 1) h (by omega) (hR.trans ?_)
        exact (transfer (K := K) (r := r) (m := m) (s := !sg t) (x := x') (y := y') (t := t) (by omega)
          (by omega) (by omega) (by omega)).2
  have h1 := h0 x y hx hxy hR
  have h2 := (transfer (K := K) (r := r) (m := m) (s := !sg t) (x := 0) (y := m + t - 1) (t := t) (by omega)
    (by omega) (by omega) (by omega)).1
  rw [Bool.not_not, zero_add, ff_not (sg t) 0 (m + t - 1)] at h2
  obtain ⟨Y, hY, hYz⟩ := (load (K := K) (r := r) (m := m) (s := sg t) (f := ff (sg t) (m + t - 1) 0)
    (f' := ff (sg t) (m + t) 0) (t := t) a (by simp [ff]; omega) (by omega) (by simp [ff]; omega)
    (by simp [ff])).1
  exact ⟨Y, (h1.trans h2).trans hY, hYz⟩

end ValveK

end TreeSlides

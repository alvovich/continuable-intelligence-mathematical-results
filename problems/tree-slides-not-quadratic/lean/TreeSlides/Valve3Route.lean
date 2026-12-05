import TreeSlides.Valve3

/-!
# The routes through the valves
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace TreeSlides

namespace Valve3

variable {K : ℕ}

abbrev Reach (S T : Finset (VV K)) : Prop := Reachable (G K) 3 S T

theorem Reach.refl {S : Finset (VV K)} (h : IsPVC (G K) 3 S) : Reach S S := ⟨0, Route.nil h⟩

theorem Route.trans' {m m' : ℕ} {S T U : Finset (VV K)} (h : Route (G K) 3 m S T)
    (h' : Route (G K) 3 m' T U) : Route (G K) 3 (m + m') S U := by
  induction h with
  | nil _ => rw [Nat.zero_add]; exact h'
  | @cons m S T U h1 _ ih => rw [Nat.add_right_comm]; exact Route.cons h1 (ih h')

theorem Reach.trans {S T U : Finset (VV K)} (h : Reach S T) (h' : Reach T U) : Reach S U := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  exact ⟨_, Route.trans' h h'⟩

theorem slide_symm {S T : Finset (VV K)} (h : Slide (G K) 3 S T) : Slide (G K) 3 T S := by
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

theorem Reach.one {S T : Finset (VV K)} (h : Slide (G K) 3 S T) : Reach S T :=
  ⟨1, Route.cons h (Route.nil h.2.1)⟩

theorem Reach.symm {S T : Finset (VV K)} (h : Reach S T) : Reach T S := by
  obtain ⟨m, h⟩ := h
  induction h with
  | nil h => exact Reach.refl h
  | cons h1 _ ih => exact ih.trans (Reach.one (slide_symm h1))

/-- move one token -/
def mv (a b : VV K) (S : Finset (VV K)) : Finset (VV K) := insert b (S.erase a)

theorem mv_mv {a b d : VV K} {S : Finset (VV K)} (ha : a ∈ S) (hb : b ∉ S ∨ b = a) :
    mv b d (mv a b S) = mv a d S := by
  unfold mv
  rcases hb with hb | rfl
  · rw [Finset.erase_insert (by simp [hb])]
  · rw [Finset.insert_erase ha]

theorem mem_mv {a b d : VV K} {S : Finset (VV K)} : d ∈ mv a b S ↔ d = b ∨ (d ≠ a ∧ d ∈ S) := by
  simp [mv]

/-- the vertices that are occupied in the resting states -/
def Core : VV K → Prop
  | Sum.inl i => i = 1
  | Sum.inr (_, _, l) => l = 0 ∨ l = 5

def AllZ (S : Finset (VV K)) : Prop := ∀ v, Core v → v ∈ S

theorem AllZ.z {S : Finset (VV K)} (h : AllZ S) (s : Bool) (a : Fin K) : n s a 0 ∈ S :=
  h _ (by simp [Core])

theorem AllZ.y {S : Finset (VV K)} (h : AllZ S) (s : Bool) (a : Fin K) : n s a 5 ∈ S :=
  h _ (by simp [Core])

theorem AllZ.cc {S : Finset (VV K)} (h : AllZ S) : c 1 ∈ S := h _ (by simp [Core])

theorem AllZ.safe {S : Finset (VV K)} (h : AllZ S) : Safe S :=
  ⟨fun s a => Or.inl (h.z s a), fun s a => Or.inr (h.y s a), Or.inl h.cc⟩

theorem AllZ.mv {S : Finset (VV K)} (h : AllZ S) {u v : VV K} (hu : ¬ Core u) :
    AllZ (mv u v S) := fun x hx => mem_mv.2 (Or.inr ⟨fun e => hu (e ▸ hx), h x hx⟩)

theorem step {S : Finset (VV K)} (h : Safe S) {u v : VV K} (hadj : (G K).Adj u v)
    (hu : u ∈ S) (hv : v ∉ S) (h' : Safe (mv u v S)) : Reach S (mv u v S) :=
  Reach.one ⟨h.pvc, h'.pvc, u, v, hadj, hu, hv, rfl⟩

/-- the token of `b` moves to `d`, then the token of `a` moves to `b` -/
theorem handoff {S : Finset (VV K)} (h : AllZ S) {a b d : VV K} (h1 : (G K).Adj a b)
    (h2 : (G K).Adj b d) (ha : a ∈ S) (hb : b ∈ S) (hd : d ∉ S) (hac : ¬ Core a)
    (hY : Safe (mv b d S)) : Reach S (mv b d S) ∧ Reach S (mv a d S) := by
  have r1 := step h.safe h2 hb hd hY
  have e : mv a b (mv b d S) = mv a d S := by
    ext x
    rw [mem_mv, mem_mv, mem_mv]
    by_cases hx : x = b
    · subst hx; simp [hb, h1.ne.symm]
    · by_cases hxd : x = d
      · subst hxd
        have : x ≠ a := fun e => hd (e ▸ ha)
        simp [this]
      · simp [hx, hxd]
  have r2 := step hY h1 (mem_mv.2 (Or.inr ⟨h1.ne, ha⟩))
    (by rw [mem_mv]; rintro (e | ⟨e, _⟩); · exact h2.ne e
        · exact e rfl) (e ▸ (h.mv hac).safe)
  rw [e] at r2
  exact ⟨r1, r1.trans r2⟩

theorem pred_ne_z (s : Bool) (a : Fin K) (s' : Bool) (a' : Fin K) : pred s a ≠ n s' a' 0 := by
  rcases pred_cases s a with ⟨_, h⟩ | ⟨b, _, h⟩ <;> rw [h]
  · rcases cend_cases (K := K) s with h | h <;> rw [h] <;> simp
  · simp

theorem cend_ne (s : Bool) (s' : Bool) (a' : Fin K) (l : Fin 7) : cend s ≠ n s' a' l := by
  rcases cend_cases (K := K) s with h | h <;> rw [h] <;> simp

theorem pred_ne_q (s : Bool) (a : Fin K) (s' : Bool) (a' : Fin K) : pred s a ≠ n s' a' 1 := by
  rcases pred_cases s a with ⟨_, h⟩ | ⟨b, _, h⟩ <;> rw [h]
  · exact cend_ne _ _ _ _
  · simp

theorem pred_ne_x (s : Bool) (a : Fin K) (s' : Bool) (a' : Fin K) : pred s a ≠ n s' a' 3 := by
  rcases pred_cases s a with ⟨_, h⟩ | ⟨b, _, h⟩ <;> rw [h]
  · exact cend_ne _ _ _ _
  · simp

theorem pred_ne_c1' (s : Bool) (a : Fin K) : ¬ Core (pred s a) := by
  rcases pred_cases s a with ⟨_, h⟩ | ⟨b, _, h⟩ <;> rw [h]
  · rcases cend_cases (K := K) s with h | h <;> rw [h] <;> simp [Core]
  · simp [Core]

theorem cend_not_core (s : Bool) : ¬ Core (cend s : VV K) := by
  rcases cend_cases (K := K) s with h | h <;> rw [h] <;> simp [Core]

/-- The spine vertex passes its token outwards and gets a new one from the vertex before it. -/
theorem shove {S : Finset (VV K)} (h : AllZ S) {s : Bool} {a : Fin K} (ht : n s a 3 ∉ S)
    (hp : pred s a ∈ S) (hq : n s a 1 ∈ S) : Reach S (mv (pred s a) (n s a 3) S) := by
  refine (handoff h (Or.inr (E.z s a)) (Or.inr (E.x s a)) hp (h.z s a) ht (pred_ne_c1' s a) ?_).2
  refine ⟨fun s' a' => ?_, fun s' a' => Or.inr (mem_mv.2 (Or.inr ⟨by simp, h.y _ _⟩)),
    Or.inl (mem_mv.2 (Or.inr ⟨by simp, h.cc⟩))⟩
  by_cases e : n s' a' 0 = n s a 0
  · right
    simp only [n, Sum.inr.injEq, Prod.mk.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨mem_mv.2 (Or.inr ⟨by simp, hq⟩), mem_mv.2 (Or.inr ⟨pred_ne_z _ _ _ _, hp⟩),
      mem_mv.2 (Or.inl rfl)⟩
  · exact Or.inl (mem_mv.2 (Or.inr ⟨e, h.z _ _⟩))

/-- A token passes the cell between two valves. -/
theorem carry {S : Finset (VV K)} (h : AllZ S) {s : Bool} {a : Fin K} (hx : n s a 3 ∈ S)
    (hw : n s a 6 ∉ S) : Reach S (mv (n s a 3) (n s a 6) S) := by
  refine (handoff h (Or.inr (E.y s a)) (Or.inr (E.w s a)) hx (h.y s a) hw (by simp [Core]) ?_).2
  refine ⟨fun s' a' => Or.inl (mem_mv.2 (Or.inr ⟨by simp, h.z _ _⟩)), fun s' a' => ?_,
    Or.inl (mem_mv.2 (Or.inr ⟨by simp, h.cc⟩))⟩
  by_cases e : n s' a' 5 = n s a 5
  · left
    simp only [n, Sum.inr.injEq, Prod.mk.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact mem_mv.2 (Or.inr ⟨by simp, hx⟩)
  · exact Or.inr (mem_mv.2 (Or.inr ⟨e, h.y _ _⟩))

/-- The token before a valve is stored in the valve. -/
theorem store {S : Finset (VV K)} (h : AllZ S) {s : Bool} {a : Fin K}
    (hp : pred s a ∈ S) (hq : n s a 1 ∉ S) : (∃ Y, Reach S Y ∧ n s a 0 ∉ Y) ∧
      Reach S (mv (pred s a) (n s a 1) S) := by
  by_cases hx : n s a 3 ∈ S
  · have r := handoff h (Or.inr (E.z s a)) (Or.inr (E.q1 s a)) hp (h.z s a) hq (pred_ne_c1' s a) (by
      refine ⟨fun s' a' => ?_, fun s' a' => Or.inr (mem_mv.2 (Or.inr ⟨by simp, h.y _ _⟩)),
        Or.inl (mem_mv.2 (Or.inr ⟨by simp, h.cc⟩))⟩
      by_cases e : n s' a' 0 = n s a 0
      · right
        simp only [n, Sum.inr.injEq, Prod.mk.injEq, and_true] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨mem_mv.2 (Or.inl rfl), mem_mv.2 (Or.inr ⟨pred_ne_z _ _ _ _, hp⟩),
          mem_mv.2 (Or.inr ⟨by simp, hx⟩)⟩
      · exact Or.inl (mem_mv.2 (Or.inr ⟨e, h.z _ _⟩)))
    exact ⟨⟨_, r.1, by rw [mem_mv]; simp⟩, r.2⟩
  have hpx : pred s a ≠ n s a 3 := fun e => hx (e ▸ hp)
  have hpy : pred s a ≠ n s a 5 := fun e => pred_ne_c1' s a (by rw [e]; simp [Core])
  have hpq : pred s a ≠ n s a 1 := fun e => hq (e ▸ hp)
  have hpz := pred_ne_z s a s a
  -- the first move
  have s1 : Safe (mv (n s a 5) (n s a 3) S) := by
    refine ⟨fun s' a' => Or.inl (mem_mv.2 (Or.inr ⟨by simp, h.z _ _⟩)), fun s' a' => ?_,
      Or.inl (mem_mv.2 (Or.inr ⟨by simp, h.cc⟩))⟩
    by_cases e : n s' a' 5 = n s a 5
    · left
      simp only [n, Sum.inr.injEq, Prod.mk.injEq, and_true] at e
      obtain ⟨rfl, rfl⟩ := e
      exact mem_mv.2 (Or.inl rfl)
    · exact Or.inr (mem_mv.2 (Or.inr ⟨e, h.y _ _⟩))
  have r1 := step h.safe (Or.inl (E.y s a)) (h.y s a) hx s1
  set S1 := mv (n s a 5) (n s a 3) S with hS1
  have hz1 : ∀ s' a', n s' a' 0 ∈ S1 := fun s' a' => mem_mv.2 (Or.inr ⟨by simp, h.z _ _⟩)
  have hx1 : n s a 3 ∈ S1 := mem_mv.2 (Or.inl rfl)
  have hp1 : pred s a ∈ S1 := mem_mv.2 (Or.inr ⟨hpy, hp⟩)
  have hq1 : n s a 1 ∉ S1 := by rw [hS1, mem_mv]; simp [hq]
  have hc1 : c 1 ∈ S1 := mem_mv.2 (Or.inr ⟨by simp, h.cc⟩)
  -- the second move
  have s2 : Safe (mv (n s a 0) (n s a 1) S1) := by
    refine ⟨fun s' a' => ?_, fun s' a' => ?_, Or.inl (mem_mv.2 (Or.inr ⟨by simp, hc1⟩))⟩
    · by_cases e : n s' a' 0 = n s a 0
      · right
        simp only [n, Sum.inr.injEq, Prod.mk.injEq, and_true] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨mem_mv.2 (Or.inl rfl), mem_mv.2 (Or.inr ⟨hpz, hp1⟩),
          mem_mv.2 (Or.inr ⟨by simp, hx1⟩)⟩
      · exact Or.inl (mem_mv.2 (Or.inr ⟨e, hz1 _ _⟩))
    · rcases s1.x s' a' with e | e
      · exact Or.inl (mem_mv.2 (Or.inr ⟨by simp, e⟩))
      · exact Or.inr (mem_mv.2 (Or.inr ⟨by simp, e⟩))
  have r2 := step s1 (Or.inr (E.q1 s a)) (hz1 s a) hq1 s2
  set S2 := mv (n s a 0) (n s a 1) S1 with hS2
  have hz2 : n s a 0 ∉ S2 := by rw [hS2, mem_mv]; simp
  have hp2 : pred s a ∈ S2 := mem_mv.2 (Or.inr ⟨hpz, hp1⟩)
  have hx2 : n s a 3 ∈ S2 := mem_mv.2 (Or.inr ⟨by simp, hx1⟩)
  -- the third move
  have s3 : Safe (mv (pred s a) (n s a 0) S2) := by
    refine ⟨fun s' a' => ?_, fun s' a' => ?_, Or.inl (mem_mv.2 (Or.inr ⟨?_, ?_⟩))⟩
    · left
      rw [mem_mv]
      by_cases e : n s' a' 0 = n s a 0
      · exact Or.inl e
      · exact Or.inr ⟨(pred_ne_z _ _ _ _).symm, mem_mv.2 (Or.inr ⟨e, hz1 _ _⟩)⟩
    · by_cases e : n s' a' 5 = n s a 5
      · left
        simp only [n, Sum.inr.injEq, Prod.mk.injEq, and_true] at e
        obtain ⟨rfl, rfl⟩ := e
        exact mem_mv.2 (Or.inr ⟨hpx.symm, hx2⟩)
      · right
        refine mem_mv.2 (Or.inr ⟨fun e' => pred_ne_c1' s a (by rw [← e']; simp [Core]), ?_⟩)
        exact mem_mv.2 (Or.inr ⟨by simp, mem_mv.2 (Or.inr ⟨e, h.y _ _⟩)⟩)
    · exact (pred_ne_c1 s a).symm
    · exact mem_mv.2 (Or.inr ⟨by simp, hc1⟩)
  have r3 := step s2 (Or.inr (E.z s a)) hp2 hz2 s3
  set S3 := mv (pred s a) (n s a 0) S2 with hS3
  have hx3 : n s a 3 ∈ S3 := mem_mv.2 (Or.inr ⟨hpx.symm, hx2⟩)
  have hy3 : n s a 5 ∉ S3 := by rw [hS3, mem_mv, hS2, mem_mv, hS1, mem_mv]; simp
  have e : mv (n s a 3) (n s a 5) S3 = mv (pred s a) (n s a 1) S := by
    ext v
    rw [mem_mv, hS3, mem_mv, hS2, mem_mv, hS1, mem_mv, mem_mv]
    by_cases v0 : v = n s a 0
    · subst v0; simp [h.z s a, hpz.symm]
    · by_cases v1 : v = n s a 1
      · subst v1; simp [hpq.symm]
      · by_cases v3 : v = n s a 3
        · subst v3; simp [hx]
        · by_cases v5 : v = n s a 5
          · subst v5; simp [h.y s a, hpy.symm]
          · simp [v0, v1, v3, v5]
  have r4 := step s3 (Or.inr (E.y s a)) hx3 hy3 (e ▸ (h.mv (pred_ne_c1' s a)).safe)
  rw [e] at r4
  exact ⟨⟨S2, r1.trans r2, hz2⟩, ((r1.trans r2).trans r3).trans r4⟩

/-- A token passes the loaded valves of a side. -/
theorem pass {S : Finset (VV K)} (h : AllZ S) {s : Bool} (hc : cend s ∈ S) :
    ∀ (r : ℕ) (a : Fin K), a.1 = r → (∀ b : Fin K, b.1 < r → n s b 1 ∈ S ∧ n s b 3 ∉ S ∧
      n s b 6 ∉ S) → Reach S (mv (cend s) (pred s a) S) := by
  intro r
  induction r with
  | zero =>
    intro a ha _
    rcases pred_cases s a with ⟨_, hp⟩ | ⟨b, hb, _⟩
    · rw [hp]
      unfold mv
      rw [Finset.insert_erase hc]
      exact Reach.refl h.safe.pvc
    · omega
  | succ r ih =>
    intro a ha hb
    rcases pred_cases s a with ⟨h0, _⟩ | ⟨b, hba, hp⟩
    · omega
    · rw [hp]
      have hbr : b.1 = r := by omega
      obtain ⟨hq, hx, hy⟩ := hb b (by omega)
      have h1 := ih b hbr fun b' hb' => hb b' (by omega)
      set S' := mv (cend s) (pred s b) S with hS'
      have hall : AllZ S' := h.mv (cend_not_core s)
      have hpb : pred s b ∉ S ∨ pred s b = cend s := by
        rcases pred_cases s b with ⟨_, e⟩ | ⟨d, hd, e⟩
        · exact Or.inr e
        · left; rw [e]; exact (hb d (by omega)).2.2
      have hx' : n s b 3 ∉ S' := by
        rw [hS', mem_mv]
        rintro (e | ⟨_, e⟩)
        · exact pred_ne_x s b s b e.symm
        · exact hx e
      have hq' : n s b 1 ∈ S' := mem_mv.2 (Or.inr ⟨(cend_ne s s b 1).symm, hq⟩)
      have h2 := shove hall hx' (mem_mv.2 (Or.inl rfl)) hq'
      rw [hS', mv_mv hc hpb] at h2
      have hall2 : AllZ (mv (cend s) (n s b 3) S) := h.mv (cend_not_core s)
      have h3 := carry hall2 (mem_mv.2 (Or.inl rfl)) (by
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
def stp (m : ℕ) (f : Bool → ℕ) (t : ℕ) : VV K → Bool
  | Sum.inl i => decide (i = 1)
  | Sum.inr (s, a, l) => decide ((l = 0 ∨ l = 5) ∨ (l = 1 ∧ a.1 < f s) ∨
      (l = 3 ∧ m + t ≤ a.1 + 1 ∧ s = sg (a.1 + 1 - m)))

def St (m : ℕ) (f : Bool → ℕ) (t : ℕ) : Finset (VV K) := Finset.univ.filter fun v => stp m f t v

variable {m : ℕ}

theorem mem_St {f : Bool → ℕ} {t : ℕ} {v : VV K} : v ∈ St m f t ↔ stp m f t v = true := by
  simp [St]

theorem St_allZ (f : Bool → ℕ) (t : ℕ) : AllZ (St (K := K) m f t) := by
  intro v hv
  rw [mem_St]
  rcases v with i | ⟨s, a, l⟩
  · simpa [stp, Core] using hv
  · simp only [Core] at hv
    simp [stp, hv]

theorem c_notMem_St (f : Bool → ℕ) (t : ℕ) {i : Fin 4} (hi : i ≠ 1) :
    c i ∉ St (K := K) m f t := by
  rw [mem_St]; simp [stp, hi]

theorem cend_notMem_St (f : Bool → ℕ) (t : ℕ) (s : Bool) : cend s ∉ St (K := K) m f t := by
  rcases cend_cases (K := K) s with h | h <;> rw [h] <;> exact c_notMem_St f t (by decide)

theorem AllZ.insert {S : Finset (VV K)} (h : AllZ S) (v : VV K) : AllZ (insert v S) :=
  fun x hx => Finset.mem_insert_of_mem (h x hx)

theorem mv_insert {a b : VV K} {S : Finset (VV K)} (ha : a ∉ S) :
    mv a b (insert a S) = insert b S := by
  unfold mv; rw [Finset.erase_insert ha]

/-- preparation for `pass` -/
theorem pass_hyp {s : Bool} {f : Bool → ℕ} {t r : ℕ} (hr : r ≤ f s) (hrt : r < m + t) (b : Fin K)
    (hb : b.1 < r) : n s b 1 ∈ insert (cend s) (St (K := K) m f t) ∧
      n s b 3 ∉ insert (cend s) (St (K := K) m f t) ∧
      n s b 6 ∉ insert (cend s) (St (K := K) m f t) := by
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
    (∃ Y, Reach (insert (cend s) (St (K := K) m f t)) Y ∧ n s a 0 ∉ Y) ∧
      Reach (insert (cend s) (St (K := K) m f t)) (St m f' t) := by
  have hall := (St_allZ (K := K) (m := m) f t).insert (cend s)
  have hc : cend s ∈ insert (cend s) (St (K := K) m f t) := Finset.mem_insert_self _ _
  have h3 := pass hall hc a.1 a rfl (pass_hyp ha.ge hat)
  have hall2 := hall.mv (u := cend s) (v := pred s a) (cend_not_core s)
  have hq : n s a 1 ∉ mv (cend s) (pred s a) (insert (cend s) (St (K := K) m f t)) := by
    rw [mem_mv, Finset.mem_insert, mem_St]
    rintro (e | ⟨_, e | e⟩)
    · exact pred_ne_q _ _ _ _ e.symm
    · exact cend_ne _ _ _ _ e.symm
    · simp [stp, ha] at e
  obtain ⟨⟨Y, hY, hYz⟩, h4⟩ := store hall2 (mem_mv.2 (Or.inl rfl)) hq
  refine ⟨⟨Y, h3.trans hY, hYz⟩, ?_⟩
  have hp : pred s a ∉ insert (cend s) (St (K := K) m f t) ∨ pred s a = cend s := by
    rcases pred_cases s a with ⟨_, e⟩ | ⟨d, hd, e⟩
    · exact Or.inr e
    · left; rw [e]; exact (pass_hyp ha.ge hat d (by omega)).2.2
  rw [mv_mv hc hp, mv_insert (b := n s a 1) (cend_notMem_St f t s)] at h4
  have e : insert (n s a 1) (St (K := K) m f t) = St m f' t := by
    ext v
    rw [Finset.mem_insert, mem_St, mem_St]
    rcases v with i | ⟨s', a', l⟩
    · simp [stp]
    · simp only [stp, decide_eq_true_eq, n, Sum.inr.injEq, Prod.mk.injEq]
      by_cases hl : l = 1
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
    Reach (St m f t) (insert (cend (sg t)) (St (K := K) m f (t + 1))) := by
  set s := sg t with hs
  have hall := (St_allZ (K := K) (m := m) f (t + 1)).insert (cend s)
  have hc : cend s ∈ insert (cend s) (St (K := K) m f (t + 1)) := Finset.mem_insert_self _ _
  have h3 := pass hall hc a.1 a rfl (pass_hyp (by omega) (by omega))
  have hall2 := hall.mv (u := cend s) (v := pred s a) (cend_not_core s)
  have hx0 : n s a 3 ∉ insert (cend s) (St (K := K) m f (t + 1)) := by
    rw [Finset.mem_insert, mem_St]
    rintro (e | e)
    · exact cend_ne _ _ _ _ e.symm
    · simp [stp] at e; omega
  have hx : n s a 3 ∉ mv (cend s) (pred s a) (insert (cend s) (St (K := K) m f (t + 1))) := by
    rw [mem_mv]
    rintro (e | ⟨_, e⟩)
    · exact pred_ne_x _ _ _ _ e.symm
    · exact hx0 e
  have hq : n s a 1 ∈ mv (cend s) (pred s a) (insert (cend s) (St (K := K) m f (t + 1))) := by
    rw [mem_mv, Finset.mem_insert, mem_St]
    right
    refine ⟨(cend_ne _ _ _ _).symm, Or.inr ?_⟩
    simp only [stp, decide_eq_true_eq]
    right; left; exact ⟨trivial, by omega⟩
  have h4 := shove hall2 hx (mem_mv.2 (Or.inl rfl)) hq
  have hp : pred s a ∉ insert (cend s) (St (K := K) m f (t + 1)) ∨ pred s a = cend s := by
    rcases pred_cases s a with ⟨_, e⟩ | ⟨d, hd, e⟩
    · exact Or.inr e
    · left; rw [e]; exact (pass_hyp (r := a.1) (by omega) (by omega) d (by omega)).2.2
  rw [mv_mv hc hp, mv_insert (b := n s a 3) (cend_notMem_St f (t + 1) s)] at h4
  have e : insert (n s a 3) (St (K := K) m f (t + 1)) = St m f t := by
    ext v
    rw [Finset.mem_insert, mem_St, mem_St]
    rcases v with i | ⟨s', a', l⟩
    · simp [stp]
    · simp only [stp, decide_eq_true_eq, n, Sum.inr.injEq, Prod.mk.injEq]
      by_cases hl : l = 3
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
theorem cross {S : Finset (VV K)} (h : AllZ S) (hc : ∀ i, i ≠ 1 → c i ∉ S) (s : Bool) :
    Reach (insert (cend s) S) (insert (cend (!s)) S) := by
  have key : Reach (insert (c 0) S) (insert (c 2) S) := by
    have h1 := (handoff (h.insert (c 0)) (a := c 0) (b := c 1) (d := c 2) (Or.inl E.c0)
      (Or.inr E.c2) (by simp) (Finset.mem_insert_of_mem h.cc)
      (by
        rw [Finset.mem_insert]
        rintro (e | e)
        · simp at e
        · exact hc 2 (by decide) e) (by simp [Core])
      ⟨fun s a => Or.inl (mem_mv.2 (Or.inr ⟨by simp, Finset.mem_insert_of_mem (h.z s a)⟩)),
        fun s a => Or.inr (mem_mv.2 (Or.inr ⟨by simp, Finset.mem_insert_of_mem (h.y s a)⟩)),
        Or.inr ⟨mem_mv.2 (Or.inr ⟨by simp, by simp⟩), mem_mv.2 (Or.inl rfl)⟩⟩).2
    rwa [mv_insert (hc 0 (by decide))] at h1
  cases s
  · simpa [cend] using key
  · simpa [cend] using key.symm

/-- one loaded valve less on the side `s`, one more on the other side -/
theorem transfer {s : Bool} {x y t : ℕ} (hx : x < m + t) (hy : y < m + t) (hxK : x < K)
    (hyK : y < K) :
    Reach (St (K := K) m (ff s (x + 1) y) t) (insert (cend (!s)) (St m (ff s x y) t)) ∧
      Reach (St (K := K) m (ff s (x + 1) y) t) (St m (ff s x (y + 1)) t) := by
  have hn : (!s) ≠ s := by cases s <;> simp
  have h1 := (load (K := K) (m := m) (s := s) (f := ff s x y) (f' := ff s (x + 1) y) (t := t)
    ⟨x, hxK⟩ (by simp [ff]) hx (by simp [ff]) (by simp [ff])).2
  have h2 := cross (St_allZ (K := K) (m := m) (ff s x y) t) (fun _ => c_notMem_St _ _) s
  have h3 := (load (K := K) (m := m) (s := !s) (f := ff s x y) (f' := ff s x (y + 1)) (t := t)
    ⟨y, hyK⟩ (by simp [ff]) hy (by simp [ff]) (by simp [ff])).2
  exact ⟨h1.symm.trans h2, (h1.symm.trans h2).trans h3⟩

theorem transfer_all {s : Bool} {t : ℕ} : ∀ x y : ℕ, x + y ≤ m + t → x + y ≤ K →
    Reach (St (K := K) m (ff s x y) t) (St m (ff s 0 (x + y)) t) := by
  intro x
  induction x with
  | zero =>
    intro y _ _
    rw [Nat.zero_add]
    exact Reach.refl (St_allZ _ _).safe.pvc
  | succ x ih =>
    intro y h1 h2
    have h3 := (transfer (K := K) (m := m) (s := s) (x := x) (y := y) (t := t) (by omega) (by omega)
      (by omega) (by omega)).2
    have h4 := ih (y + 1) (by omega) (by omega)
    rw [show x + (y + 1) = x + 1 + y by omega] at h4
    exact h3.trans h4

/-- the first state -/
def X (K m : ℕ) : Finset (VV K) := St m (ff true (m + 1) 0) 1

theorem phase (hm : 1 ≤ m) : ∀ t : ℕ, 1 ≤ t → m + t ≤ K + 1 → ∃ x y, 1 ≤ x ∧ x + y = m + t ∧
    Reach (X K m) (St m (ff (!sg t) x y) t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro hK
    exact ⟨m + 1, 0, by omega, by omega, Reach.refl (St_allZ _ _).safe.pvc⟩
  | succ t ht ih =>
    intro hK
    obtain ⟨x, y, _, hxy, hR⟩ := ih (by omega)
    have h1 := transfer_all (K := K) (m := m) (s := !sg t) (t := t) x y (by omega) (by omega)
    rw [hxy, ff_not (sg t) 0 (m + t)] at h1
    have hlt : m + t - 1 < K := by omega
    have h2 := extract (K := K) (m := m) (f := ff (sg t) (m + t) 0) (t := t) ⟨m + t - 1, hlt⟩
      (by simp only; omega) (by simp [ff]; omega)
    have h3 := cross (St_allZ (K := K) (m := m) (ff (sg t) (m + t) 0) (t + 1)) (fun _ => c_notMem_St _ _)
      (sg t)
    have h4 := (load (K := K) (m := m) (s := !sg t) (f := ff (sg t) (m + t) 0)
      (f' := ff (sg t) (m + t) 1) (t := t + 1) ⟨0, by omega⟩ (by simp [ff]) (by simp)
      (by simp [ff]) (by simp [ff])).2
    refine ⟨m + t, 1, by omega, by omega, ?_⟩
    rw [sg_succ, Bool.not_not]
    exact (((hR.trans h1).trans h2).trans h3).trans h4

/-- Lock `t` can be opened. -/
theorem exists_open (hm : 1 ≤ m) (t : ℕ) (ht : 1 ≤ t) (hK : m + t ≤ K) (a : Fin K)
    (ha : a.1 + 1 = m + t) : ∃ Y, Reach (X K m) Y ∧ n (sg t) a 0 ∉ Y := by
  obtain ⟨x, y, hx, hxy, hR⟩ := phase (K := K) hm t ht (by omega)
  have h0 : ∀ x' y' : ℕ, 1 ≤ x' → x' + y' = m + t → Reach (X K m) (St m (ff (!sg t) x' y') t) →
      Reach (X K m) (St m (ff (!sg t) 1 (m + t - 1)) t) := by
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
        exact (transfer (K := K) (m := m) (s := !sg t) (x := x') (y := y') (t := t) (by omega)
          (by omega) (by omega) (by omega)).2
  have h1 := h0 x y hx hxy hR
  have h2 := (transfer (K := K) (m := m) (s := !sg t) (x := 0) (y := m + t - 1) (t := t) (by omega)
    (by omega) (by omega) (by omega)).1
  rw [Bool.not_not, zero_add, ff_not (sg t) 0 (m + t - 1)] at h2
  obtain ⟨Y, hY, hYz⟩ := (load (K := K) (m := m) (s := sg t) (f := ff (sg t) (m + t - 1) 0)
    (f' := ff (sg t) (m + t) 0) (t := t) a (by simp [ff]; omega) (by omega) (by simp [ff]; omega)
    (by simp [ff])).1
  exact ⟨Y, (h1.trans h2).trans hY, hYz⟩

end Valve3

end TreeSlides

import TreeSlides.Packed

/-!
# States in which every vertex can be vacated
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace TreeSlides

open Classical

namespace RT

variable {V : Type} {B : ℕ}

theorem cnt_eq_card {t : RT V} (hg : Good t) (S : Finset V) :
    cnt S t = (t.verts.toFinset.filter (fun x => x ∈ S)).card := by
  unfold cnt
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.Nodup.filter _ hg),
    List.toFinset_filter]
  congr 1
  ext x
  simp

theorem Step.cnt_eq {t : RT V} (hg : Good t) {S S' : Finset V} (h : Step B t S S') :
    cnt S t = cnt S' t := by
  obtain ⟨_, _, a, b, hab, ha, hb, ha', hb', hx⟩ := h
  rw [cnt_eq_card hg, cnt_eq_card hg]
  have hne : a ≠ b := fun e => hb (e ▸ ha)
  have h1 : t.verts.toFinset.filter (fun x => x ∈ S') =
      insert b ((t.verts.toFinset.filter (fun x => x ∈ S)).erase a) := by
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hxb : x = b
      · exact Or.inl hxb
      · have hxa : x ≠ a := fun e => ha' (e ▸ h2)
        exact Or.inr ⟨hxa, h1, (hx x h1 hxa hxb).2 h2⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨hab.mem.2, hb'⟩
      · exact ⟨h2, (hx x h2 h1 (fun e => hb (e ▸ h3))).1 h3⟩
  rw [h1, Finset.card_insert_of_notMem (by simp [hb]), Finset.card_erase_of_mem]
  · have : 0 < (t.verts.toFinset.filter (fun x => x ∈ S)).card :=
      Finset.card_pos.2 ⟨a, by simp [ha, hab.mem.1]⟩
    omega
  · simp [ha, hab.mem.1]

theorem W.cnt_eq {t : RT V} (hg : Good t) {m : ℕ} {S S' : Finset V} (h : W B t m S S') :
    cnt S t = cnt S' t := by
  induction h with
  | nil _ h2 => exact h2.cnt_eq
  | step h1 _ ih => exact (h1.cnt_eq hg).trans ih

/-- slides, and changes at the root -/
def GStep (B : ℕ) (t : RT V) (S S' : Finset V) : Prop :=
  ok B S t ∧ ok B S' t ∧ (Step B t S S' ∨ ∀ x ∈ t.verts, x ≠ t.root → (x ∈ S ↔ x ∈ S'))

theorem GStep.symm {t : RT V} {S S' : Finset V} (h : GStep B t S S') : GStep B t S' S :=
  ⟨h.2.1, h.1, h.2.2.imp Step.symm fun h x hx hn => (h x hx hn).symm⟩

theorem GStep.proj {v : V} {L : List (RT V)} (hg : Good (node v L)) {S S' : Finset V}
    (h : GStep B (node v L) S S') {c : RT V} (hc : c ∈ L) : GStep B c S S' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(ok_node.1 h1).1 c hc, (ok_node.1 h2).1 c hc, ?_⟩
  have hE : Eqv c S S' → Step B c S S' ∨ ∀ x ∈ c.verts, x ≠ c.root → (x ∈ S ↔ x ∈ S') :=
    fun h => Or.inr fun x hx _ => h x hx
  rcases h3 with h3 | h3
  · rcases step_cases hg h3 with ⟨c₀, _, hs, _, ho⟩ | ⟨c₀, _, _, _, _, _, ho, hr⟩ |
      ⟨c₀, _, _, _, _, _, ho, hr⟩
    · by_cases e : c = c₀
      · subst e; exact Or.inl hs
      · exact hE (ho c hc e)
    · by_cases e : c = c₀
      · subst e; exact Or.inr hr
      · exact hE (ho c hc e)
    · by_cases e : c = c₀
      · subst e; exact Or.inr hr
      · exact hE (ho c hc e)
  · exact Or.inr fun x hx _ =>
      h3 x (mem_verts_node.2 (Or.inr ⟨c, hc, hx⟩)) (hg.ne hc hx)

def Conn (B : ℕ) (t : RT V) : Finset V → Finset V → Prop := Relation.ReflTransGen (GStep B t)

theorem Conn.symm {t : RT V} {S S' : Finset V} (h : Conn B t S S') : Conn B t S' S := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact Relation.ReflTransGen.head h2.symm ih

theorem Conn.proj {v : V} {L : List (RT V)} (hg : Good (node v L)) {S S' : Finset V}
    (h : Conn B (node v L) S S') {c : RT V} (hc : c ∈ L) : Conn B c S S' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact Relation.ReflTransGen.tail ih (h2.proj hg hc)

theorem W.conn {t : RT V} {m : ℕ} {S S' : Finset V} (h : W B t m S S') : Conn B t S S' := by
  induction h with
  | nil h1 h2 =>
    exact Relation.ReflTransGen.single ⟨h1, h2.ok_iff.1 h1, Or.inr fun x hx _ => h2 x hx⟩
  | step h1 _ ih => exact Relation.ReflTransGen.head ⟨h1.1, h1.2.1, Or.inl h1⟩ ih

variable [LinearOrder V] (B)

/-- enough tokens in every subtree -/
def fat (S : Finset V) : RT V → Prop
  | node v L => (∀ c, (_ : c ∈ L) → fat S c) ∧ need B (node v L) ≤ cnt S (node v L)
termination_by t => sizeOf t

variable {B}

theorem fat_node {S : Finset V} {v : V} {L : List (RT V)} :
    fat B S (node v L) ↔ (∀ c ∈ L, fat B S c) ∧ need B (node v L) ≤ cnt S (node v L) := by
  rw [fat]

theorem fat.need_le {S : Finset V} {t : RT V} (h : fat B S t) : need B t ≤ cnt S t := by
  cases t; exact (fat_node.1 h).2

/-- With enough tokens in every subtree and exactly the least number of tokens in `t`, the static
value is at most the actual value. -/
theorem fat.tau_le {S : Finset V} {t : RT V} : fat B S t → cnt S t = need B t →
    tau B t ≤ val S t := by
  induction t using ind with
  | h v L ih =>
    intro hf hc
    rw [fat_node] at hf
    rw [tau_node]
    by_cases hfit : Fits B L (tau B)
    · rw [if_pos hfit]
      have hd : dd B L = 0 := (dd_eq_zero_iff B).2 hfit
      rw [cnt_node, need_node, hd] at hc
      have hle : (L.map (need B)).sum ≤ (L.map (cnt S)).sum :=
        List.sum_le_sum fun c hcL => (hf.1 c hcL).need_le
      have hv : v ∉ S := by
        intro hv
        rw [if_pos hv] at hc
        omega
      rw [if_neg hv] at hc
      rw [val_node, if_neg hv]
      refine Nat.add_le_add_left (lmax_mono fun c hcL => ih c hcL (hf.1 c hcL) ?_) 1
      by_contra hne
      have := sum_lt_of_le (f := need B) (g := cnt S) (fun c hcL => (hf.1 c hcL).need_le) hcL
        (lt_of_le_of_ne (hf.1 c hcL).need_le (Ne.symm hne))
      omega
    · rw [if_neg hfit]; exact Nat.zero_le _

/-- The uncovered static values are bounded by the actual values. -/
theorem fits_adm {S : Finset V} {L : List (RT V)} (hf : ∀ c ∈ L, fat B S c)
    (h : Fits B L (val S)) : adm B L (fun c => cnt S c - need B c) := by
  refine Fits.mono h fun c hc => ?_
  by_cases h0 : cnt S c - need B c = 0
  · rw [if_pos h0]
    have := (hf c hc).need_le
    exact (hf c hc).tau_le (by omega)
  · rw [if_neg h0]; exact Nat.zero_le _

/-- If every child has enough tokens and the root is free, the tree has at least `need` tokens. -/
theorem fat_free {S : Finset V} {v : V} {L : List (RT V)} (hg : Good (node v L))
    (hf : ∀ c ∈ L, fat B S c) (hok : ok B S (node v L)) (hv : v ∉ S) :
    need B (node v L) ≤ cnt S (node v L) := by
  have hfit : Fits B L (val S) := (ok_node.1 hok).2.resolve_left hv
  have h1 := dd_le_sum B hg.nodup hg.inj (fits_adm hf hfit)
  have h2 : (L.map fun c => cnt S c - need B c).sum + (L.map (need B)).sum = (L.map (cnt S)).sum := by
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro c hc
    have := (hf c hc).need_le
    omega
  rw [need_node, cnt_node, if_neg hv]
  omega

/-- A cover from which every vertex can be vacated by slides and changes at the root has enough
tokens in every subtree; the form used for the induction over subtrees. -/
theorem fat_of_conn {t : RT V} : Good t → ∀ S, ok B S t →
    (∀ x ∈ t.verts, ∃ S', Conn B t S S' ∧ x ∉ S') → fat B S t := by
  induction t using ind with
  | h v L ih =>
    intro hg S hok hx
    have hch : ∀ S', ok B S' (node v L) → Conn B (node v L) S S' → ∀ c ∈ L, fat B S' c := by
      intro S' hok' hC c hc
      refine ih c hc (hg.kid hc) S' ((ok_node.1 hok').1 c hc) ?_
      intro x hxc
      obtain ⟨S₁, hC₁, hx₁⟩ := hx x (mem_verts_node.2 (Or.inr ⟨c, hc, hxc⟩))
      exact ⟨S₁, Conn.proj hg (Relation.ReflTransGen.trans hC.symm hC₁) hc, hx₁⟩
    rw [fat_node]
    refine ⟨hch S hok Relation.ReflTransGen.refl, ?_⟩
    obtain ⟨S₀, hC₀, hv₀⟩ := hx v (mem_verts_node.2 (Or.inl rfl))
    have hok₀ : ok B S₀ (node v L) := by
      rcases Relation.ReflTransGen.cases_tail hC₀ with h | ⟨_, _, h⟩
      · rw [h]; exact hok
      · exact h.2.1
    have h0 := fat_free hg (hch S₀ hok₀ hC₀) hok₀ hv₀
    have key : ∀ S', Conn B (node v L) S₀ S' → need B (node v L) ≤ cnt S' (node v L) := by
      intro S' h
      induction h with
      | refl => exact h0
      | @tail S₁ S₂ hC₁ h2 ih2 =>
        obtain ⟨h3, h4, h5⟩ := h2
        rcases h5 with h5 | h5
        · rw [← h5.cnt_eq hg]; exact ih2
        · by_cases hv : v ∈ S₂
          · refine le_trans ih2 ?_
            rw [cnt_node, cnt_node, if_pos hv]
            have : L.map (cnt S₁) = L.map (cnt S₂) := by
              apply List.map_congr_left
              intro c hc
              apply Eqv.cnt_eq
              intro x hxc
              exact h5 x (mem_verts_node.2 (Or.inr ⟨c, hc, hxc⟩)) (hg.ne hc hxc)
            rw [this]
            split <;> omega
          · exact fat_free hg (hch S₂ h4 ((hC₀.trans hC₁).tail ⟨h3, h4, Or.inr h5⟩)) h4 hv
    exact key S hC₀.symm

variable (B)

omit [LinearOrder V] in
/-- every vertex is vacated in some reachable state -/
def NR (t : RT V) (S : Finset V) : Prop :=
  ok B S t ∧ ∀ x ∈ t.verts, ∃ m S', W B t m S S' ∧ x ∉ S'

variable {B}

omit [LinearOrder V] in
theorem NR.of_W {t : RT V} {S S' : Finset V} (h : NR B t S) {m : ℕ} (hW : W B t m S S') :
    NR B t S' := by
  refine ⟨hW.ok_right, fun x hx => ?_⟩
  obtain ⟨n, S₁, h1, h2⟩ := h.2 x hx
  exact ⟨m + n, S₁, hW.symm.trans h1, h2⟩

/-- A state in which every vertex can be vacated has enough tokens in every subtree. -/
theorem NR.fat {t : RT V} (hg : Good t) {S : Finset V} (h : NR B t S) : fat B S t :=
  fat_of_conn hg S h.1 fun x hx => by
    obtain ⟨m, S', h1, h2⟩ := h.2 x hx
    exact ⟨S', h1.conn, h2⟩

/-- If every vertex can be vacated and the root is occupied, some slide of the root is possible for
the vector `g` of surpluses of the children. -/
theorem NR.free {v : V} {L : List (RT V)} (hg : Good (node v L)) {g : RT V → ℕ} {S : Finset V}
    (h : NR B (node v L) S) (hv : v ∈ S) (hc : ∀ c ∈ L, cnt S c = need B c + g c) : Free B L g := by
  obtain ⟨m, S', hW, hv'⟩ := h.2 v (mem_verts_node.2 (Or.inl rfl))
  induction hW with
  | nil _ h2 => exact absurd (((eqv_node.1 h2).1).1 hv) hv'
  | @step m S S₁ S₂ h1 _ ih =>
    rcases step_cases hg h1 with ⟨c₀, hc₀, hs, hvv, ho⟩ | ⟨c₀, hc₀, _, _, hv₁, _, ho, _⟩ |
      ⟨c₀, hc₀, _, _, hv₁, _, _, _⟩
    · refine ih (h.of_W (W.one h1)) (hvv.1 hv) ?_ hv'
      intro c hcL
      rw [← hc c hcL]
      by_cases e : c = c₀
      · subst e; exact (hs.cnt_eq (hg.kid hcL)).symm
      · exact (ho c hcL e).cnt_eq.symm
    · refine Or.inr ⟨c₀, hc₀, ?_⟩
      have hfit : Fits B L (val S₁) := (ok_node.1 h1.2.1).2.resolve_left hv₁
      have hfat := (fat_node.1 (h.fat hg)).1
      refine Fits.mono hfit fun c hcL => ?_
      by_cases h0 : inc g c₀ c = 0
      · rw [if_pos h0]
        have hne : c ≠ c₀ := by rintro rfl; simp [inc] at h0
        have hg0 : g c = 0 := by simpa [inc, hne] using h0
        rw [← (ho c hcL hne).val_eq]
        exact (hfat c hcL).tau_le (by rw [hc c hcL, hg0]; rfl)
      · rw [if_neg h0]; exact Nat.zero_le _
    · exact absurd hv hv₁

end RT

end TreeSlides

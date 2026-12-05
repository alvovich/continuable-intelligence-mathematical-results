import TreeSlides.Fill

/-!
# Canonical packed states: insertion and removal at the root, normalisation
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace TreeSlides

open Classical

namespace RT

variable {V : Type} [LinearOrder V] (B : ℕ)

omit [LinearOrder V] in
theorem Good.inj {v : V} {L : List (RT V)} (h : Good (node v L)) : Inj L :=
  fun _ hc _ hc' hr => h.eq_of_root hc hc' hr

/-- `S` is the canonical state of `t` with `n` tokens -/
def Kan : RT V → ℕ → Finset V → Prop
  | node v L, n, S => (v ∈ S ↔ (L.map (need B)).sum < n) ∧
      ∀ c, (_ : c ∈ L) → Kan c (need B c + gs B L (n - 1 - (L.map (need B)).sum) c) S
termination_by t => sizeOf t

/-- the children are canonical, with the vector `g` of surpluses -/
def Sides (L : List (RT V)) (g : RT V → ℕ) (S : Finset V) : Prop :=
  ∀ c ∈ L, Kan B c (need B c + g c) S

variable {B}

theorem kan_node {v : V} {L : List (RT V)} {n : ℕ} {S : Finset V} : Kan B (node v L) n S ↔
    (v ∈ S ↔ (L.map (need B)).sum < n) ∧
      Sides B L (gs B L (n - 1 - (L.map (need B)).sum)) S := by
  rw [Kan]; rfl

theorem Kan.congr {t : RT V} : ∀ {n : ℕ} {S S' : Finset V}, Kan B t n S → Eqv t S S' →
    Kan B t n S' := by
  induction t using ind with
  | h v L ih =>
    intro n S S' h he
    rw [eqv_node] at he
    rw [kan_node] at h ⊢
    exact ⟨he.1.symm.trans h.1, fun c hc => ih c hc (h.2 c hc) (he.2 c hc)⟩

theorem Kan.unique {t : RT V} : ∀ {n : ℕ} {S S' : Finset V}, Kan B t n S → Kan B t n S' →
    Eqv t S S' := by
  induction t using ind with
  | h v L ih =>
    intro n S S' h h'
    rw [kan_node] at h h'
    rw [eqv_node]
    exact ⟨h.1.trans h'.1.symm, fun c hc => ih c hc (h.2 c hc) (h'.2 c hc)⟩

theorem cap_sum (L : List (RT V)) :
    (L.map (cap B)).sum + (L.map (need B)).sum = (L.map size).sum := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have := need_lt_size B c
    simp only [List.map_cons, List.sum_cons, cap] at ih ⊢
    omega

/-- The canonical state with `n` tokens, `need ≤ n ≤ size`, is a cover with `n` tokens; it occupies
the root if `need < n`, and its value is at most the static value. -/
theorem Kan.spec {t : RT V} : Good t → ∀ {n : ℕ} {S : Finset V}, need B t ≤ n → n ≤ size t →
    Kan B t n S → ok B S t ∧ cnt S t = n ∧ (need B t < n → t.root ∈ S) ∧ val S t ≤ tau B t := by
  induction t using ind with
  | h v L ih =>
    intro hg n S h1 h2 hk
    rw [kan_node] at hk
    obtain ⟨hv, hs⟩ := hk
    rw [need_node] at h1
    rw [size_node] at h2
    have hcs := cap_sum (B := B) L
    set N := (L.map (need B)).sum with hN
    have hch : ∀ c ∈ L, ok B S c ∧ cnt S c = need B c + gs B L (n - 1 - N) c ∧
        (need B c < need B c + gs B L (n - 1 - N) c → c.root ∈ S) ∧ val S c ≤ tau B c := by
      intro c hc
      have hle := gs_le_cap B hg.nodup (n - 1 - N) c
      have := need_lt_size B c
      exact ih c hc (hg.kid hc) (Nat.le_add_right _ _) (by unfold cap at hle; omega) (hs c hc)
    have hsum : (L.map (cnt S)).sum = N + (n - 1 - N) := by
      rw [List.map_congr_left (fun c hc => (hch c hc).2.1), List.sum_map_add,
        gs_sum B hg.nodup (by omega)]
    have hfit : v ∉ S → Fits B L (tau B) ∧ n = N := by
      intro hvS
      have hn : ¬ N < n := fun h => hvS (hv.2 h)
      exact ⟨(dd_eq_zero_iff B).1 (by omega), by omega⟩
    refine ⟨ok_node.2 ⟨fun c hc => (hch c hc).1, ?_⟩, ?_, ?_, ?_⟩
    · by_cases hvS : v ∈ S
      · exact Or.inl hvS
      · exact Or.inr ((hfit hvS).1.mono fun c hc => (hch c hc).2.2.2)
    · rw [cnt_node, hsum]
      by_cases hvS : v ∈ S
      · have := hv.1 hvS
        simp only [hvS, if_true]; omega
      · have := (hfit hvS).2
        simp only [hvS, if_false]; omega
    · intro hlt
      rw [need_node] at hlt
      exact hv.2 (by omega)
    · rw [val_node]
      by_cases hvS : v ∈ S
      · simp [hvS]
      · rw [if_neg hvS, tau_node, if_pos (hfit hvS).1]
        exact Nat.add_le_add_left (lmax_mono fun c hc => (hch c hc).2.2.2) 1

theorem Sides.spec {v : V} {L : List (RT V)} (hg : Good (node v L)) {g : RT V → ℕ} {S : Finset V}
    (hc : ∀ c ∈ L, g c ≤ cap B c) (hs : Sides B L g S) {c : RT V} (hcL : c ∈ L) :
    ok B S c ∧ cnt S c = need B c + g c ∧ (g c ≠ 0 → c.root ∈ S) ∧
      val S c ≤ if g c = 0 then tau B c else 0 := by
  have h1 := hc c hcL
  have h2 := need_lt_size B c
  obtain ⟨a1, a2, a3, a4⟩ := Kan.spec (hg.kid hcL) (Nat.le_add_right _ _)
    (by unfold cap at h1; omega) (hs c hcL)
  refine ⟨a1, a2, fun h => a3 (by omega), ?_⟩
  by_cases h0 : g c = 0
  · rw [if_pos h0]; exact a4
  · rw [if_neg h0]
    have := a3 (by omega)
    cases c with
    | node w M =>
      rw [val_node, if_pos (show w ∈ S from this)]

theorem Sides.fits {v : V} {L : List (RT V)} (hg : Good (node v L)) {g : RT V → ℕ} {S : Finset V}
    (hc : ∀ c ∈ L, g c ≤ cap B c) (hs : Sides B L g S) (ha : adm B L g) : Fits B L (val S) :=
  Fits.mono ha fun _ hcL => (hs.spec hg hc hcL).2.2.2

theorem Sides.ok_of_mem {v : V} {L : List (RT V)} (hg : Good (node v L)) {g : RT V → ℕ}
    {S : Finset V} (hc : ∀ c ∈ L, g c ≤ cap B c) (hs : Sides B L g S) (hv : v ∈ S) :
    ok B S (node v L) :=
  ok_node.2 ⟨fun _ hcL => (hs.spec hg hc hcL).1, Or.inl hv⟩

theorem Sides.ok_of_adm {v : V} {L : List (RT V)} (hg : Good (node v L)) {g : RT V → ℕ}
    {S : Finset V} (hc : ∀ c ∈ L, g c ≤ cap B c) (hs : Sides B L g S) (ha : adm B L g) :
    ok B S (node v L) :=
  ok_node.2 ⟨fun _ hcL => (hs.spec hg hc hcL).1, Or.inr (hs.fits hg hc ha)⟩

variable (B)

/-- insertion at the root -/
def Ins (t : RT V) : Prop := ∀ (n : ℕ) (S : Finset V), need B t ≤ n → n < size t → Kan B t n S →
  ∃ S', W B t (size t) S S' ∧ t.root ∉ S' ∧ Kan B t (n + 1) (insert t.root S')

/-- removal at the root -/
def Rem (t : RT V) : Prop := ∀ (n : ℕ) (S : Finset V), need B t < n → n ≤ size t → Kan B t n S →
  ∃ S', W B t (size t) (S.erase t.root) S' ∧ Kan B t (n - 1) S'

variable {B}

omit [LinearOrder V] in
theorem inc_le {g : RT V → ℕ} {A : RT V} {L : List (RT V)} {f : RT V → ℕ} (h : ∀ c ∈ L, g c ≤ f c)
    (hA : g A < f A) : ∀ c ∈ L, inc g A c ≤ f c := by
  intro c hc
  unfold inc
  split
  · rename_i e; subst e; exact hA
  · exact h c hc

omit [LinearOrder V] in
theorem dec_le {g : RT V → ℕ} {A : RT V} {L : List (RT V)} {f : RT V → ℕ} (h : ∀ c ∈ L, g c ≤ f c) :
    ∀ c ∈ L, dec g A c ≤ f c := by
  intro c hc
  have := h c hc
  unfold dec
  split <;> omega

/-- The root slides into the child `A`. -/
theorem openRoot {v : V} {L : List (RT V)} (hg : Good (node v L)) {g : RT V → ℕ} {S : Finset V}
    (hc : ∀ c ∈ L, g c ≤ cap B c) (hs : Sides B L g S) (hv : v ∈ S) {A : RT V} (hA : A ∈ L)
    (hgA : g A < cap B A) (ha : adm B L (inc g A)) (hI : Ins B A) :
    ∃ S', W B (node v L) (size A + 1) S S' ∧ v ∉ S' ∧ Sides B L (inc g A) S' := by
  obtain ⟨S₁, hW, hr, hk⟩ := hI _ S (Nat.le_add_right _ _) (by unfold cap at hgA; omega) (hs A hA)
  have hW' := hW.lift hg hA S (Eqv.refl _ _) hv (fun c hcL => (hs.spec hg hc hcL).1)
  set R := patch A S S₁ with hR
  have hvR : v ∈ R := (mem_patch_of_notMem (hg.notMem hA)).2 hv
  have hrR : A.root ∉ R := fun h => hr ((mem_patch_of_mem (root_mem A)).1 h)
  have hvA : A.root ≠ v := hg.ne hA (root_mem A)
  set S' := insert A.root (R.erase v) with hS'
  have e1 : Eqv A S' (insert A.root S₁) := by
    intro x hx
    rw [hS', Finset.mem_insert, Finset.mem_insert, Finset.mem_erase, hR, mem_patch_of_mem hx]
    simp [hg.ne hA hx]
  have e2 : ∀ c ∈ L, c ≠ A → Eqv c S S' := by
    intro c hcL hne x hx
    have hxA : x ∉ A.verts := fun h => hne (hg.eq_of_mem hcL hA hx h)
    have hxr : x ≠ A.root := fun h => hxA (h ▸ root_mem A)
    rw [hS', Finset.mem_insert, Finset.mem_erase, hR, mem_patch_of_notMem hxA]
    simp [hg.ne hcL hx, hxr]
  have hs' : Sides B L (inc g A) S' := by
    intro c hcL
    by_cases hcA : c = A
    · subst hcA
      have : inc g c c = g c + 1 := by simp [inc]
      rw [this, ← add_assoc]
      exact hk.congr e1.symm
    · have : inc g A c = g c := by simp [inc, hcA]
      rw [this]
      exact (hs c hcL).congr (e2 c hcL hcA)
  have hvS' : v ∉ S' := by
    rw [hS', Finset.mem_insert, Finset.mem_erase]
    simp [Ne.symm hvA]
  refine ⟨S', hW'.trans (W.one ?_), hvS', hs'⟩
  refine ⟨hW'.ok_right, hs'.ok_of_adm hg (inc_le hc hgA) ha, v, A.root, Adj.down hA, hvR, hrR,
    hvS', by simp [hS'], ?_⟩
  intro x _ hxv hxA
  rw [hS', Finset.mem_insert, Finset.mem_erase]
  simp [hxv, hxA]

/-- The root is refilled from the child `C`. -/
theorem closeRoot {v : V} {L : List (RT V)} (hg : Good (node v L)) {g : RT V → ℕ} {S : Finset V}
    (hc : ∀ c ∈ L, g c ≤ cap B c) (hs : Sides B L g S) (hv : v ∉ S) (ha : adm B L g) {C : RT V}
    (hC : C ∈ L) (hgC : 1 ≤ g C) (hI : Rem B C) :
    ∃ S', W B (node v L) (size C + 1) S S' ∧ v ∈ S' ∧ Sides B L (dec g C) S' := by
  have hcap := hc C hC
  have hlt := need_lt_size B C
  obtain ⟨S₁, hW, hk⟩ := hI _ S (by omega) (by unfold cap at hcap; omega) (hs C hC)
  have hvC : C.root ≠ v := hg.ne hC (root_mem C)
  have hrS : C.root ∈ S := (hs.spec hg hc hC).2.2.1 (by omega)
  set R := insert v (S.erase C.root) with hR
  have hvR : v ∈ R := by simp [hR]
  have e1 : Eqv C R (S.erase C.root) := by
    intro x hx
    rw [hR, Finset.mem_insert]
    simp [hg.ne hC hx]
  have e2 : ∀ c ∈ L, c ≠ C → Eqv c S R := by
    intro c hcL hne x hx
    have hxr : x ≠ C.root := fun h => hne (hg.eq_of_mem hcL hC hx (h ▸ root_mem C))
    rw [hR, Finset.mem_insert, Finset.mem_erase]
    simp [hg.ne hcL hx, hxr]
  have hokR : ∀ c ∈ L, ok B R c := by
    intro c hcL
    by_cases hcC : c = C
    · subst hcC; exact e1.ok_iff.2 hW.ok_left
    · exact (e2 c hcL hcC).ok_iff.1 (hs.spec hg hc hcL).1
  have hW' := hW.lift hg hC R e1 hvR hokR
  have hstep : Step B (node v L) S R := by
    refine ⟨hs.ok_of_adm hg hc ha, ok_node.2 ⟨hokR, Or.inl hvR⟩, C.root, v, Adj.up hC, hrS, hv, ?_,
      hvR, ?_⟩
    · rw [hR, Finset.mem_insert]; simp [hvC]
    · intro x _ hxC hxv
      rw [hR, Finset.mem_insert, Finset.mem_erase]
      simp [hxC, hxv]
  refine ⟨patch C R S₁, ((W.one hstep).trans hW').mono (by omega),
    (mem_patch_of_notMem (hg.notMem hC)).2 hvR, ?_⟩
  intro c hcL
  by_cases hcC : c = C
  · subst hcC
    have : need B c + dec g c c = need B c + g c - 1 := by simp [dec]; omega
    rw [this]
    exact hk.congr fun x hx => (mem_patch_of_mem hx).symm
  · have : dec g C c = g c := by simp [dec, hcC]
    rw [this]
    refine (hs c hcL).congr ((e2 c hcL hcC).trans ?_)
    intro x hx
    rw [mem_patch_of_notMem]
    exact fun h => hcC (hg.eq_of_mem hcL hC hx h)

omit [LinearOrder V] in
theorem size_lt_of_mem {v : V} {L : List (RT V)} {c : RT V} (hc : c ∈ L) :
    size c + 1 ≤ size (node v L) := by
  rw [size_node]
  have := List.single_le_sum (l := L.map size) (by simp) (size c) (List.mem_map_of_mem hc)
  omega

omit [LinearOrder V] in
theorem size_add_le {v : V} {L : List (RT V)} (hL : L.Nodup) {A C : RT V} (hA : A ∈ L) (hC : C ∈ L)
    (hne : A ≠ C) : size A + size C + 1 ≤ size (node v L) := by
  rw [size_node]
  have hp := (List.perm_cons_erase hA).map size
  rw [hp.sum_eq, List.map_cons, List.sum_cons]
  have hC' : C ∈ L.erase A := (hL.mem_erase_iff).2 ⟨hne.symm, hC⟩
  have := List.single_le_sum (l := (L.erase A).map size) (by simp) (size C) (List.mem_map_of_mem hC')
  omega

/-- Insertion and removal at the root, each in at most `size t` slides. -/
theorem ins_rem (t : RT V) : Good t → Ins B t ∧ Rem B t := by
  induction t using ind with
  | h v L ih =>
    intro hg
    have hcs := cap_sum (B := B) L
    have hcap : ∀ j, ∀ c ∈ L, gs B L j c ≤ cap B c := fun j c _ => gs_le_cap B hg.nodup j c
    constructor
    · intro n S h1 h2 hk
      have hok := (hk.spec hg h1 h2.le).1
      rw [kan_node] at hk
      obtain ⟨hv, hs⟩ := hk
      rw [need_node] at h1
      rw [size_node] at h2
      set N := (L.map (need B)).sum with hN
      by_cases hvS : v ∈ S
      · have hn := hv.1 hvS
        obtain ⟨A, hA, he⟩ := gs_succ B (L := L) (j := n - 1 - N) (by omega)
        have hadm : adm B L (inc (gs B L (n - 1 - N)) A) := by
          rw [← he]; exact (adm_gs_iff B).2 (by omega)
        have hlt : gs B L (n - 1 - N) A < cap B A := by
          have := hcap (n - 1 - N + 1) A hA
          rw [he] at this
          simpa [inc] using this
        obtain ⟨S', hW, hv', hs'⟩ := openRoot hg (hcap _) hs hvS hA hlt hadm (ih A hA (hg.kid hA)).1
        refine ⟨S', hW.mono (size_lt_of_mem hA), hv', ?_⟩
        rw [kan_node]
        refine ⟨by simp; omega, ?_⟩
        rw [show n + 1 - 1 - N = n - 1 - N + 1 by omega, he]
        intro c hcL
        refine (hs' c hcL).congr ?_
        intro x hx
        simp [hg.ne hcL hx]
      · have hn : ¬ N < n := fun h => hvS (hv.2 h)
        refine ⟨S, W.nil hok (Eqv.refl _ _), hvS, ?_⟩
        rw [kan_node]
        refine ⟨by simp; omega, ?_⟩
        rw [show n + 1 - 1 - N = n - 1 - N by omega]
        intro c hcL
        refine (hs c hcL).congr ?_
        intro x hx
        simp [hg.ne hcL hx]
    · intro n S h1 h2 hk
      rw [kan_node] at hk
      obtain ⟨hv, hs⟩ := hk
      rw [need_node] at h1
      rw [size_node] at h2
      set N := (L.map (need B)).sum with hN
      have hs0 : Sides B L (gs B L (n - 1 - N)) (S.erase v) := by
        intro c hcL
        refine (hs c hcL).congr ?_
        intro x hx
        simp [hg.ne hcL hx]
      have hadm : adm B L (gs B L (n - 1 - N)) := (adm_gs_iff B).2 (by omega)
      by_cases hj : n - 1 - N = 0
      · refine ⟨S.erase v, W.nil (hs0.ok_of_adm hg (hcap _) hadm) (Eqv.refl _ _), ?_⟩
        rw [kan_node]
        refine ⟨by simp; omega, ?_⟩
        rw [show n - 1 - 1 - N = n - 1 - N by omega]
        exact hs0
      · obtain ⟨C, hC, he⟩ := gs_succ B (L := L) (j := n - 1 - N - 1) (by omega)
        rw [show n - 1 - N - 1 + 1 = n - 1 - N by omega] at he
        have hgC : 1 ≤ gs B L (n - 1 - N) C := by rw [he]; simp [inc]
        obtain ⟨S', hW, hv', hs'⟩ := closeRoot hg (hcap _) hs0 (by simp) hadm hC hgC
          (ih C hC (hg.kid hC)).2
        refine ⟨S', hW.mono (size_lt_of_mem hC), ?_⟩
        rw [kan_node]
        refine ⟨by simp only [hv', true_iff]; omega, ?_⟩
        rw [show n - 1 - 1 - N = n - 1 - N - 1 by omega]
        have hd : dec (gs B L (n - 1 - N)) C = gs B L (n - 1 - N - 1) := by
          rw [he]; funext c; unfold dec inc; split <;> simp
        rw [← hd]
        exact hs'

/-- Normalisation at an occupied root. -/
theorem norm {v : V} {L : List (RT V)} (hg : Good (node v L)) {j : ℕ}
    (hj : j ≤ (L.map (cap B)).sum) : ∀ (δ : ℕ) (g : RT V → ℕ) (S : Finset V),
    (L.map fun c => g c - gs B L j c).sum ≤ δ → (∀ c ∈ L, g c ≤ cap B c) → Sides B L g S → v ∈ S →
    Free B L g → (L.map g).sum = j →
    ∃ S', W B (node v L) (δ * (size (node v L) + 1)) S S' ∧ v ∈ S' ∧ Sides B L (gs B L j) S' := by
  intro δ
  induction δ with
  | zero =>
    intro g S hd hc hs hv hf hsum
    by_cases hne : ∃ c ∈ L, g c ≠ gs B L j c
    · obtain ⟨A, hA, C, hC, h1, h2, _⟩ := exchange B hg.nodup hg.inj hf hj hsum hne
      have := List.single_le_sum (l := L.map fun c => g c - gs B L j c) (by simp) _
        (List.mem_map_of_mem hC)
      omega
    · push Not at hne
      refine ⟨S, W.nil (hs.ok_of_mem hg hc hv) (Eqv.refl _ _), hv, fun c hcL => ?_⟩
      rw [← hne c hcL]; exact hs c hcL
  | succ δ ih =>
    intro g S hd hc hs hv hf hsum
    by_cases hne : ∃ c ∈ L, g c ≠ gs B L j c
    · obtain ⟨A, hA, C, hC, h1, h2, hadm⟩ := exchange B hg.nodup hg.inj hf hj hsum hne
      have hAC : A ≠ C := by rintro rfl; omega
      have hgA : g A < cap B A := lt_of_lt_of_le h1 (gs_le_cap B hg.nodup j A)
      obtain ⟨S₁, hW₁, hv₁, hs₁⟩ := openRoot hg hc hs hv hA hgA hadm (ins_rem A (hg.kid hA)).1
      have hgC : inc g A C = g C := by simp [inc, hAC.symm]
      obtain ⟨S₂, hW₂, hv₂, hs₂⟩ := closeRoot hg (inc_le hc hgA) hs₁ hv₁ hadm hC
        (by rw [hgC]; omega) (ins_rem C (hg.kid hC)).2
      have hval : ∀ c, dec (inc g A) C c = if c = C then g c - 1 else if c = A then g c + 1 else g c := by
        intro c
        unfold dec inc
        by_cases e1 : c = C
        · subst e1; simp [hAC.symm]
        · simp [e1]
      have hlt : (L.map fun c => dec (inc g A) C c - gs B L j c).sum <
          (L.map fun c => g c - gs B L j c).sum := by
        refine sum_lt_of_le (A := C) ?_ hC ?_
        · intro c _
          rw [hval]
          by_cases e1 : c = C
          · rw [if_pos e1]; omega
          · by_cases e2 : c = A
            · subst e2; rw [if_neg e1, if_pos rfl]; omega
            · rw [if_neg e1, if_neg e2]
        · rw [hval, if_pos rfl]; omega
      have hsum' : (L.map (dec (inc g A) C)).sum = j := by
        have e1 : (L.map fun c => dec (inc g A) C c + if c = C then 1 else 0).sum =
            (L.map fun c => g c + if c = A then 1 else 0).sum := by
          congr 1
          apply List.map_congr_left
          intro c _
          rw [hval]
          by_cases e1 : c = C
          · subst e1; simp [hAC.symm]; omega
          · by_cases e2 : c = A
            · simp [e2, hAC]
            · simp [e1, e2]
        have e3 : ∀ D ∈ L, (L.map fun c => if c = D then 1 else 0).sum = 1 := by
          intro D hD
          have h1 := sum_count hg.nodup [D] (by simpa using hD)
          have h2 : (fun c => if c = D then 1 else 0) = fun c : RT V => [D].count c := by
            funext c
            by_cases h : c = D
            · simp [h]
            · simp [h, Ne.symm h]
          rw [h2, h1]; rfl
        rw [List.sum_map_add, List.sum_map_add, e3 A hA, e3 C hC] at e1
        have e4 : (L.map fun c => g c).sum = j := hsum
        have e5 : (L.map fun c => dec (inc g A) C c).sum = j := by
          rw [← hsum]; exact Nat.add_right_cancel e1
        exact e5
      have hf' : Free B L (dec (inc g A) C) := by
        refine Or.inr ⟨C, hC, ?_⟩
        refine adm.mono hadm fun c _ => ?_
        by_cases e1 : c = C
        · subst e1
          simp only [inc, dec, if_true, if_neg hAC.symm]
          omega
        · simp only [inc, dec, if_neg e1, le_refl]
      obtain ⟨S₃, hW₃, hv₃, hs₃⟩ := ih (dec (inc g A) C) S₂ (by omega) (dec_le (inc_le hc hgA)) hs₂ hv₂ hf' hsum'
      have hsz := size_add_le (v := v) hg.nodup hA hC hAC
      refine ⟨S₃, ((hW₁.trans hW₂).trans hW₃).mono ?_, hv₃, hs₃⟩
      rw [add_mul, one_mul]
      omega
    · push Not at hne
      refine ⟨S, W.nil (hs.ok_of_mem hg hc hv) (Eqv.refl _ _), hv, fun c hcL => ?_⟩
      rw [← hne c hcL]; exact hs c hcL

/-- Normalisation, final form: the canonical state in at most `size ^ 2` slides. -/
theorem norm_kan {v : V} {L : List (RT V)} (hg : Good (node v L)) {g : RT V → ℕ} {S : Finset V}
    (hc : ∀ c ∈ L, g c ≤ cap B c) (hs : Sides B L g S) (hv : v ∈ S) (hf : Free B L g) :
    ∃ S', W B (node v L) (size (node v L) ^ 2) S S' ∧
      Kan B (node v L) (1 + (L.map (need B)).sum + (L.map g).sum) S' := by
  have hj : (L.map g).sum ≤ (L.map (cap B)).sum := List.sum_le_sum hc
  have hcs := cap_sum (B := B) L
  obtain ⟨S', hW, hv', hs'⟩ := norm hg hj (L.map g).sum g S
    (List.sum_le_sum fun c _ => Nat.sub_le _ _) hc hs hv hf rfl
  refine ⟨S', hW.mono ?_, ?_⟩
  · have hsz : (L.map g).sum + 1 ≤ size (node v L) := by rw [size_node]; omega
    obtain ⟨q, hq⟩ : ∃ q, size (node v L) = q + 1 := ⟨size (node v L) - 1, by omega⟩
    rw [hq] at hsz ⊢
    nlinarith
  · rw [kan_node]
    refine ⟨by simp only [hv', true_iff]; omega, ?_⟩
    rw [show 1 + (L.map (need B)).sum + (L.map g).sum - 1 - (L.map (need B)).sum = (L.map g).sum by
      omega]
    exact hs'

end RT

end TreeSlides

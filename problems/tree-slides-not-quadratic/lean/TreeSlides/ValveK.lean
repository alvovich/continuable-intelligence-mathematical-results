import TreeSlides.Statement

/-!
# The valve tree for every `k ≥ 4`

`k = r + 4`. Two chains of valves are hung at the ends of a path of `k - 1` vertices. Valve `a` of
the side `s` has a spine vertex `z`, a pendant path of `k - 1` vertices at `z`, the next two
vertices `x, y` of the spine and a pendant path (the hair) of `k - 3` vertices at `x`.
-/

set_option autoImplicit false

namespace TreeSlides

namespace ValveK

/-- the labels of one cell -/
inductive Lab (r : ℕ) : Type
  | z : Lab r
  | q (i : Fin (r + 3)) : Lab r
  | x : Lab r
  | y : Lab r
  | h (i : Fin (r + 1)) : Lab r
  deriving DecidableEq

namespace Lab

/-- `z` and its pendant path have level 0, the other labels have level 1 -/
def lv {r : ℕ} : Lab r → ℕ
  | z => 0
  | q _ => 0
  | x => 1
  | y => 1
  | h _ => 1

def equiv (r : ℕ) : Lab r ≃ (Fin 3 ⊕ Fin (r + 3)) ⊕ Fin (r + 1) where
  toFun
    | z => Sum.inl (Sum.inl 0)
    | x => Sum.inl (Sum.inl 1)
    | y => Sum.inl (Sum.inl 2)
    | q i => Sum.inl (Sum.inr i)
    | h i => Sum.inr i
  invFun
    | Sum.inl (Sum.inl 0) => z
    | Sum.inl (Sum.inl 1) => x
    | Sum.inl (Sum.inl 2) => y
    | Sum.inl (Sum.inr i) => q i
    | Sum.inr i => h i
  left_inv l := by cases l <;> rfl
  right_inv l := by
    rcases l with (i | i) | i
    · fin_cases i <;> rfl
    · rfl
    · rfl

instance (r : ℕ) : Fintype (Lab r) := Fintype.ofEquiv _ (equiv r).symm

theorem card (r : ℕ) : Fintype.card (Lab r) = 2 * r + 7 := by
  rw [Fintype.card_congr (equiv r)]
  simp; ring

end Lab

/-- the vertices -/
abbrev VV (K r : ℕ) : Type := Fin (r + 3) ⊕ (Bool × Fin K × Lab r)

variable {K r : ℕ}

abbrev c (i : Fin (r + 3)) : VV K r := Sum.inl i

abbrev n (s : Bool) (a : Fin K) (l : Lab r) : VV K r := Sum.inr (s, a, l)

/-- the end of the center path on the side `s` -/
def cend (s : Bool) : VV K r := if s then c (Fin.last _) else c 0

/-- the spine vertex before valve `a` -/
def pred (s : Bool) (a : Fin K) : VV K r :=
  if h : a.1 = 0 then cend s else n s ⟨a.1 - 1, by omega⟩ .y

/-- the parent of a vertex; the root is `c 0` -/
def par : VV K r → VV K r
  | Sum.inl i => c ⟨i.1 - 1, by omega⟩
  | Sum.inr (s, a, .z) => pred s a
  | Sum.inr (s, a, .q i) => if i.1 = 0 then n s a .z else n s a (.q ⟨i.1 - 1, by omega⟩)
  | Sum.inr (s, a, .x) => n s a .z
  | Sum.inr (s, a, .y) => n s a .x
  | Sum.inr (s, a, .h i) => if i.1 = 0 then n s a .x else n s a (.h ⟨i.1 - 1, by omega⟩)

/-- child and parent -/
inductive E : VV K r → VV K r → Prop
  | cc (i : Fin (r + 2)) : E (c i.succ) (c i.castSucc)
  | z (s : Bool) (a : Fin K) : E (n s a .z) (pred s a)
  | q0 (s : Bool) (a : Fin K) : E (n s a (.q 0)) (n s a .z)
  | q (s : Bool) (a : Fin K) (i : Fin (r + 2)) : E (n s a (.q i.succ)) (n s a (.q i.castSucc))
  | x (s : Bool) (a : Fin K) : E (n s a .x) (n s a .z)
  | y (s : Bool) (a : Fin K) : E (n s a .y) (n s a .x)
  | h0 (s : Bool) (a : Fin K) : E (n s a (.h 0)) (n s a .x)
  | h (s : Bool) (a : Fin K) (i : Fin r) : E (n s a (.h i.succ)) (n s a (.h i.castSucc))

theorem pred_cases (s : Bool) (a : Fin K) : (a.1 = 0 ∧ (pred s a : VV K r) = cend s) ∨
    ∃ b : Fin K, b.1 + 1 = a.1 ∧ (pred s a : VV K r) = n s b .y := by
  unfold pred
  by_cases h : a.1 = 0
  · left; exact ⟨h, by rw [dif_pos h]⟩
  · right
    refine ⟨⟨a.1 - 1, by omega⟩, by simp only; omega, by rw [dif_neg h]⟩

theorem cend_cases (s : Bool) : (cend s : VV K r) = c 0 ∨ (cend s : VV K r) = c (Fin.last _) := by
  cases s <;> simp [cend]

def rk : VV K r → ℕ
  | Sum.inl i => i.1
  | Sum.inr (_, a, l) => r + 3 + 3 * a.1 + (match l with
    | .z => 0
    | .q i => 1 + i.1
    | .x => 1
    | .y => 2
    | .h i => 2 + i.1)

theorem E.rk_lt {u v : VV K r} (h : E u v) : rk v < rk u := by
  cases h with
  | z s a =>
    rcases pred_cases (r := r) s a with ⟨h0, h⟩ | ⟨b, hb, h⟩ <;> rw [h]
    · rcases cend_cases (K := K) (r := r) s with h | h <;> rw [h]
      · simp [rk]
      · simp only [rk, Fin.val_last]; omega
    · simp only [rk]; omega
  | _ => simp [rk]

theorem E.par_eq {u v : VV K r} (h : E u v) : v = par u := by
  cases h <;> simp [par] <;> rfl

theorem E.ne_root {u v : VV K r} (h : E u v) : u ≠ c 0 := by
  rintro rfl
  have := h.rk_lt
  simp [rk] at this

theorem exists_E (u : VV K r) (hu : u ≠ c 0) : E u (par u) := by
  rcases u with i | ⟨s, a, l⟩
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact absurd rfl hu
    · exact (E.cc j).par_eq ▸ E.cc j
  · cases l with
    | z => exact E.z s a
    | x => exact E.x s a
    | y => exact E.y s a
    | q i =>
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact (E.q0 s a).par_eq ▸ E.q0 s a
      · exact (E.q s a j).par_eq ▸ E.q s a j
    | h i =>
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact (E.h0 s a).par_eq ▸ E.h0 s a
      · exact (E.h s a j).par_eq ▸ E.h s a j

/-- the tree -/
def G (K r : ℕ) : SimpleGraph (VV K r) where
  Adj u v := E u v ∨ E v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> exact lt_irrefl _ h.rk_lt⟩

theorem card_VV : Fintype.card (VV K r) = r + 3 + 2 * K * (2 * r + 7) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Lab.card, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_bool]
  ring

theorem reach_root : ∀ (m : ℕ) (u : VV K r), rk u ≤ m → (G K r).Reachable u (c 0) := by
  intro m
  induction m with
  | zero =>
    intro u hu
    by_cases h : u = c 0
    · rw [h]
    · have := (exists_E u h).rk_lt; omega
  | succ m ih =>
    intro u hu
    by_cases h : u = c 0
    · rw [h]
    · have hE := exists_E u h
      have hlt := hE.rk_lt
      have h1 : (G K r).Adj u (par u) := Or.inl hE
      exact h1.reachable.trans (ih _ (by omega))

theorem isTree : (G K r).IsTree := by
  have hc : (G K r).Connected := by
    have : Nonempty (VV K r) := ⟨c 0⟩
    exact ⟨fun u v => (reach_root _ u le_rfl).trans (reach_root _ v le_rfl).symm⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let f : {u : VV K r // u ≠ c 0} → (G K r).edgeSet := fun u =>
    ⟨s(u.1, par u.1), (SimpleGraph.mem_edgeSet _).2 (Or.inl (exists_E u.1 u.2))⟩
  have hf : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with h | h
      · exact ⟨⟨u, h.ne_root⟩, Subtype.ext (by simp only [f]; rw [← h.par_eq])⟩
      · exact ⟨⟨v, h.ne_root⟩, Subtype.ext (by simp only [f]; rw [← h.par_eq, Sym2.eq_swap])⟩
  have h1 := Nat.card_le_card_of_surjective f hf
  have h2 : Nat.card {u : VV K r // u ≠ c 0} + 1 = Nat.card (VV K r) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have : 0 < Fintype.card (VV K r) := Fintype.card_pos_iff.2 ⟨c 0⟩
    simp only [Fintype.card_subtype_eq]
    omega
  omega

/-- A `k`-PVC meets every injective sequence of `k` consecutive neighbours. -/
theorem tok_of {V : Type} {H : SimpleGraph V} {S : Finset V} {k : ℕ} (h : IsPVC H (k + 1) S)
    (f : ℕ → V) (hadj : ∀ i, i < k → H.Adj (f i) (f (i + 1)))
    (hinj : ∀ i j, i < j → j ≤ k → f i ≠ f j) : ∃ i ≤ k, f i ∈ S := by
  have key : ∀ m, m ≤ k → ∃ p : H.Walk (f 0) (f m), p.length = m ∧
      p.support = (List.range (m + 1)).map f := by
    intro m
    induction m with
    | zero => intro _; exact ⟨.nil, rfl, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨p, h1, h2⟩ := ih (by omega)
      refine ⟨p.concat (hadj m (by omega)), by simp [h1], ?_⟩
      rw [SimpleGraph.Walk.support_concat, h2, List.range_succ (n := m + 1)]
      simp
  obtain ⟨p, h1, h2⟩ := key k le_rfl
  have hp : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, h2]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hinj i j h (by omega))
    · exact h
    · exact absurd hij.symm (hinj j i h (by omega))
  obtain ⟨x, hx, hS⟩ := h _ _ p hp (by omega)
  rw [h2, List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [List.mem_range] at hi
  exact ⟨i, by omega, hS⟩

/-- the name of a possible free part -/
def hub : VV K r → VV K r
  | Sum.inl _ => c 0
  | Sum.inr (s, a, .q _) => n s a (.q 0)
  | Sum.inr (s, a, _) => n s a .x

/-- the coordinate in a possible free part -/
def co : VV K r → ℕ
  | Sum.inl i => i.1
  | Sum.inr (_, _, .q i) => i.1
  | Sum.inr (_, _, .z) => 0
  | Sum.inr (_, _, .y) => 0
  | Sum.inr (_, _, .x) => 1
  | Sum.inr (_, _, .h i) => 2 + i.1

theorem co_lt (u : VV K r) : co u < r + 3 := by
  rcases u with i | ⟨s, a, l⟩
  · exact i.2
  · cases l <;> simp only [co] <;> omega

/-- every spine vertex is occupied or protected -/
def Safe (S : Finset (VV K r)) : Prop :=
  ∀ s a, n s a .z ∈ S ∨ (n s a (.q 0) ∈ S ∧ pred s a ∈ S)

theorem Safe.edge {S : Finset (VV K r)} (hS : Safe S) {u v : VV K r} (h : E u v) (hu : u ∉ S)
    (hv : v ∉ S) : hub u = hub v := by
  cases h with
  | z s a =>
    rcases hS s a with h | h
    · exact absurd h hu
    · exact absurd h.2 hv
  | q0 s a =>
    rcases hS s a with h | h
    · exact absurd h hv
    · exact absurd h.1 hu
  | _ => simp [hub]

/-- the two legs of length one of the spider -/
def Leg (s : Bool) (a : Fin K) (u : VV K r) : Prop := u = n s a .z ∨ u = n s a .y

theorem co_inj {u v : VV K r} (hne : u ≠ v) (h : hub u = hub v) (hc : co u = co v) :
    ∃ s a, Leg s a u ∧ Leg s a v := by
  rcases u with i | ⟨s, a, l⟩ <;> rcases v with j | ⟨s', a', l'⟩
  · exact absurd (by simpa [co, Fin.ext_iff] using hc) hne
  · cases l' <;> simp [hub] at h
  · cases l <;> simp [hub] at h
  · refine ⟨s, a, ?_⟩
    rcases l with _ | i | _ | _ | i <;> rcases l' with _ | j | _ | _ | j <;>
      simp only [hub, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp only [co] at hc
    all_goals first
      | omega
      | exact absurd rfl hne
      | exact ⟨Or.inl rfl, Or.inr rfl⟩
      | exact ⟨Or.inr rfl, Or.inl rfl⟩
      | exact absurd (by rw [Fin.ext (by omega : i.1 = j.1)]) hne

theorem leg_adj {s : Bool} {a : Fin K} {u w : VV K r} (hu : Leg s a u) (h : (G K r).Adj w u)
    (hh : hub w = hub u) : w = n s a .x := by
  rcases hu with rfl | rfl
  · rcases h with h | h
    · generalize hv : n s a .z = v at h
      cases h with
      | x s' a' =>
        simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at hv
        obtain ⟨rfl, rfl⟩ := hv
        rfl
      | q0 s' a' => simp [hub] at hh
      | z s' a' =>
        rcases pred_cases (r := r) s' a' with ⟨_, e⟩ | ⟨b, _, e⟩
        · rcases cend_cases (K := K) (r := r) s' with e' | e' <;> rw [e, e'] at hv <;> simp at hv
        · rw [e] at hv; simp at hv
      | _ => simp at hv
    · have e := h.par_eq
      simp only [par] at e
      rcases pred_cases (r := r) s a with ⟨_, e'⟩ | ⟨b, hb, e'⟩
      · rcases cend_cases (K := K) (r := r) s with e2 | e2 <;> rw [e, e', e2] at hh <;>
          simp [hub] at hh
      · rw [e, e'] at hh
        simp only [hub, Sum.inr.injEq, Prod.mk.injEq, and_true, true_and] at hh
        rw [hh] at hb; omega
  · rcases h with h | h
    · generalize hv : n s a .y = v at h
      cases h with
      | z s' a' =>
        rcases pred_cases (r := r) s' a' with ⟨_, e⟩ | ⟨b, hb, e⟩
        · rcases cend_cases (K := K) (r := r) s' with e' | e' <;> rw [e, e'] at hv <;> simp at hv
        · rw [e] at hv
          simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at hv
          simp only [hub, Sum.inr.injEq, Prod.mk.injEq, and_true] at hh
          rw [← hv.2, hh.2] at hb; omega
      | _ => simp at hv
    · exact h.par_eq

theorem Safe.pvc {S : Finset (VV K r)} (hS : Safe S) : IsPVC (G K r) (r + 4) S := by
  intro u v p hp hl
  by_contra hno
  push Not at hno
  have hlen : p.length = r + 3 := by omega
  have hfree : ∀ i, p.getVert i ∉ S := fun i => hno _ (p.getVert_mem_support i)
  have hstep : ∀ i < r + 3, hub (p.getVert i) = hub (p.getVert (i + 1)) := by
    intro i hi
    rcases p.adj_getVert_succ (by omega : i < p.length) with h | h
    · exact hS.edge h (hfree _) (hfree _)
    · exact (hS.edge h (hfree _) (hfree _)).symm
  have hhub : ∀ i, i ≤ r + 3 → hub (p.getVert i) = hub (p.getVert 0) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [← hstep i (by omega)]; exact ih (by omega)
  have hinj : ∀ i j, i ≤ r + 3 → j ≤ r + 3 → p.getVert i = p.getVert j → i = j := by
    intro i j hi hj h
    exact hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h
  obtain ⟨i, hi, j, hj, hij, hco⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (r + 4)) (t := Finset.range (r + 3)) (f := fun i => co (p.getVert i))
    (by simp) (fun i _ => by simpa using co_lt _)
  rw [Finset.mem_range] at hi hj
  obtain ⟨s, a, hLi, hLj⟩ := co_inj (fun e => hij (hinj i j (by omega) (by omega) e))
    ((hhub i (by omega)).trans (hhub j (by omega)).symm) hco
  have hnext : ∀ i, i < r + 3 → Leg s a (p.getVert i) → p.getVert (i + 1) = n s a .x :=
    fun i hi hL => leg_adj hL (p.adj_getVert_succ (by omega : i < p.length)).symm (hstep i hi).symm
  have hprev : ∀ i, i < r + 3 → Leg s a (p.getVert (i + 1)) → p.getVert i = n s a .x :=
    fun i hi hL => leg_adj hL (p.adj_getVert_succ (by omega : i < p.length)) (hstep i hi)
  have hend : ∀ i, i < r + 4 → Leg s a (p.getVert i) → i = 0 ∨ i = r + 3 := by
    intro i hi hL
    by_contra h
    push Not at h
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have h1 := hprev i' (by omega) hL
    have h2 := hnext (i' + 1) (by omega) hL
    have := hinj _ _ (by omega) (by omega) (h1.trans h2.symm)
    omega
  have key : Leg s a (p.getVert 0) ∧ Leg s a (p.getVert (r + 3)) := by
    rcases hend i hi hLi with rfl | rfl <;> rcases hend j hj hLj with rfl | rfl
    · exact absurd rfl hij
    · exact ⟨hLi, hLj⟩
    · exact ⟨hLj, hLi⟩
    · exact absurd rfl hij
  have h1 := hnext 0 (by omega) key.1
  have h2 := hprev (r + 2) (by omega) key.2
  have := hinj _ _ (by omega) (by omega) (h1.trans h2.symm)
  omega

end ValveK

end TreeSlides

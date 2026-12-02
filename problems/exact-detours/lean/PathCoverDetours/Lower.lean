import PathCoverDetours.Sweep

/-! # Lower bounds for arbitrary routes -/

open scoped BigOperators

namespace PathCoverDetours

variable {k r : ℕ} {L : Fin 4 → ℕ}

/-- Routes whose every state retains a token at the center. -/
inductive RootedRoute (k : ℕ) : ℕ → Finset (Vertex L) → Finset (Vertex L) → Prop
  | nil {S} : root ∈ S → RootedRoute k 0 S S
  | cons {n S T U} :
    root ∈ S → Slide k S T → RootedRoute k n T U → RootedRoute k (n + 1) S U

theorem RootedRoute.start {n : ℕ} {S T : Finset (Vertex L)} (h : RootedRoute k n S T) :
    root ∈ S := by cases h <;> assumption

theorem RootedRoute.finish {n : ℕ} {S T : Finset (Vertex L)} (h : RootedRoute k n S T) :
    root ∈ T := by induction h <;> assumption

/-- Split at the first move that vacates the center, if such a move exists. -/
theorem Route.split_at_vacancy {n : ℕ} {S T : Finset (Vertex L)}
    (h : Route k n S T) (hS : root ∈ S) :
    RootedRoute k n S T ∨
      ∃ j m P Q, n = j + 1 + m ∧ RootedRoute k j S P ∧
        Slide k P Q ∧ root ∉ Q ∧ Route k m Q T := by
  induction h with
  | nil => exact Or.inl (RootedRoute.nil hS)
  | @cons n S V T hs ht ih =>
    by_cases hV : root ∈ V
    · rcases ih hV with hh | ⟨j, m, P, Q, hn, hp, hq, hv, hr⟩
      · exact Or.inl (RootedRoute.cons hS hs hh)
      · exact Or.inr ⟨j + 1, m, P, Q, by omega, RootedRoute.cons hS hs hp, hq, hv, hr⟩
    · exact Or.inr ⟨0, n, S, V, by omega, RootedRoute.nil hS, hs, hV, ht⟩

theorem rooted_slide_vertices {S T : Finset (Vertex L)}
    (h : Slide k S T) (hS : root ∈ S) (hT : root ∈ T) :
    ∃ a i j, ∃ hi : i < L a, ∃ hj : j < L a,
      tip a i hi ∈ S ∧ tip a j hj ∉ S ∧ (i + 1 = j ∨ j + 1 = i) ∧
      T = insert (tip a j hj) (S.erase (tip a i hi)) := by
  obtain ⟨_, _, u, hu, v, hv, hadj, rfl⟩ := h
  have hvn : v ≠ root := fun h => hv (h ▸ hS)
  have hun : u ≠ root := by
    intro he
    subst u
    rcases Finset.mem_insert.mp hT with he | he
    · exact hvn he.symm
    · exact (Finset.mem_erase.mp he).1 rfl
  cases u with
  | none => exact (hun rfl).elim
  | some u =>
    cases v with
    | none => exact (hvn rfl).elim
    | some v =>
      obtain ⟨a, ⟨i, hi⟩⟩ := u
      obtain ⟨b, ⟨j, hj⟩⟩ := v
      obtain ⟨hab, hstep⟩ := hadj
      change a = b at hab
      subst b
      exact ⟨a, i, j, hi, hj, hu, hv, hstep, rfl⟩

instance decidableInArm (a : Fin 4) : DecidablePred (InArm (L := L) a)
  | none => isFalse id
  | some v => inferInstanceAs (Decidable (v.1 = a))

/-- Zero-based depths occupied in an arm. -/
def armSet (S : Finset (Vertex L)) (a : Fin 4) : Finset ℕ :=
  (S.filter (InArm a)).image depth

theorem mem_armSet {S : Finset (Vertex L)} {a : Fin 4} {d : ℕ} :
    d ∈ armSet S a ↔ ∃ h : d < L a, tip a d h ∈ S := by
  simp only [armSet, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨u, ⟨hu, hau⟩, hdep⟩
    cases u with
    | none => exact hau.elim
    | some u =>
      obtain ⟨b, ⟨i, hi⟩⟩ := u
      change b = a at hau
      change i = d at hdep
      subst b
      subst i
      exact ⟨hi, hu⟩
  · rintro ⟨h, hm⟩
    exact ⟨tip a d h, ⟨hm, rfl⟩, rfl⟩

@[simp] theorem armSet_empty (a : Fin 4) : armSet (∅ : Finset (Vertex L)) a = ∅ := by
  simp [armSet]

@[simp] theorem armSet_root (S : Finset (Vertex L)) (a : Fin 4) :
    armSet (insert root S) a = armSet S a := by
  ext d
  simp [mem_armSet]

theorem armSet_insert_tip (S : Finset (Vertex L)) (a b : Fin 4) {d : ℕ} {hd : d < L b} :
    armSet (insert (tip b d hd) S) a =
      if a = b then insert d (armSet S a) else armSet S a := by
  ext i
  by_cases hab : a = b
  · subst b
    simp only [if_true, mem_armSet, Finset.mem_insert]
    constructor
    · rintro ⟨hi, he | he⟩
      · exact Or.inl (tip_injective he)
      · exact Or.inr ⟨hi, he⟩
    · rintro (rfl | ⟨hi, he⟩)
      · exact ⟨hd, Or.inl rfl⟩
      · exact ⟨hi, Or.inr he⟩
  · simp only [if_neg hab, mem_armSet, Finset.mem_insert]
    constructor
    · rintro ⟨hi, he | he⟩
      · exact (hab (tip_arm_eq he)).elim
      · exact ⟨hi, he⟩
    · rintro ⟨hi, he⟩
      exact ⟨hi, Or.inr he⟩

theorem armSet_erase_tip (S : Finset (Vertex L)) (a b : Fin 4) {d : ℕ} {hd : d < L b} :
    armSet (S.erase (tip b d hd)) a =
      if a = b then (armSet S a).erase d else armSet S a := by
  ext i
  by_cases hab : a = b
  · subst b
    simp only [if_true, mem_armSet, Finset.mem_erase]
    constructor
    · rintro ⟨hi, hne, hs⟩
      exact ⟨fun he => hne (by subst i; rfl), hi, hs⟩
    · rintro ⟨hne, hi, hs⟩
      exact ⟨hi, fun he => hne (tip_injective he), hs⟩
  · simp only [if_neg hab, mem_armSet, Finset.mem_erase]
    constructor
    · rintro ⟨hi, _, hs⟩
      exact ⟨hi, hs⟩
    · rintro ⟨hi, hs⟩
      exact ⟨hi, fun he => hab (tip_arm_eq he), hs⟩

theorem armSet_has_tip {S : Finset (Vertex L)} {a : Fin 4} {d : ℕ}
    {h : d < L a} : d ∈ armSet S a ↔ tip a d h ∈ S := by
  constructor
  · intro hd
    obtain ⟨_, he⟩ := mem_armSet.mp hd
    exact he
  · exact fun hv => mem_armSet.mpr ⟨h, hv⟩

/-- The number of tokens in an arm and the sum of their depths. -/
def coordSum (S : Finset (Vertex L)) (a : Fin 4) : ℕ := ∑ d ∈ armSet S a, d

theorem rooted_slide_arm_count {S T : Finset (Vertex L)}
    (h : Slide k S T) (hS : root ∈ S) (hT : root ∈ T) (a : Fin 4) :
    (armSet S a).card = (armSet T a).card ∧ coordSum S a ≤ coordSum T a + 1 := by
  obtain ⟨b, i, j, hi, hj, hui, hvj, hstep, rfl⟩ := rooted_slide_vertices h hS hT
  have hui' := (armSet_has_tip (h := hi)).mpr hui
  have hvj' := (armSet_has_tip (h := hj)).not.mpr hvj
  unfold coordSum
  rw [armSet_insert_tip, armSet_erase_tip]
  by_cases hab : a = b
  · subst a
    have hjnot : j ∉ (armSet S b).erase i := fun hm => hvj' (Finset.mem_of_mem_erase hm)
    simp only [if_true, Finset.card_insert_of_notMem hjnot, Finset.sum_insert hjnot]
    have hc := Finset.card_erase_add_one hui'
    have hs := Finset.sum_erase_add (armSet S b) id hui'
    change (∑ d ∈ (armSet S b).erase i, id d) + i = (∑ d ∈ armSet S b, id d) at hs
    constructor
    · simpa only [Nat.add_comm] using hc.symm
    · change (∑ d ∈ armSet S b, id d) ≤ j + (∑ d ∈ (armSet S b).erase i, id d) + 1
      omega
  · simp [if_neg hab]

theorem RootedRoute.arm_count_sum {n : ℕ} {S T : Finset (Vertex L)}
    (h : RootedRoute k n S T) (a : Fin 4) :
    (armSet S a).card = (armSet T a).card ∧ coordSum S a ≤ coordSum T a + n := by
  induction h with
  | nil => simp
  | cons hS hs ht ih =>
    have hp := rooted_slide_arm_count hs hS ht.start a
    exact ⟨hp.1.trans ih.1, by omega⟩

theorem armSet_configuration_long (hk : 3 ≤ k) (a : Fin 4) (ha : a ≠ 3) (e : Fin r → ℕ) :
    armSet (configuration hk a ha e) 3 = Finset.univ.image (longDepth k e) := by
  rw [configuration, armSet_root, shortTip, armSet_insert_tip, if_neg (Ne.symm ha)]
  ext d
  simp only [mem_armSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hd, hm⟩
    exact ((mem_longTokens hk (h := hd)).mp hm).2
  · rintro ⟨i, rfl⟩
    exact ⟨longDepth_lt hk e i, (mem_longTokens hk).mpr ⟨rfl, i, rfl⟩⟩

theorem armSet_configuration_empty (hk : 3 ≤ k) {a b : Fin 4}
    (ha : a ≠ 3) (hb : b ≠ 3) (hab : a ≠ b) (e : Fin r → ℕ) :
    armSet (configuration hk a ha e) b = ∅ := by
  rw [configuration, armSet_root, shortTip, armSet_insert_tip, if_neg (Ne.symm hab)]
  ext d
  simp only [mem_armSet, Finset.notMem_empty, iff_false]
  rintro ⟨hd, hm⟩
  exact hb ((mem_longTokens hk (h := hd)).mp hm).1

theorem armSet_configuration_occupied (hk : 3 ≤ k) {a : Fin 4}
    (ha : a ≠ 3) (e : Fin r → ℕ) :
    armSet (configuration hk a ha e) a = {0} := by
  rw [configuration, armSet_root, shortTip, armSet_insert_tip, if_pos rfl]
  have he : armSet (longTokens hk e) a = ∅ := by
    ext d
    simp only [mem_armSet, Finset.notMem_empty, iff_false]
    rintro ⟨hd, hm⟩
    exact ha ((mem_longTokens hk (h := hd)).mp hm).1
  rw [he]
  rfl

theorem initial_long_coordinates (hk : 3 ≤ k) (a : Fin 4) (ha : a ≠ 3) :
    let S := configuration (r := r) hk a ha (fun _ => 0)
    (armSet S 3).card = r ∧ coordSum S 3 = ∑ i : Fin r, base k i.val := by
  dsimp only
  have hi := (longDepth_mono (r := r) hk (e := fun _ => 0)
    (fun _ => Nat.zero_le _) (fun _ _ _ => le_rfl)).injective
  constructor
  · rw [armSet_configuration_long, Finset.card_image_of_injective _ hi, Finset.card_univ,
      Fintype.card_fin]
  · rw [coordSum, armSet_configuration_long, Finset.sum_image hi.injOn]
    simp [longDepth]


theorem vacancy_slide_vertices {S T : Finset (Vertex L)}
    (h : Slide k S T) (hS : root ∈ S) (hT : root ∉ T) :
    ∃ a, ∃ ha : 0 < L a, T = insert (tip a 0 ha) (S.erase root) := by
  obtain ⟨_, _, u, hu, v, hv, hadj, rfl⟩ := h
  have huRoot : u = root := by
    by_contra! he
    exact hT (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm he, hS⟩))
  subst u
  cases v with
  | none => exact (hv hS).elim
  | some v =>
    obtain ⟨a, ⟨d, hd⟩⟩ := v
    change d = 0 at hadj
    subst d
    exact ⟨a, hd, rfl⟩

@[simp] theorem armSet_erase_root (S : Finset (Vertex L)) (a : Fin 4) :
    armSet (S.erase root) a = armSet S a := by
  ext d
  simp [mem_armSet]

/-- Vacating the center forces an occupied vertex in the first `(k-1)/2` long-arm positions. -/
theorem preparation_forced (hk : 3 ≤ k) (hr : 0 < r)
    {b c : Fin 4} (hb : b ≠ 3) (hc : c ≠ 3) (hbc : b ≠ c)
    {P Q : Finset (Vertex (lengths k r))} (hP : root ∈ P) (hQ : root ∉ Q)
    (hbP : armSet P b = ∅) (hcP : armSet P c = ∅) (hs : Slide k P Q) :
    ∃ p ∈ armSet P 3, p < (k - 1) / 2 := by
  obtain ⟨d, hd, hset⟩ := vacancy_slide_vertices hs hP hQ
  have hprefix := ((cover_iff_intervals_prefixes (by omega) Q).mp hs.2.1).2 hQ
  have hkeep {e : Fin 4} (hed : e ≠ d) : armSet Q e = armSet P e := by
    rw [hset, armSet_insert_tip, if_neg hed, armSet_erase_root]
  have hhit {e : Fin 4} {m : ℕ} (he : armSet Q e = ∅)
      (hh : ∃ p, ∃ hp : p < lengths k r e, p < m ∧ tip e p hp ∈ Q) : False := by
    obtain ⟨p, hp, _, hmem⟩ := hh
    have hx := (armSet_has_tip (h := hp)).mpr hmem
    rw [he] at hx
    exact Finset.notMem_empty _ hx
  have hdBC : d = b ∨ d = c := by
    by_contra! hn
    have hlen : k ≤ k / 2 + 1 + k / 2 := by omega
    rcases hprefix b c hbc (k / 2) (k / 2)
      (by rw [short_length k r hb]) (by rw [short_length k r hc]) hlen with hh | hh
    · exact hhit ((hkeep (Ne.symm hn.1)).trans hbP) hh
    · exact hhit ((hkeep (Ne.symm hn.2)).trans hcP) hh
  have hlongLen : (k - 1) / 2 ≤ lengths k r 3 := by
    have hle : k ≤ k * r := by
      simpa using Nat.mul_le_mul_left k (show 1 ≤ r by omega)
    rw [long_length]
    omega
  have hlen : k ≤ k / 2 + 1 + (k - 1) / 2 := by omega
  have husing {e : Fin 4} (he : e ≠ 3) (hE : armSet Q e = ∅) (hd3 : 3 ≠ d) :
      ∃ p ∈ armSet P 3, p < (k - 1) / 2 := by
    rcases hprefix e 3 he (k / 2) ((k - 1) / 2)
      (by rw [short_length k r he]) hlongLen hlen with hh | hh
    · exact (hhit hE hh).elim
    · obtain ⟨p, hp, hlt, hm⟩ := hh
      refine ⟨p, ?_, hlt⟩
      rw [← hkeep hd3]
      exact (armSet_has_tip (h := hp)).mpr hm
  rcases hdBC with rfl | rfl
  · exact husing hc ((hkeep (Ne.symm hbc)).trans hcP) (Ne.symm hb)
  · exact husing hb ((hkeep hbc).trans hbP) (Ne.symm hc)

theorem sorted_long_gap (hk : 3 ≤ k) {P : Finset (Vertex (lengths k r))}
    (hP : Cover k P) (hcard : (armSet P 3).card = r)
    (i j : Fin r) (hij : j.val = i.val + 1) :
    (armSet P 3).orderEmbOfFin hcard j ≤ (armSet P 3).orderEmbOfFin hcard i + k := by
  let f := (armSet P 3).orderEmbOfFin hcard
  by_contra! hh
  change f i + k < f j at hh
  have hj := Finset.orderEmbOfFin_mem _ hcard j
  obtain ⟨hjBound, _⟩ := mem_armSet.mp hj
  change f j < lengths k r 3 at hjBound
  have hs : f i + 1 + k ≤ lengths k r 3 := by omega
  have hI := ((cover_iff_intervals_prefixes (by omega) P).mp hP).1 3 (f i + 1) hs
  obtain ⟨d, hd, hld, hdu, hmem⟩ := hI
  have hD := (armSet_has_tip (h := hd)).mpr hmem
  let q := ((armSet P 3).orderIsoOfFin hcard).symm ⟨d, hD⟩
  have he : f q = d := by
    change ((armSet P 3).orderEmbOfFin hcard
      (((armSet P 3).orderIsoOfFin hcard).symm ⟨d, hD⟩)) = d
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have h1 : i < q := (f.lt_iff_lt).mp (by rw [he]; omega)
  have h2 : q < j := (f.lt_iff_lt).mp (by rw [he]; omega)
  change i.val < q.val at h1
  change q.val < j.val at h2
  omega

theorem ordered_upper (hk : 3 ≤ k)
    {P : Finset (Vertex (lengths k r))} (hP : Cover k P) (hcard : (armSet P 3).card = r)
    (hfirst : ∃ p ∈ armSet P 3, p < (k - 1) / 2) :
    ∀ i : Fin r, (armSet P 3).orderEmbOfFin hcard i + shift k ≤ base k i.val := by
  let D := armSet P 3
  let f := D.orderEmbOfFin hcard
  obtain ⟨p, hp, hpl⟩ := hfirst
  let q := (D.orderIsoOfFin hcard).symm ⟨p, hp⟩
  have hq : f q = p := by
    change (D.orderEmbOfFin hcard ((D.orderIsoOfFin hcard).symm ⟨p, hp⟩)) = p
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have main : ∀ i : ℕ, ∀ hi : i < r, f ⟨i, hi⟩ + shift k ≤ base k i := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hle : (⟨0, hi⟩ : Fin r) ≤ q := Nat.zero_le _
      have hm := f.monotone hle
      rw [hq] at hm
      unfold shift base
      rw [Nat.zero_add, Nat.one_mul]
      omega
    | succ i ih =>
      intro hi
      have hi' : i < r := by omega
      have hgap := sorted_long_gap hk hP hcard ⟨i, hi'⟩ ⟨i + 1, hi⟩ rfl
      change f ⟨i + 1, hi⟩ ≤ f ⟨i, hi'⟩ + k at hgap
      have hh := ih hi'
      rw [base_succ hk]
      omega
  exact fun i => main i.val i.isLt


theorem preparation_length (hk : 3 ≤ k) (hr : 0 < r) {a b c : Fin 4}
    (ha : a ≠ 3) (hb : b ≠ 3) (hc : c ≠ 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {n : ℕ} {P Q : Finset (Vertex (lengths k r))}
    (h : RootedRoute k n (configuration hk a ha (fun _ => 0)) P)
    (hs : Slide k P Q) (hQ : root ∉ Q) :
    r * shift k ≤ n := by
  let S := configuration (r := r) hk a ha (fun _ => 0)
  have hbP : armSet P b = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [← (h.arm_count_sum b).1, armSet_configuration_empty hk ha hb hab, Finset.card_empty]
  have hcP : armSet P c = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [← (h.arm_count_sum c).1, armSet_configuration_empty hk ha hc hac, Finset.card_empty]
  have hp := preparation_forced hk hr hb hc hbc h.finish hQ hbP hcP hs
  have hinit := initial_long_coordinates (r := r) hk a ha
  have hcard : (armSet P 3).card = r := (h.arm_count_sum 3).1.symm.trans hinit.1
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) =>
    ordered_upper hk hs.1 hcard hp i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have he : (∑ i : Fin r, (armSet P 3).orderEmbOfFin hcard i) = coordSum P 3 := by
    unfold coordSum
    change (∑ i : Fin r, id (((armSet P 3).orderEmbOfFin hcard) i)) =
      ∑ d ∈ armSet P 3, id d
    rw [← Finset.sum_image (f := id) ((armSet P 3).orderEmbOfFin hcard).injective.injOn,
      Finset.image_orderEmbOfFin_univ]
  rw [he] at hsum
  change coordSum P 3 + r * shift k ≤ (∑ i : Fin r, base k i.val) at hsum
  have hdiff := (h.arm_count_sum 3).2
  change coordSum S 3 ≤ coordSum P 3 + n at hdiff
  have hinitSum : coordSum S 3 = ∑ i : Fin r, base k i.val := hinit.2
  rw [hinitSum] at hdiff
  change (∑ i : Fin r, base k i.val) ≤ coordSum P 3 + n at hdiff
  omega

/-- The unavoidable two preparations bound all routes, even those revisiting the center. -/
theorem distance_lower (hk : 3 ≤ k) (hr : 0 < r) {n : ℕ}
    (h : Route k n (source hk r) (target hk r)) :
    2 * r * shift k + 2 ≤ n := by
  have hS : root ∈ source hk r := by simp [source, configuration]
  have hT : root ∈ target hk r := by simp [target, configuration]
  rcases h.split_at_vacancy hS with hroot | ⟨i, m, P, Q, hn, hp, hs, hQ, htail⟩
  · have hcount := (hroot.arm_count_sum 0).1
    unfold source target at hcount
    rw [armSet_configuration_occupied hk (by decide : (0 : Fin 4) ≠ 3),
      armSet_configuration_empty hk (by decide : (1 : Fin 4) ≠ 3)
        (by decide : (0 : Fin 4) ≠ 3) (by decide : (1 : Fin 4) ≠ 0)] at hcount
    simp at hcount
  · have hpre : r * shift k ≤ i := preparation_length (a := 0) (b := 1) (c := 2)
      hk hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp hs hQ
    rcases htail.reverse.split_at_vacancy hT with hroot |
      ⟨j, l, P', Q', hm, hp', hs', hQ', _⟩
    · exact (hQ hroot.finish).elim
    · have hpost : r * shift k ≤ j := preparation_length (a := 1) (b := 0) (c := 2)
        hk hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp' hs' hQ'
      rw [Nat.mul_assoc, Nat.two_mul]
      omega

/-- The exact slide distance, stated as attainment and a bound on all route lengths. -/
theorem exact_distance (hk : 3 ≤ k) (hr : 0 < r) :
    Route k (2 * r * shift k + 2) (source hk r) (target hk r) ∧
      ∀ n, Route k n (source hk r) (target hk r) → 2 * r * shift k + 2 ≤ n :=
  ⟨attaining_route hk hr, fun _ => distance_lower hk hr⟩

end PathCoverDetours

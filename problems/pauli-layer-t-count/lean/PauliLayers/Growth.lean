import PauliLayers.Steps

/-! # A layered word keeps a nonzero residue -/

set_option autoImplicit false

namespace PauliLayers

variable {n : ℕ}

theorem run_cons (a : Label n × ℤˣ) (L : List (Label n × ℤˣ)) (v : Label n → ZMod 2) :
    run (a :: L) v = run L (step a.1 v) := rfl

theorem run_append (L L' : List (Label n × ℤˣ)) (v : Label n → ZMod 2) :
    run (L ++ L') v = run L' (run L v) := List.foldl_append

theorem isLayer_cons {a : Label n × ℤˣ} {L : List (Label n × ℤˣ)} (h : IsLayer (a :: L)) :
    IsLayer L ∧ a.1 ∉ layerSpan L ∧ ∀ b ∈ L, symp a.1 b.1 = 0 := by
  obtain ⟨hc, hi⟩ := h
  have hfun : (fun i : Fin (a :: L).length => ((a :: L).get i).1) =
      Fin.cons a.1 fun i : Fin L.length => (L.get i).1 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  rw [hfun] at hi
  rw [linearIndependent_finCons] at hi
  refine ⟨⟨fun x hx y hy => hc x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy), hi.1⟩,
    ?_, fun b hb => hc a List.mem_cons_self b (List.mem_cons_of_mem _ hb)⟩
  have : {p | ∃ b ∈ L, b.1 = p} = Set.range fun i : Fin L.length => (L.get i).1 := by
    ext p
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨i, hi⟩ := List.get_of_mem hb
      exact ⟨i, by rw [← hi]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, List.get_mem L i, rfl⟩
  rw [layerSpan, this]
  exact hi.2

theorem mem_layerSpan {a : Label n × ℤˣ} {L : List (Label n × ℤˣ)} (h : a ∈ L) :
    a.1 ∈ layerSpan L := Submodule.subset_span ⟨a, h, rfl⟩

theorem layerSpan_mono {L L' : List (Label n × ℤˣ)} (h : ∀ a ∈ L, a ∈ L') :
    layerSpan L ≤ layerSpan L' :=
  Submodule.span_mono fun _ ⟨a, ha, hp⟩ => ⟨a, h a ha, hp⟩

theorem symp_layerSpan {L : List (Label n × ℤˣ)} {p : Label n}
    (h : ∀ a ∈ L, symp p a.1 = 0) {q : Label n} (hq : q ∈ layerSpan L) : symp p q = 0 := by
  have : layerSpan L ≤ LinearMap.ker (sympLin p) := by
    rw [layerSpan, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  exact this hq

/-- The residue after a layer, at a point where the residue before the layer is isolated in the
coset of the span of the layer. -/
theorem run_layer_point (L : List (Label n × ℤˣ)) (hL : IsLayer L) :
    ∀ (v : Label n → ZMod 2) (q : Label n), (∀ a ∈ L, symp a.1 q = 1) → v q = 1 →
      (∀ g ∈ layerSpan L, g ≠ 0 → v (q + g) = 0) → run L v q = 1 := by
  induction L with
  | nil => intro v q _ hv _; exact hv
  | cons a L ih =>
    intro v q hq hv hg
    obtain ⟨hL', hna, hcomm⟩ := isLayer_cons hL
    have ha1 : symp a.1 q = 1 := hq a List.mem_cons_self
    have hspan : a.1 ∈ layerSpan (a :: L) := mem_layerSpan List.mem_cons_self
    have hmono : layerSpan L ≤ layerSpan (a :: L) :=
      layerSpan_mono fun b hb => List.mem_cons_of_mem _ hb
    have ha0 : a.1 ≠ 0 := by
      intro h
      exact hna (h ▸ Submodule.zero_mem _)
    rw [run_cons]
    refine ih hL' _ q (fun b hb => hq b (List.mem_cons_of_mem _ hb)) ?_ ?_
    · rw [step, if_pos ha1, hv, hg _ hspan ha0, add_zero]
    · intro g hgL hg0
      have h1 : symp a.1 (q + g) = 1 := by
        rw [symp_add_right, ha1, symp_layerSpan hcomm hgL, add_zero]
      have h2 : g + a.1 ≠ 0 := by
        intro h
        rw [label_add_eq_zero] at h
        exact hna (h ▸ hgL)
      rw [step, if_pos h1, hg g (hmono hgL) hg0, zero_add, add_assoc,
        hg _ (Submodule.add_mem _ (hmono hgL) hspan) h2]

/-- Support and invariance of a residue with respect to one Pauli operator. -/
def Inv (p : Label n) (v : Label n → ZMod 2) : Prop :=
  (∀ q, symp p q = 0 → v q = 0) ∧ ∀ q, v (q + p) = v q

theorem inv_step (p : Label n) (v : Label n → ZMod 2) : Inv p (step p v) := by
  constructor
  · intro q hq
    rw [step, hq, if_neg (by decide)]
  · intro q
    rw [step, step, symp_add_right, symp_self, add_zero, label_add_cancel]
    by_cases h : symp p q = 1
    · rw [if_pos h, if_pos h, add_comm]
    · rw [if_neg h, if_neg h]

theorem inv_step_of_comm {p r : Label n} (h : symp p r = 0) {v : Label n → ZMod 2}
    (hv : Inv p v) : Inv p (step r v) := by
  constructor
  · intro q hq
    have h1 : symp p (q + r) = 0 := by rw [symp_add_right, hq, h, add_zero]
    rw [step, hv.1 q hq, hv.1 _ h1, add_zero, ite_self]
  · intro q
    have h1 : symp r (q + p) = symp r q := by rw [symp_add_right, symp_comm r p, h, add_zero]
    rw [step, step, h1, add_right_comm, hv.2, hv.2]

theorem inv_run_of_comm {p : Label n} (L : List (Label n × ℤˣ)) (h : ∀ a ∈ L, symp p a.1 = 0) :
    ∀ v : Label n → ZMod 2, Inv p v → Inv p (run L v) := by
  induction L with
  | nil => intro v hv; exact hv
  | cons a L ih =>
    intro v hv
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _
      (inv_step_of_comm (h a List.mem_cons_self) hv)

theorem inv_run (L : List (Label n × ℤˣ)) (hL : ∀ a ∈ L, ∀ b ∈ L, symp a.1 b.1 = 0) :
    ∀ v : Label n → ZMod 2, ∀ a ∈ L, Inv a.1 (run L v) := by
  induction L with
  | nil => intro v a ha; exact absurd ha List.not_mem_nil
  | cons b L ih =>
    intro v a ha
    rw [run_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · exact inv_run_of_comm L
        (fun c hc => hL _ List.mem_cons_self c (List.mem_cons_of_mem _ hc)) _ (inv_step _ _)
    · exact ih (fun x hx y hy => hL x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
        _ a ha

theorem inv_span {L : List (Label n × ℤˣ)} {v : Label n → ZMod 2} (h : ∀ a ∈ L, Inv a.1 v)
    {g : Label n} (hg : g ∈ layerSpan L) : ∀ q, v (q + g) = v q := by
  refine Submodule.span_induction (p := fun g _ => ∀ q, v (q + g) = v q) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, ha, rfl⟩ q
    exact (h a ha).2 q
  · intro q
    rw [add_zero]
  · intro x y _ _ hx hy q
    rw [← add_assoc, hy, hx]
  · intro c x _ hx q
    rcases zmod_two c with rfl | rfl
    · rw [zero_smul, add_zero]
    · rw [one_smul, hx]

/-- The linear algebra of linked layers: the pairings with the operators of `L'` take all values
on a subspace `G` on which no nontrivial product of operators of `L'` vanishes. -/
theorem exists_pairing (G : Submodule (ZMod 2) (Label n)) (L' : List (Label n × ℤˣ))
    (hL' : IsLayer L') (h : ∀ q ∈ layerSpan L', q ≠ 0 → ∃ g ∈ G, symp g q = 1)
    (t : Fin L'.length → ZMod 2) : ∃ g ∈ G, ∀ i, symp (L'.get i).1 g = t i := by
  let φ : G →ₗ[ZMod 2] (Fin L'.length → ZMod 2) :=
    LinearMap.pi fun i => (sympLin (L'.get i).1).comp G.subtype
  have hφ : LinearMap.range φ = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let s : Fin L'.length → ZMod 2 := fun i => f (Pi.single i 1)
    have hfs : ∀ x, f x = ∑ i, x i * s i := by
      intro x
      have hx : x = ∑ i, x i • (Pi.single i 1 : Fin L'.length → ZMod 2) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    let q : Label n := ∑ i, s i • (L'.get i).1
    have hq : q ∈ layerSpan L' := Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (mem_layerSpan (List.get_mem L' i))
    have hsymp : ∀ g, symp g q = ∑ i, s i * symp g (L'.get i).1 := by
      intro g
      change sympLin g (∑ i, s i • (L'.get i).1) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; rfl
    by_cases hq0 : q = 0
    · have hs : ∀ i, s i = 0 := Fintype.linearIndependent_iff.1 hL'.2 s hq0
      apply hf
      ext i
      simpa using hs i
    · obtain ⟨g, hg, hgq⟩ := h q hq hq0
      have h0 : f (φ ⟨g, hg⟩) = 0 := hker ⟨_, rfl⟩
      rw [hfs] at h0
      rw [hsymp] at hgq
      have : ∑ i, φ ⟨g, hg⟩ i * s i = ∑ i, s i * symp g (L'.get i).1 :=
        Finset.sum_congr rfl fun i _ => by
          rw [mul_comm, symp_comm g]; rfl
      rw [this, hgq] at h0
      exact absurd h0 (by decide)
  obtain ⟨g, hg⟩ := LinearMap.range_eq_top.1 hφ t
  exact ⟨g, g.2, fun i => congrFun hg i⟩

/-- The symplectic form is nondegenerate. -/
theorem exists_symp_eq_one {q : Label n} (hq : q ≠ 0) : ∃ g : Label n, symp g q = 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hq
  have key : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 → ∃ y : ZMod 2 × ZMod 2, y.1 * x.2 + y.2 * x.1 = 1 := by
    decide
  obtain ⟨y, hy⟩ := key (q j) hj
  refine ⟨Pi.single j y, ?_⟩
  rw [symp, Finset.sum_eq_single j]
  · simpa using hy
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

/-- A layered word keeps a nonzero residue when its layers are linked to a starting layer. -/
theorem run_word_ne_zero (w : Word n) : ∀ (L : List (Label n × ℤˣ)) (v : Label n → ZMod 2),
    (L :: w).IsChain Linked → (∀ M ∈ w, IsLayer M) → (∀ a ∈ L, Inv a.1 v) → v ≠ 0 →
      run w.flatten v ≠ 0 := by
  induction w with
  | nil => intro L v _ _ _ hv; exact hv
  | cons M w ih =>
    intro L v hch hlay hinv hv
    rw [List.isChain_cons_cons] at hch
    have hM : IsLayer M := hlay M List.mem_cons_self
    rw [List.flatten_cons, run_append]
    refine ih M _ hch.2 (fun N hN => hlay N (List.mem_cons_of_mem _ hN)) (inv_run M hM.1 v) ?_
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.1 hv
    have hq₀1 : v q₀ = 1 := zmod_ne_zero.1 hq₀
    obtain ⟨g, hg, hgt⟩ := exists_pairing (layerSpan L) M hM
      (fun q hq hq0 => by
        obtain ⟨a, ha, h⟩ := hch.1 q hq hq0
        exact ⟨a.1, mem_layerSpan ha, h⟩)
      (fun i => 1 + symp (M.get i).1 q₀)
    have hpair : ∀ a ∈ M, symp a.1 (q₀ + g) = 1 := by
      intro a ha
      obtain ⟨i, rfl⟩ := List.get_of_mem ha
      rw [symp_add_right, hgt i, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    refine Function.ne_iff.2 ⟨q₀ + g, ?_⟩
    have h1 : v (q₀ + g) = 1 := by rw [inv_span hinv hg, hq₀1]
    rw [run_layer_point M hM v (q₀ + g) hpair h1]
    · exact one_ne_zero
    · intro h hh hh0
      obtain ⟨a, ha, hah⟩ := hch.1 h hh hh0
      have h2 : symp a.1 (q₀ + g) = 1 := by
        by_contra hne
        have : symp a.1 (q₀ + g) = 0 := (zmod_two _).resolve_right hne
        rw [(hinv a ha).1 _ this] at h1
        exact absurd h1 (by decide)
      apply (hinv a ha).1
      rw [symp_add_right, h2, hah]
      decide

/-- A layered word moves some Pauli operator to a combination with a nonzero residue. -/
theorem run_layered_ne_zero {w : Word n} (hw : IsLayered w) :
    ∃ q : Label n, run w.flatten (Pi.single q 1) ≠ 0 := by
  obtain ⟨hlay, hch⟩ := hw
  cases w with
  | nil => exact ⟨0, Function.ne_iff.2 ⟨0, by simp [run]⟩⟩
  | cons M w =>
    have hM : IsLayer M := hlay M List.mem_cons_self
    obtain ⟨q, -, hq⟩ := exists_pairing ⊤ M hM
      (fun q _ hq0 => by
        obtain ⟨g, hg⟩ := exists_symp_eq_one hq0
        exact ⟨g, Submodule.mem_top, hg⟩) (fun _ => 1)
    refine ⟨q, ?_⟩
    rw [List.flatten_cons, run_append]
    refine run_word_ne_zero w M _ hch (fun N hN => hlay N (List.mem_cons_of_mem _ hN))
      (inv_run M hM.1 _) ?_
    refine Function.ne_iff.2 ⟨q, ?_⟩
    rw [run_layer_point M hM]
    · exact one_ne_zero
    · intro a ha
      obtain ⟨i, rfl⟩ := List.get_of_mem ha
      exact hq i
    · simp
    · intro g _ hg0
      refine Pi.single_eq_of_ne ?_ _
      intro h
      exact hg0 (by simpa using h)

end PauliLayers

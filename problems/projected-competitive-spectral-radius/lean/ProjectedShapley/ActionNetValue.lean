import ProjectedShapley.ThompsonComparison

/-! # The two ordered extrema respect finite action net errors -/

open Set

namespace ProjectedShapley

variable {A B : Type*}

noncomputable def rowSup (s : Set B) (f : B → ℝ) : ℝ := sSup (f '' s)

noncomputable def setOrderedValue (s : Set A) (t : Set B) (f : A → B → ℝ) : ℝ :=
  sInf ((fun a => rowSup t (f a)) '' s)

private theorem bounded_rowSup {t : Set B} {f : B → ℝ}
    (ht : t.Nonempty) {M : ℝ} (h : ∀ b ∈ t, |f b| ≤ M) :
    -M ≤ rowSup t f ∧ rowSup t f ≤ M := by
  obtain ⟨b, hb⟩ := ht
  have hbdd : BddAbove (f '' t) := ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (h z hz)).2⟩
  exact ⟨(abs_le.mp (h b hb)).1.trans (le_csSup hbdd (mem_image_of_mem _ hb)),
    csSup_le ⟨f b, mem_image_of_mem _ hb⟩ fun _ ⟨z, hz, e⟩ => e ▸ (abs_le.mp (h z hz)).2⟩

private theorem setOrderedValue_le_row {s : Set A} {t : Set B}
    {f : A → B → ℝ} (ht : t.Nonempty) {M : ℝ}
    (h : ∀ a ∈ s, ∀ b ∈ t, |f a b| ≤ M) {a : A} (ha : a ∈ s) :
    setOrderedValue s t f ≤ rowSup t (f a) :=
  csInf_le ⟨-M, by rintro _ ⟨z, hz, rfl⟩; exact (bounded_rowSup ht (h z hz)).1⟩
    (mem_image_of_mem _ ha)

private theorem le_setOrderedValue {s : Set A} {t : Set B} {f : A → B → ℝ}
    (hs : s.Nonempty) {r : ℝ} (h : ∀ a ∈ s, r ≤ rowSup t (f a)) :
    r ≤ setOrderedValue s t f :=
  le_csInf (hs.image _) fun _ ⟨a, ha, eq⟩ => eq ▸ h a ha

private theorem rowSup_le {s : Set B} {f : B → ℝ} (hs : s.Nonempty) {r : ℝ}
    (h : ∀ b ∈ s, f b ≤ r) : rowSup s f ≤ r :=
  csSup_le (hs.image _) fun _ ⟨b, hb, eq⟩ => eq ▸ h b hb

private theorem le_rowSup {s : Set B} {f : B → ℝ} {M : ℝ}
    (h : ∀ b ∈ s, |f b| ≤ M) {b : B} (hb : b ∈ s) : f b ≤ rowSup s f :=
  le_csSup ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (h z hz)).2⟩
    (mem_image_of_mem _ hb)

/-- They are precisely the same ordered extrema on finite carriers. -/
theorem setOrderedValue_coe_finset (s : Finset A) (t : Finset B)
    (hs : s.Nonempty) (ht : t.Nonempty) (f : A → B → ℝ) :
    setOrderedValue (s : Set A) (t : Set B) f = orderedValue s t hs ht f := by
  have hrow (a : A) : rowSup (t : Set B) (f a) = t.sup' ht (f a) := by
    have ht' : (t : Set B).Nonempty := ht
    obtain ⟨b, hb, he⟩ := t.exists_mem_eq_sup' ht (f a)
    apply le_antisymm
    · apply rowSup_le ht'
      exact fun z hz => Finset.le_sup' _ hz
    · rw [he]
      exact le_csSup ⟨t.sup' ht (f a), by
        rintro _ ⟨z, hz, rfl⟩
        exact Finset.le_sup' _ hz⟩ (mem_image_of_mem _ hb)
  unfold setOrderedValue orderedValue
  simp only [hrow]
  obtain ⟨a, ha, he⟩ := s.exists_mem_eq_inf' hs (fun a => t.sup' ht (f a))
  apply le_antisymm
  · rw [he]
    exact csInf_le ⟨s.inf' hs (fun a => t.sup' ht (f a)), by
      rintro _ ⟨z, hz, rfl⟩
      exact Finset.inf'_le _ hz⟩ (mem_image_of_mem _ ha)
  · have hs' : (s : Set A).Nonempty := hs
    exact le_csInf (hs'.image _) fun _ ⟨a, ha, e⟩ => e ▸ Finset.inf'_le _ ha

/-- Removing actions from both players changes the ordered value by at most the net error. -/
theorem orderedValue_action_net_error (s s₀ : Set A) (t t₀ : Set B)
    (hs₀ : s₀.Nonempty) (ht₀ : t₀.Nonempty)
    (hs : s₀ ⊆ s) (ht : t₀ ⊆ t) {f : A → B → ℝ} (M δ : ℝ)
    (hM : ∀ a ∈ s, ∀ b ∈ t, |f a b| ≤ M)
    (ha : ∀ a ∈ s, ∃ a' ∈ s₀, ∀ b ∈ t, |f a b - f a' b| ≤ δ)
    (hb : ∀ b ∈ t, ∃ b' ∈ t₀, ∀ a ∈ s, |f a b - f a b'| ≤ δ) :
    setOrderedValue s₀ t₀ f - δ ≤ setOrderedValue s t f ∧
    setOrderedValue s t f ≤ setOrderedValue s₀ t₀ f + δ := by
  have hs' := hs₀.mono hs
  have ht' := ht₀.mono ht
  have HM (a : A) (ha : a ∈ s) : ∀ b ∈ t₀, |f a b| ≤ M := fun b h => hM a ha b (ht h)
  constructor
  · apply le_setOrderedValue hs'
    intro a aS
    obtain ⟨a', aS', err⟩ := ha a aS
    have h₁ := setOrderedValue_le_row ht₀ (fun z hz => HM z (hs hz)) aS'
    have h₂ : rowSup t₀ (f a') ≤ rowSup t (f a) + δ := by
      apply rowSup_le ht₀
      intro b bT
      have h₃ := le_rowSup (hM a aS) (ht bT)
      linarith [(abs_sub_le_iff.mp (err b (ht bT))).2]
    linarith
  · have hrow (a : A) (ha₀ : a ∈ s₀) : rowSup t (f a) ≤ rowSup t₀ (f a) + δ := by
      apply rowSup_le ht'
      intro b bT
      obtain ⟨b', bT', err⟩ := hb b bT
      linarith [le_rowSup (HM a (hs ha₀)) bT', (abs_sub_le_iff.mp (err a (hs ha₀))).1]
    apply sub_le_iff_le_add.mp
    apply le_setOrderedValue hs₀
    intro a aS
    have hv := setOrderedValue_le_row ht' hM (hs aS)
    linarith [hrow a aS]

theorem setOrderedValue_bounded {s : Set A} {t : Set B} {f : A → B → ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty) {M : ℝ} (hM : ∀ a ∈ s, ∀ b ∈ t, |f a b| ≤ M) :
    |setOrderedValue s t f| ≤ M := by
  obtain ⟨a, ha⟩ := hs
  rw [abs_le]
  exact ⟨le_setOrderedValue ⟨a, ha⟩ (fun b hb => (bounded_rowSup ht (hM b hb)).1),
    (setOrderedValue_le_row ht hM ha).trans (bounded_rowSup ht (hM a ha)).2⟩

theorem setOrderedValue_mono_of_bounded {s : Set A} {t : Set B} {f g : A → B → ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty) {M N : ℝ}
    (hM : ∀ a ∈ s, ∀ b ∈ t, |f a b| ≤ M) (hN : ∀ a ∈ s, ∀ b ∈ t, |g a b| ≤ N)
    (hfg : ∀ a ∈ s, ∀ b ∈ t, f a b ≤ g a b) :
    setOrderedValue s t f ≤ setOrderedValue s t g := by
  apply le_setOrderedValue hs
  intro a ha
  apply (setOrderedValue_le_row ht hM ha).trans
  exact rowSup_le ht (fun b hb => (hfg a ha b hb).trans (le_rowSup (hN a ha) hb))

theorem setOrderedValue_shift_of_bounded {s : Set A} {t : Set B} {f : A → B → ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty) {M : ℝ} (hM : ∀ a ∈ s, ∀ b ∈ t, |f a b| ≤ M)
    (c : ℝ) : setOrderedValue s t (fun a b => f a b + c) = setOrderedValue s t f + c := by
  have hN (a : A) (ha : a ∈ s) (b : B) (hb : b ∈ t) : |f a b + c| ≤ M + |c| :=
    (abs_add_le _ _).trans (by linarith [hM a ha b hb])
  have hrow (a : A) (ha : a ∈ s) : rowSup t (fun b => f a b + c) = rowSup t (f a) + c := by
    apply le_antisymm
    · apply rowSup_le ht
      exact fun b hb => add_le_add_left (le_rowSup (hM a ha) hb) c
    · apply le_sub_iff_add_le.mp
      apply rowSup_le ht
      intro b hb
      have h := le_rowSup (hN a ha) hb
      linarith
  apply le_antisymm
  · apply sub_le_iff_le_add.mp
    apply le_setOrderedValue hs
    intro a ha
    have h := setOrderedValue_le_row ht hN ha
    rwa [hrow a ha, ← sub_le_iff_le_add] at h
  · apply le_setOrderedValue hs
    intro a ha
    rw [hrow a ha]
    exact add_le_add_left (setOrderedValue_le_row ht hM ha) c

end ProjectedShapley

import TokenSlidingDistances.Shortest.Regions
namespace TokenSlidingDistances

/-- Opposite directions have disjoint demanded edge intervals. -/
def OppositeDisjoint (up down : Finset (ℕ × ℕ)) : Prop :=
  ∀ u ∈ up, ∀ d ∈ down, u.2 < d.1 ∨ d.2 < u.1

def DemandCut (m : ℕ) (ds : Finset (ℕ × ℕ)) : Prop :=
  ∀ d ∈ ds, d.2 ≤ m ∨ m < d.1

def DemandsCross (m : ℕ) (ds : Finset (ℕ × ℕ)) : Prop :=
  ∃ d ∈ ds, d.1 ≤ m ∧ m < d.2

def CoveredByNonsingletons (a b : ℕ) (ds : Finset (ℕ × ℕ)) : Prop :=
  ∀ i, a < i → i ≤ b → ∃ d ∈ ds, d.1 < d.2 ∧ d.1 ≤ i ∧ i ≤ d.2

theorem not_demandCut_iff_crosses {m : ℕ} {ds : Finset (ℕ × ℕ)} :
    ¬DemandCut m ds ↔ DemandsCross m ds := by
  classical
  constructor
  · intro h
    by_contra hn
    apply h
    intro d hd
    by_contra hbad
    apply hn
    refine ⟨d, hd, ?_⟩
    omega
  · rintro ⟨d, hd, hdl, hdr⟩ h
    have hs := h d hd
    omega

theorem oppositeDisjoint_symm {u d : Finset (ℕ × ℕ)} (h : OppositeDisjoint u d) :
    OppositeDisjoint d u := by
  intro q hq r hr
  exact (h r hr q hq).symm

private theorem no_next_opposite_crossing {up down : Finset (ℕ × ℕ)}
    (h : OppositeDisjoint up down) {j : ℕ} (hup : DemandsCross j up) :
    ¬DemandsCross (j + 1) down := by
  obtain ⟨u, hu, h1, h2⟩ := hup
  rintro ⟨d, hd, h3, h4⟩
  have hn := h u hu d hd
  omega

private theorem every_internal_crosses_one {a b : ℕ} {up down : Finset (ℕ × ℕ)}
    (h : ¬∃ m, a < m ∧ m < b ∧ DemandCut m up ∧ DemandCut m down)
    {m : ℕ} (ha : a < m) (hb : m < b) : DemandsCross m up ∨ DemandsCross m down := by
  classical
  by_cases hu : DemandCut m up
  · by_cases hd : DemandCut m down
    · exact (h ⟨m, ha, hb, hu, hd⟩).elim
    · exact Or.inr (not_demandCut_iff_crosses.mp hd)
  · exact Or.inl (not_demandCut_iff_crosses.mp hu)

private theorem orient_every_cut {a b : ℕ} {up down : Finset (ℕ × ℕ)}
    (h : OppositeDisjoint up down)
    (hcross : ∀ m, a < m → m < b → DemandsCross m up ∨ DemandsCross m down)
    (hfirst : DemandsCross (a + 1) up) :
    ∀ m, a < m → m < b → DemandsCross m up := by
  intro m hm1 hm2
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m = a + 1
    · rwa [he]
    · let j := m - 1
      have hj : DemandsCross j up := ih j (by dsimp [j]; omega)
        (by dsimp [j]; omega) (by dsimp [j]; omega)
      have hno := no_next_opposite_crossing h hj
      have hstep : j + 1 = m := by dsimp [j]; omega
      rw [hstep] at hno
      exact (hcross m hm1 hm2).resolve_right hno

private theorem covered_by_crossings {a b : ℕ} {ds : Finset (ℕ × ℕ)}
    (hw : a + 1 < b) (h : ∀ m, a < m → m < b → DemandsCross m ds) :
    CoveredByNonsingletons a b ds := by
  intro i hi hb
  by_cases ht : i < b
  · obtain ⟨d, hd, hdl, hdr⟩ := h i hi ht
    exact ⟨d, hd, hdl.trans_lt hdr, hdl, hdr.le⟩
  · have he : i = b := by omega
    subst i
    obtain ⟨d, hd, hdl, hdr⟩ := h (b - 1) (by omega) (by omega)
    exact ⟨d, hd, hdl.trans_lt hdr, by omega, by omega⟩

private theorem other_empty_when_covered {a b : ℕ} {up down : Finset (ℕ × ℕ)}
    (h : OppositeDisjoint up down) (hcfg : demandsInBlock a b down)
    (covered : CoveredByNonsingletons a b up) : down = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨ha, hle, hb⟩ := hcfg d hd
  obtain ⟨u, hu, _, hu1, hu2⟩ := covered d.1 ha (hle.trans hb)
  have hf := h u hu d hd
  omega

/-- A block without an admissible internal cut is covered by a single direction. -/
theorem unsplittable_block_homogeneous {a b : ℕ} {up down : Finset (ℕ × ℕ)}
    (hw : a + 1 < b) (hrU : demandsInBlock a b up) (hrD : demandsInBlock a b down)
    (hdisjoint : OppositeDisjoint up down)
    (hcut : ¬∃ m, a < m ∧ m < b ∧ DemandCut m up ∧ DemandCut m down) :
    (down = ∅ ∧ CoveredByNonsingletons a b up) ∨
      (up = ∅ ∧ CoveredByNonsingletons a b down) := by
  have hall m hm hb := every_internal_crosses_one hcut (m := m) hm hb
  obtain hu | hd := hall (a + 1) (Nat.lt_succ_self _) hw
  · have hcov := covered_by_crossings hw (orient_every_cut hdisjoint hall hu)
    exact Or.inl ⟨other_empty_when_covered hdisjoint hrD hcov, hcov⟩
  · have hcov := covered_by_crossings hw (orient_every_cut
      (oppositeDisjoint_symm hdisjoint) (fun m hm hb => (hall m hm hb).symm) hd)
    exact Or.inr ⟨other_empty_when_covered (oppositeDisjoint_symm hdisjoint) hrU hcov, hcov⟩

end TokenSlidingDistances

import DoubleTreeMinors.Model
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Order

/-! # At most three ports in an actual connected branch set -/

open SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors

namespace MinorArms

variable {X : Type*} {H : SimpleGraph X} {a b c : X}

/-- Two simple paths concatenate to a simple path if their only common vertex is the join. -/
theorem append_simple (p : H.Walk a b) (q : H.Walk b c) (hp : p.IsPath) (hq : q.IsPath)
    (only : ∀ v ∈ p.support, v ∈ q.support → v = b) : (p.append q).IsPath := by
  rw [isPath_def, support_append, List.nodup_append']
  have hq' := hq.support_nodup
  rw [← q.cons_tail_support, List.nodup_cons] at hq'
  refine ⟨hp.support_nodup, hq'.2, ?_⟩
  apply List.disjoint_left.mpr
  intro v hv hqv
  have heq := only v hv (List.mem_of_mem_tail hqv)
  exact hq'.1 (heq ▸ hqv)

theorem support_inter_join (p : H.Walk a b) (q : H.Walk b c)
    (h : (p.append q).IsPath) : ∀ v ∈ p.support, v ∈ q.support → v = b := by
  have hn := h.support_nodup
  rw [support_append, List.nodup_append'] at hn
  intro v hp hq
  rw [← q.cons_tail_support, List.mem_cons] at hq
  exact hq.elim id (fun hq => (List.disjoint_left.mp hn.2.2 hp hq).elim)

/-- A common center and a path to every port, with no other common arm vertices. -/
structure Family {P : Type*} (H : SimpleGraph X) (ports : P → X) where
  center : X
  arm : ∀ i, H.Walk center (ports i)
  simple : ∀ i, (arm i).IsPath
  disjoint : ∀ ⦃i j⦄, i ≠ j → ∀ v ∈ (arm i).support, v ∈ (arm j).support → v = center

private def threePorts (a b c : X) : Fin 3 → X :=
  Fin.cases a (Fin.cases b (fun _ => c))

/-- A shortest path from the third port to the path between the first two gives the center. -/
theorem three_paths (h : H.Preconnected) (a b c : X) : Nonempty (Family H (threePorts a b c)) := by
  classical
  obtain ⟨p, hp⟩ := (h a b).exists_isPath
  let possible (n : ℕ) := ∃ x ∈ p.support, ∃ q : H.Walk c x, q.IsPath ∧ q.length = n
  have hex : ∃ n, possible n := by
    obtain ⟨q, hq⟩ := (h c a).exists_isPath
    exact ⟨q.length, a, p.start_mem_support, q, hq, rfl⟩
  obtain ⟨x, hx, q, hq, heq⟩ := Nat.find_spec hex
  have min_q (u : X) (hp' : u ∈ p.support) (hq' : u ∈ q.support) : u = x := by
    by_contra ne
    have hshort := length_takeUntil_lt_length hq' ne
    have le := Nat.find_min' hex ⟨u, hp', q.takeUntil u hq', hq.takeUntil hq', rfl⟩
    omega
  let l := p.takeUntil x hx
  let r := p.dropUntil x hx
  have hl : l.IsPath := hp.takeUntil hx
  have hr : r.IsPath := hp.dropUntil hx
  have hcat : (l.append r).IsPath := p.take_spec hx ▸ hp
  have hd₁ (u : X) (hu : u ∈ l.reverse.support) (hv : u ∈ r.support) : u = x :=
    support_inter_join l r hcat u (by simpa [support_reverse] using hu) hv
  have hd₂ (u : X) (hu : u ∈ l.reverse.support) (hv : u ∈ q.reverse.support) : u = x :=
    min_q u (p.support_takeUntil_subset_support hx (by simpa [support_reverse] using hu))
      (by simpa [support_reverse] using hv)
  have hd₃ (u : X) (hu : u ∈ r.support) (hv : u ∈ q.reverse.support) : u = x :=
    min_q u (p.support_dropUntil_subset_support hx hu) (by simpa [support_reverse] using hv)
  let arms : ∀ i : Fin 3, H.Walk x (threePorts a b c i) :=
    Fin.cases l.reverse (Fin.cases r (fun _ => q.reverse))
  refine ⟨⟨x, arms, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact (isPath_reverse_iff l).mpr hl
    · exact hr
    · exact (isPath_reverse_iff q).mpr hq
  · intro i j hij u hi hj
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd₁ u hi hj
    · exact hd₂ u hi hj
    · exact hd₁ u hj hi
    · exact (hij rfl).elim
    · exact hd₃ u hi hj
    · exact hd₂ u hj hi
    · exact hd₃ u hj hi
    · exact (hij rfl).elim

/-- Any selection of up to three indexed ports admits such a family. -/
theorem exists_family {P : Type*} [Fintype P] (port : P → X) (h : H.Connected)
    (bound : Fintype.card P ≤ 3) : Nonempty (Family H port) := by
  classical
  let e : P ↪ Fin 3 := (Fintype.equivFin P).toEmbedding.trans (Fin.castLEEmb bound)
  let fallback := Classical.choice h.nonempty
  let label (j : Fin 3) : X :=
    if hp : ∃ i, e i = j then port (Classical.choose hp) else fallback
  have hlabel (i : P) : label (e i) = port i := by
    have hex : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [label, dif_pos hex, e.injective (Classical.choose_spec hex)]
  have hthree (j : Fin 3) : threePorts (label 0) (label 1) (label 2) j = label j := by
    fin_cases j <;> rfl
  obtain ⟨T⟩ := three_paths h.preconnected (label 0) (label 1) (label 2)
  let castEq (i : P) : threePorts (label 0) (label 1) (label 2) (e i) = port i :=
    (hthree (e i)).trans (hlabel i)
  refine ⟨⟨T.center, fun i => (T.arm (e i)).copy rfl (castEq i), ?_, ?_⟩⟩
  · intro i
    simpa only [isPath_copy] using T.simple (e i)
  · intro i j ne u hi hj
    simp only [support_copy] at hi hj
    exact T.disjoint (e.injective.ne ne) u hi hj

end MinorArms

end DoubleTreeMinors

import DominatedMatrixGames.Ordered

namespace DominatedMatrixGames

noncomputable section

open Set Filter Topology

variable {A B : Type*} [Nonempty A] [Nonempty B]

/-- A word payoff with a uniform defect on joining two words. -/
structure WordPayoff (A B : Type*) where
  score : List (A × B) → ℝ
  zero_score : score [] = 0
  cost : ℝ
  cost_nonneg : 0 ≤ cost
  defect : ℝ
  defect_nonneg : 0 ≤ defect
  bound : ∀ w, |score w| ≤ cost * w.length
  join_upper : ∀ u v, score (u ++ v) ≤ score u + score v
  join_lower : ∀ u v, score u + score v - defect ≤ score (u ++ v)

namespace WordPayoff

variable (P : WordPayoff A B)

def finiteValue (n : ℕ) : ℝ := value A B n P.score

omit [Nonempty A] [Nonempty B] in
theorem boundedAt (n : ℕ) : BoundedAt n P.score (-(P.cost * n)) (P.cost * n) := by
  intro w hw
  simpa only [hw] using abs_le.mp (P.bound w)

theorem finiteValue_bounds (n : ℕ) :
    -(P.cost * n) ≤ P.finiteValue n ∧ P.finiteValue n ≤ P.cost * n :=
  value_bounds (P.boundedAt n)

theorem finiteValue_join (m n : ℕ) :
    P.finiteValue m + P.finiteValue n - P.defect ≤ P.finiteValue (m + n) ∧
      P.finiteValue (m + n) ≤ P.finiteValue m + P.finiteValue n := by
  let f (w : List (A × B)) := P.score (w.take m) + P.score (w.drop m)
  have hlen (w : List (A × B)) (hw : w.length = m + n) :
      (w.take m).length = m ∧ (w.drop m).length = n := by
    exact ⟨List.length_take_of_le (by omega), by simp [hw]⟩
  have hf : BoundedAt (m + n) f
      (-(P.cost * m) + -(P.cost * n)) (P.cost * m + P.cost * n) := by
    intro w hw
    obtain ⟨ha, hb⟩ := hlen w hw
    exact ⟨add_le_add (P.boundedAt m _ ha).1 (P.boundedAt n _ hb).1,
      add_le_add (P.boundedAt m _ ha).2 (P.boundedAt n _ hb).2⟩
  have hf' : BoundedAt (m + n) (fun w => f w + -P.defect)
      (-(P.cost * m) + -(P.cost * n) + -P.defect)
      (P.cost * m + P.cost * n + -P.defect) :=
    fun w hw => ⟨by dsimp only; linarith [(hf w hw).1],
      by dsimp only; linarith [(hf w hw).2]⟩
  have hvalue : value A B (m + n) f = P.finiteValue m + P.finiteValue n :=
    value_append_add (P.boundedAt m) (P.boundedAt n)
  constructor
  · have h := value_mono hf' (P.boundedAt (m + n)) fun w _ => by
      simpa only [f, sub_eq_add_neg, List.take_append_drop] using
        P.join_lower (w.take m) (w.drop m)
    rw [value_add_const hf, hvalue] at h
    simpa only [finiteValue, sub_eq_add_neg] using h
  · have h := value_mono (P.boundedAt (m + n)) hf fun w _ => by
      simpa only [f, List.take_append_drop] using P.join_upper (w.take m) (w.drop m)
    exact h.trans hvalue.le

theorem finiteValue_subadditive : Subadditive P.finiteValue :=
  fun m n => (P.finiteValue_join m n).2

def rate : ℝ := P.finiteValue_subadditive.lim

theorem mean_bounds (n : ℕ) :
    -P.cost ≤ P.finiteValue n / (n : ℝ) ∧ P.finiteValue n / (n : ℝ) ≤ P.cost := by
  by_cases hn : n = 0
  · simp [hn, P.cost_nonneg]
  have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨(le_div_iff₀ hpos).2 ?_, (div_le_iff₀ hpos).2 (P.finiteValue_bounds n).2⟩
  simpa only [neg_mul] using (P.finiteValue_bounds n).1

theorem mean_tendsto : Tendsto (fun n : ℕ => P.finiteValue n / n) atTop (𝓝 P.rate) :=
  P.finiteValue_subadditive.tendsto_lim
    ⟨-P.cost, by rintro _ ⟨n, rfl⟩; exact (P.mean_bounds n).1⟩

private theorem defect_subadditive : Subadditive (fun n => -P.finiteValue n + P.defect) := by
  intro m n
  have h := (P.finiteValue_join m n).1
  dsimp
  linarith

/-- Every horizon yields a one-sided enclosure of the limiting log value. -/
theorem rate_enclosure {n : ℕ} (hn : n ≠ 0) :
    (P.finiteValue n - P.defect) / n ≤ P.rate ∧ P.rate ≤ P.finiteValue n / n := by
  have hb : BddBelow (range fun k : ℕ => (-P.finiteValue k + P.defect) / (k : ℝ)) := by
    refine ⟨-P.cost, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = 0
    · simp [hk, P.cost_nonneg]
    have hpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    apply (le_div_iff₀ hpos).2
    linarith [(P.finiteValue_bounds k).2, P.defect_nonneg]
  have ht : Tendsto (fun k : ℕ => P.defect / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun k : ℕ => (-P.finiteValue k + P.defect) / (k : ℝ))
      atTop (𝓝 (-P.rate)) := by
    simpa only [add_div, neg_div, add_zero] using P.mean_tendsto.neg.add ht
  have hrate := tendsto_nhds_unique (P.defect_subadditive.tendsto_lim hb) hs
  have hlow := P.defect_subadditive.lim_le_div hb hn
  rw [hrate] at hlow
  refine ⟨?_, P.finiteValue_subadditive.lim_le_div
    ⟨-P.cost, by rintro _ ⟨k, rfl⟩; exact (P.mean_bounds k).1⟩ hn⟩
  rw [sub_div]
  rw [add_div, neg_div] at hlow
  linarith

end WordPayoff

end

end DominatedMatrixGames

import GaussianLine.Reduce
import GaussianLine.MulDense

/-!
# Descent to a base interval of lengths
-/

set_option autoImplicit false

namespace GaussianLine

/-- Every two contiguous intervals of length `n` have a coprime mapping (in terms of indices). -/
def Good (α₀ δ : GaussianInt) (n : ℕ) : Prop :=
  ∀ k : ℤ, ∃ g : ℤ → ℤ, Set.BijOn g (Set.Ico k (k + n)) (Set.Ico (k + n) (k + 2 * n)) ∧
    ∀ j ∈ Set.Ico k (k + n), IsCoprime (pt α₀ δ j) (pt α₀ δ (g j))

theorem Good.descent {α₀ δ : GaussianInt} (h : IsCoprime α₀ δ) {m n M : ℕ}
    (hm : Good α₀ δ m) (hM : IsInert (lineDet α₀ δ) M) (hmn : m ≤ n) (hadd : m + n = M) :
    Good α₀ δ n := by
  intro k
  obtain ⟨g, hg, hgc⟩ := hm (k + n - m)
  have hmn' : (m : ℤ) ≤ n := by exact_mod_cast hmn
  have hM' : (M : ℤ) = m + n := by exact_mod_cast hadd.symm
  refine ⟨fun j => if j < k + n - m then j + M else g j, ?_, ?_⟩
  · have hmaps : ∀ j, k + n - m ≤ j → j < k + n → k + n ≤ g j ∧ g j < k + n + m := by
      intro j h1 h2
      have := hg.mapsTo (show j ∈ Set.Ico (k + n - m : ℤ) (k + n - m + m) from
        ⟨h1, by linarith⟩)
      obtain ⟨a, b⟩ := this
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j ⟨h1, h2⟩
      dsimp only
      split_ifs with hj
      · exact ⟨by linarith, by linarith⟩
      · obtain ⟨a, b⟩ := hmaps j (by linarith) h2
        exact ⟨a, by linarith⟩
    · intro i ⟨i1, i2⟩ j ⟨j1, j2⟩ hij
      dsimp only at hij
      split_ifs at hij with hi hj hj
      · linarith
      · have := hmaps j (by linarith) j2
        linarith [this.2]
      · have := hmaps i (by linarith) i2
        linarith [this.2]
      · exact hg.injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hij
    · intro y ⟨y1, y2⟩
      by_cases hy : y < k + n + m
      · obtain ⟨j, ⟨j1, j2⟩, hj⟩ := hg.surjOn (show y ∈ Set.Ico (k + n - m + m : ℤ)
          (k + n - m + 2 * m) from ⟨by linarith, by linarith⟩)
        refine ⟨j, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only
        rw [if_neg (by linarith), hj]
      · refine ⟨y - M, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only
        rw [if_pos (by linarith)]
        ring
  · intro j ⟨h1, h2⟩
    dsimp only
    split_ifs with hj
    · exact hM.shift h (by ring)
    · exact hgc j ⟨by linarith, by linarith⟩

/-- If all lengths in `[B, 1.02 B]` are good and `B` is large, all lengths `≥ B` are good. -/
theorem good_of_base {α₀ δ : GaussianInt} (h : IsCoprime α₀ δ) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hpi : IsInert (lineDet α₀ δ) p)
    (hqi : IsInert (lineDet α₀ δ) q) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → (∀ n, B ≤ n → 100 * n ≤ 102 * B → Good α₀ δ n) →
      ∀ n, B ≤ n → Good α₀ δ n := by
  obtain ⟨R₀, hR₀⟩ := exists_pow_mul_pow hp hq hpq (θ := 201 / 200) (by norm_num)
  obtain ⟨B₁, hB₁⟩ := exists_nat_ge R₀
  refine ⟨B₁ + 1000, fun B hB hbase n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hsmall : 100 * n ≤ 102 * B
    · exact hbase n hn hsmall
    have hBR : (B₁ : ℝ) + 1000 ≤ B := by exact_mod_cast hB
    have hnR : (102 : ℝ) * B < 100 * n := by exact_mod_cast not_le.1 hsmall
    obtain ⟨x, y, h1, h2⟩ := hR₀ ((n : ℝ) + B) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    set M : ℕ := p ^ x * q ^ y with hM
    have hMR : (M : ℝ) = (p : ℝ) ^ x * (q : ℝ) ^ y := by rw [hM]; push_cast; rfl
    rw [← hMR] at h1 h2
    have h1' : n + B ≤ M := by exact_mod_cast h1
    have h2' : M < 2 * n := by
      have : (M : ℝ) < 2 * n := by linarith
      exact_mod_cast this
    have hMi : IsInert (lineDet α₀ δ) M := (hpi.pow x).mul (hqi.pow y)
    exact (ih (M - n) (by omega) (by omega)).descent h hMi (by omega) (by omega)

end GaussianLine

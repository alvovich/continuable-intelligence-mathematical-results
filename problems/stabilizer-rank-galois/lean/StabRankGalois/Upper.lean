import StabRankGalois.Galois

set_option autoImplicit false

/-!
# The upper bounds

Explicit decompositions of two, three and four copies of `T`.
-/

namespace StabRankGalois

open Matrix Complex

variable {m : ℕ}

open Classical in
/-- The explicit stabilizer state with support `x₀ + U` and the phase `phase l B`. -/
noncomputable def explicit (U : Submodule (ZMod 2) (Bits m)) (x₀ l : Bits m)
    (B : Matrix (Fin m) (Fin m) (ZMod 2)) : Bits m → ℂ :=
  fun x => if x + x₀ ∈ U then 1 * phase l B x else 0

lemma isStabilizer_explicit' (U : Submodule (ZMod 2) (Bits m)) (x₀ l : Bits m)
    (B : Matrix (Fin m) (Fin m) (ZMod 2)) : IsStabilizer (explicit U x₀ l B) :=
  isStabilizer_explicit U x₀ 1 one_ne_zero l B

lemma explicit_of_mem {U : Submodule (ZMod 2) (Bits m)} {x₀ l : Bits m}
    {B : Matrix (Fin m) (Fin m) (ZMod 2)} {x : Bits m} (h : x + x₀ ∈ U) :
    explicit U x₀ l B x = phase l B x := by simp [explicit, h]

lemma explicit_of_notMem {U : Submodule (ZMod 2) (Bits m)} {x₀ l : Bits m}
    {B : Matrix (Fin m) (Fin m) (ZMod 2)} {x : Bits m} (h : x + x₀ ∉ U) :
    explicit U x₀ l B x = 0 := by simp [explicit, h]

lemma magic_apply (x : Bits m) : magic m x = ∏ j, if x j = 0 then 1 else ζ := rfl

/-- The bit strings with equal bits at `j` and `k`. -/
def equalBits (j k : Fin m) : Submodule (ZMod 2) (Bits m) :=
  LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin m => ZMod 2) j
    + LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin m => ZMod 2) k)

lemma mem_equalBits {j k : Fin m} {x : Bits m} : x ∈ equalBits j k ↔ x j + x k = 0 := by
  simp [equalBits]

theorem isCombination_two : IsCombination (magic 2) 2 := by
  refine ⟨![explicit (equalBits 0 1) 0 ![1, 0] 0, explicit (equalBits 0 1) ![1, 0] 0 0], ?_,
    ![1, ζ], ?_⟩
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact isStabilizer_explicit' ..
    · obtain rfl := Subsingleton.elim j 0
      exact isStabilizer_explicit' ..
  · funext x
    obtain ⟨a, b, rfl⟩ : ∃ a b : ZMod 2, x = ![a, b] :=
      ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [magic_apply, explicit, mem_equalBits, phase, ipow_zero, ipow_one, sgn_zero,
        Fin.prod_univ_two, one_add_one2]
    linear_combination ζ_sq

set_option linter.flexible false in
theorem isCombination_three : IsCombination (magic 3) 3 := by
  refine ⟨![explicit ⊤ 0 ![1, 1, 1] 0, explicit ⊤ 0 ![1, 1, 1] !![0, 1, 1; 0, 0, 1; 0, 0, 0],
    explicit (equalBits 0 1 ⊓ equalBits 1 2) 0 0 0], ?_,
    ![-I * (1 + ζ) / 2, I * (1 + ζ) / 2 - I * ζ, 1 + I * ζ], ?_⟩
  · intro j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
    · exact isStabilizer_explicit' ..
    · exact isStabilizer_explicit' ..
    · obtain rfl := Subsingleton.elim j 0
      exact isStabilizer_explicit' ..
  · funext x
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ZMod 2, x = ![a, b, c] :=
      ⟨x 0, x 1, x 2, by ext i; fin_cases i <;> rfl⟩
    have hI := I_sq
    have hz := ζ_sq
    rw [Finset.sum_apply, Fin.sum_univ_three, magic_apply, Fin.prod_univ_three]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      rcases zmod2_cases c with rfl | rfl <;>
      simp [explicit, mem_equalBits, phase, ipow_zero, ipow_one, sgn_zero, sgn_one,
        Fin.prod_univ_three, one_add_one2, dotProduct, Matrix.mulVec, Fin.sum_univ_three] <;>
      first
        | ring1
        | linear_combination ζ * hI
        | linear_combination hz
        | linear_combination ζ * hz - hI

set_option linter.flexible false in
theorem isCombination_four : IsCombination (magic 4) 4 := by
  refine ⟨![explicit (equalBits 0 1 ⊓ equalBits 2 3) 0 ![1, 0, 1, 0] 0,
    explicit (equalBits 0 1 ⊓ equalBits 2 3) ![1, 0, 0, 0] ![0, 0, 1, 0] 0,
    explicit (equalBits 0 1 ⊓ equalBits 2 3) ![0, 0, 1, 0] ![1, 0, 0, 0] 0,
    explicit (equalBits 0 1 ⊓ equalBits 2 3) ![1, 0, 1, 0] 0 0], ?_, ![1, ζ, ζ, I], ?_⟩
  · intro j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j) j
    · exact isStabilizer_explicit' ..
    · exact isStabilizer_explicit' ..
    · exact isStabilizer_explicit' ..
    · obtain rfl := Subsingleton.elim j 0
      exact isStabilizer_explicit' ..
  · funext x
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ZMod 2, x = ![a, b, c, d] :=
      ⟨x 0, x 1, x 2, x 3, by ext i; fin_cases i <;> rfl⟩
    have hI := I_sq
    have hz := ζ_sq
    rw [Finset.sum_apply, Fin.sum_univ_four, magic_apply, Fin.prod_univ_four]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;>
      simp [explicit, mem_equalBits, phase, ipow_zero, ipow_one, sgn_zero,
        Fin.prod_univ_four, one_add_one2] <;>
      first
        | linear_combination hz
        | linear_combination ζ * hz
        | linear_combination (ζ ^ 2 + I) * hz + hI

end StabRankGalois

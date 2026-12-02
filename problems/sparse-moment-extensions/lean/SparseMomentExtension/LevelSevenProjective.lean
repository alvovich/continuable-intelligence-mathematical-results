import SparseMomentExtension.ProjectivePrefix
import SparseMomentExtension.Duality

/-!
# Real projective closure for the ten retained ternary quartics
-/

open MvPolynomial Set

namespace SparseMomentExtension.LevelSeven

/-- The cubic indices of the three pure cubes. -/
def pure : Fin 3 → Fin 10 := ![0, 6, 9]

/-- Monomial index of the cube chart's mixed monomial (x_k^2x_j). -/
def mixed (k : Fin 3) (j : Fin 3) : Fin 10 := ![![0, 1, 2], ![3, 6, 7], ![5, 8, 9]] k j

/-- The actual shared cubic evaluated over any commutative monoid. -/
noncomputable def cubicAt {K : Type*} [CommMonoid K] (x : Fin 3 → K) (i : Fin 10) : K :=
  x 0 ^ (cubicExponent i).1 * x 1 ^ (cubicExponent i).2.1 * x 2 ^ (cubicExponent i).2.2

private theorem cubic_total (i : Fin 10) :
    (cubicExponent i).1 + (cubicExponent i).2.1 + (cubicExponent i).2.2 = 3 := by
  rw [cubicExponent_coordinates]
  fin_cases i <;> decide

private theorem cubicAt_real (x : Point) (i : Fin 10) :
    cubicAt x i = cubic x i := rfl

/-- Scalar multiples of the actual retained quartic lift with unrestricted tails.
The retained quartics are (x_0) times the ten shared cubics. -/
noncomputable def generators (K : Type*) [CommRing K] : Set (Index → K) :=
  {v | ∃ x : Fin 3 → K, ∃ s : K, s ≠ 0 ∧ ∀ i : Fin 10,
    v (.inl i) = s * (x 0 * cubicAt x i) }

theorem generators_real : generators ℝ = rawPrefix := by
  ext p
  constructor
  · rintro ⟨x, s, hs, hv⟩
    exact ⟨x, s, hs, fun i => by rw [prefix_factor, ← cubicAt_real]; exact hv i⟩
  · rintro ⟨x, s, hs, hv⟩
    exact ⟨x, s, hs, fun i => by rw [cubicAt_real, ← prefix_factor]; exact hv i⟩

private theorem ofReal_generators :
    Set.MapsTo (fun (p : Index → ℝ) i ↦ (p i : ℂ)) rawPrefix (generators ℂ) := by
  rw [← generators_real]
  rintro p ⟨x, s, hs, hp⟩
  refine ⟨fun i ↦ (x i : ℂ), (s : ℂ), Complex.ofReal_ne_zero.mpr hs, fun i => ?_⟩
  have hi := hp i
  unfold cubicAt at hi ⊢
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using congrArg Complex.ofReal hi

/-- The cubic equation obtained by comparing a coordinate to the pure cubes. -/
private theorem pure_relation {K : Type*} [CommRing K] {v : Index → K}
    (hv : v ∈ generators K) (i : Fin 10) :
    v (.inl i) ^ 3 = cubicAt (fun j => v (.inl (pure j))) i := by
  obtain ⟨x, s, _, h⟩ := hv
  rw [h i]
  simp_rw [cubicAt, h, cubicExponent_coordinates]
  fin_cases i <;> simp [pure, cubicAt, cubicExponent_coordinates] <;> ring

/-- The cubic identity reconstructing any coordinate from a pure cube and its mixed chart. -/
private theorem mixed_relation {K : Type*} [CommRing K] {v : Index → K}
    (hv : v ∈ generators K) (k : Fin 3) (i : Fin 10) :
    v (.inl (pure k)) ^ 2 * v (.inl i) =
      cubicAt (fun j => v (.inl (mixed k j))) i := by
  obtain ⟨x, s, _, h⟩ := hv
  rw [h (pure k), h i]
  simp_rw [cubicAt, h, cubicExponent_coordinates]
  fin_cases i <;> fin_cases k <;> simp [mixed, pure, cubicAt, cubicExponent_coordinates] <;> ring

private theorem cubicAt_homogeneous {K : Type*} [CommRing K] (f : Fin 3 → Index)
    (i : Fin 10) :
    (cubicAt (fun j ↦ X (R := K) (f j)) i).IsHomogeneous 3 := by
  unfold cubicAt
  simpa only [one_mul, cubic_total] using
    (((isHomogeneous_X K (f 0)).pow (cubicExponent i).1).mul
      ((isHomogeneous_X K (f 1)).pow (cubicExponent i).2.1)).mul
      ((isHomogeneous_X K (f 2)).pow (cubicExponent i).2.2)

private theorem eval_cubicAt {K : Type*} [CommRing K]
    (f : Fin 3 → Index) (v : Index → K) (i : Fin 10) :
    eval v (cubicAt (fun j ↦ X (R := K) (f j)) i) = cubicAt (fun j ↦ v (f j)) i := by
  simp [cubicAt, eval_mul, eval_pow, eval_X]

private theorem cubicAt_div (x : Point) (c : ℝ) (i : Fin 10) :
    cubicAt (fun j ↦ x j / c) i = cubicAt x i / c ^ 3 := by
  simp only [cubicAt, div_pow, div_mul_div_comm, ← pow_add, cubic_total]

/-- Recover a real point of the joined cubic variety from the two types of binomials. -/
private theorem exists_joined (p : Index → ℝ)
    (hpure : ∀ i, p (.inl i) ^ 3 = cubicAt (fun j ↦ p (.inl (pure j))) i)
    (hmixed : ∀ k i, p (.inl (pure k)) ^ 2 * p (.inl i) =
      cubicAt (fun j ↦ p (.inl (mixed k j))) i) :
    ∃ x : Point, ∃ t : Fin 5 → ℝ, p = joined x t := by
  by_cases h : ∃ k, p (.inl (pure k)) ≠ 0
  · obtain ⟨k, hk⟩ := h
    obtain ⟨a, ha⟩ := ToricDualSextics.real_cube_root (p (.inl (pure k)))
    have hn : a ≠ 0 := by
      intro haz
      exact hk (by simpa [haz] using ha.symm)
    let x : Point := fun j ↦ p (.inl (mixed k j)) / a ^ 2
    refine ⟨x, fun j ↦ p (.inr j), ?_⟩
    ext i
    cases i with
    | inl i =>
      change p (.inl i) = cubic x i
      rw [← cubicAt_real, show x = fun j ↦ p (.inl (mixed k j)) / a ^ 2 from rfl,
        cubicAt_div]
      apply (eq_div_iff (by positivity : (a ^ 2) ^ 3 ≠ 0)).mpr
      rw [← hmixed k i, ← ha]
      ring
    | inr _ => rfl
  · refine ⟨0, fun j ↦ p (.inr j), ?_⟩
    have hz (k : Fin 3) : p (.inl (pure k)) = 0 := not_ne_iff.mp fun hn => h ⟨k, hn⟩
    have hzero (i : Fin 10) : cubicAt (0 : Point) i = 0 := by
      rw [cubicAt, cubicExponent_coordinates]
      fin_cases i <;> norm_num
    ext i
    cases i with
    | inl i =>
      change p (.inl i) = cubic 0 i
      have hp := hpure i
      simp only [hz] at hp
      rw [show (fun _ : Fin 3 ↦ (0 : ℝ)) = (0 : Point) from rfl, hzero] at hp
      rw [← cubicAt_real, hzero]
      exact eq_zero_of_pow_eq_zero hp
    | inr _ => rfl

/-- The literal complex vanishing equations cut out exactly the real Euclidean prefix closure. -/
theorem realProjectiveCone_eq_closure : realProjectiveCone (generators ℂ) = closure rawPrefix := by
  refine le_antisymm ?_ (real_closure_subset_realProjectiveCone ofReal_generators)
  intro p hp
  have hpure (i : Fin 10) : p (.inl i) ^ 3 = cubicAt (fun j ↦ p (.inl (pure j))) i := by
    have he := eval_eq_of_homogeneous_equality hp
      ((isHomogeneous_X ℂ (.inl i)).pow 3) (cubicAt_homogeneous (fun j ↦ .inl (pure j)) i)
      (fun v hv => by simpa [eval_pow, eval_X, eval_cubicAt] using pure_relation hv i)
    have hc : (p (.inl i) : ℂ) ^ 3 =
        cubicAt (fun j ↦ (p (.inl (pure j)) : ℂ)) i := by
      simpa [eval_pow, eval_X, eval_cubicAt] using he
    unfold cubicAt at hc ⊢
    dsimp only at hc ⊢
    exact_mod_cast hc
  have hmixed (k : Fin 3) (i : Fin 10) :
      p (.inl (pure k)) ^ 2 * p (.inl i) =
        cubicAt (fun j ↦ p (.inl (mixed k j))) i := by
    have he := eval_eq_of_homogeneous_equality hp
      (((isHomogeneous_X ℂ (.inl (pure k))).pow 2).mul (isHomogeneous_X ℂ (.inl i)))
      (cubicAt_homogeneous (fun j ↦ .inl (mixed k j)) i)
      (fun v hv => by simpa [eval_mul, eval_pow, eval_X, eval_cubicAt] using mixed_relation hv k i)
    have hc : (p (.inl (pure k)) : ℂ) ^ 2 * (p (.inl i) : ℂ) =
        cubicAt (fun j ↦ (p (.inl (mixed k j)) : ℂ)) i := by
      simpa [eval_mul, eval_pow, eval_X, eval_cubicAt] using he
    unfold cubicAt at hc ⊢
    dsimp only at hc ⊢
    exact_mod_cast hc
  obtain ⟨x, t, rfl⟩ := exists_joined p hpure hmixed
  exact joined_mem_closure x t

/-- The existing real-polynomial prefix set agrees with the literal projective definition. -/
theorem algebraicPrefix_eq_realProjectiveCone :
    algebraicPrefix = realProjectiveCone (generators ℂ) := by
  rw [realProjectiveCone_eq_closure]
  refine le_antisymm ?_ closure_subset_algebraicPrefix
  intro p hp
  have elim {f g : MvPolynomial Index ℝ} (hfg : ∀ v ∈ rawPrefix, eval v f = eval v g) :
      eval p f = eval p g := by
    have h := hp (f - g) (fun v hv => by simp [hfg v hv])
    simpa [sub_eq_zero] using h
  have hpure (i : Fin 10) : p (.inl i) ^ 3 = cubicAt (fun j ↦ p (.inl (pure j))) i := by
    have h := elim (f := X (.inl i) ^ 3) (g := cubicAt (fun j ↦ X (.inl (pure j))) i)
      (fun v hv => by
        rw [← generators_real] at hv
        simpa [eval_pow, eval_X, eval_cubicAt] using pure_relation hv i)
    simpa [eval_pow, eval_X, eval_cubicAt] using h
  have hmixed (k : Fin 3) (i : Fin 10) :
      p (.inl (pure k)) ^ 2 * p (.inl i) =
        cubicAt (fun j ↦ p (.inl (mixed k j))) i := by
    have h := elim (f := X (.inl (pure k)) ^ 2 * X (.inl i))
      (g := cubicAt (fun j ↦ X (.inl (mixed k j))) i)
      (fun v hv => by
        rw [← generators_real] at hv
        simpa [eval_mul, eval_pow, eval_X, eval_cubicAt] using mixed_relation hv k i)
    simpa [eval_mul, eval_pow, eval_X, eval_cubicAt] using h
  obtain ⟨x, t, rfl⟩ := exists_joined p hpure hmixed
  exact joined_mem_closure x t

end SparseMomentExtension.LevelSeven

import Isoholonomic.Frames.ExactMinimum.IsoholonomicJointDiagonal
import Isoholonomic.Frames.ExactMinimum.SpectralPhaseGrouping
import Isoholonomic.Frames.ExactMinimum.IsoholonomicSectorBlocks

/-! # Normal endpoint in joint computational and normal coordinates -/

namespace Isoholonomic.EndpointCoordinates

open Matrix NormedSpace
open Isoholonomic.JointDiagonal Isoholonomic.SpectralPhaseGrouping Isoholonomic.SectorBlocks
open scoped Matrix Matrix.Norms.L2Operator

variable {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]

omit [DecidableEq n] [DecidableEq d] in
private theorem block_unitary_mul_conj (U : Matrix n n ℂ) (V : Matrix d d ℂ)
    (A : Matrix n n ℂ) (B : Matrix n d ℂ) (C : Matrix d n ℂ) (D : Matrix d d ℂ) :
    fromBlocks U 0 0 V * fromBlocks A B C D * (fromBlocks U 0 0 V)ᴴ =
      fromBlocks (U * A * Uᴴ) (U * B * Vᴴ) (V * C * Uᴴ) (V * D * Vᴴ) := by
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add]

private theorem block_mem_unitary (U : Matrix n n ℂ) (V : Matrix d d ℂ)
    (hU : U ∈ unitary (Matrix n n ℂ)) (hV : V ∈ unitary (Matrix d d ℂ)) :
    fromBlocks U 0 0 V ∈ unitary (Matrix (n ⊕ d) (n ⊕ d) ℂ) := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (fromBlocks U 0 0 V)ᴴ * fromBlocks U 0 0 V = 1
  have hU' : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hV' : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hV
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, hU', hV', fromBlocks_one]

private theorem exp_smul_block_conj (C H : Matrix (n ⊕ d) (n ⊕ d) ℂ)
    (hC : C ∈ unitary (Matrix (n ⊕ d) (n ⊕ d) ℂ)) (z : ℂ) :
    exp (z • (C * H * Cᴴ)) = C * exp (z • H) * Cᴴ := by
  let W : (Matrix (n ⊕ d) (n ⊕ d) ℂ)ˣ := ⟨C, Cᴴ, Unitary.mul_star_self_of_mem hC,
    Unitary.star_mul_self_of_mem hC⟩
  have hscale : z • (C * H * Cᴴ) = C * (z • H) * Cᴴ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hscale]
  exact Matrix.exp_units_conj W (z • H)

private theorem cancel_unitary_block_conj (C X Y : Matrix (n ⊕ d) (n ⊕ d) ℂ)
    (hC : C ∈ unitary (Matrix (n ⊕ d) (n ⊕ d) ℂ))
    (h : C * X * Cᴴ = C * Y * Cᴴ) : X = Y := by
  have hinv : Cᴴ * C = 1 := Unitary.star_mul_self_of_mem hC
  have h' := congrArg (fun M => Cᴴ * M * C) h
  simpa only [← mul_assoc Cᴴ C X, ← mul_assoc Cᴴ C Y, mul_assoc _ Cᴴ C, hinv,
    one_mul, mul_one] using (show (Cᴴ * (C * X) * Cᴴ) * C =
      (Cᴴ * (C * Y) * Cᴴ) * C by simpa only [Matrix.mul_assoc] using h')

private theorem phase_neg_eq (q : ℝ) :
    Complex.exp (-(2 * Real.pi * Complex.I) * (q : ℂ)) = phase (-q) := by
  unfold phase
  congr 1
  push_cast
  ring

private theorem phase_pos_eq (x : ℝ) :
    Complex.exp ((2 * Real.pi * Complex.I) * (x : ℂ)) = phase x := by
  unfold phase
  rw [mul_comm]

/-- A normal endpoint with free unitary complement, in joint diagonal coordinates. -/
theorem normal_endpoint_diagonal (A Γ : Matrix n n ℂ) (B : Matrix n d ℂ)
    (D : Matrix d d ℂ) (hA : A.IsHermitian) (hΓ : Γ ∈ unitary (Matrix n n ℂ))
    (hD : D ∈ unitary (Matrix d d ℂ))
    (h : exp ((2 * Real.pi * Complex.I : ℂ) • fromBlocks A B Bᴴ 0) =
      fromBlocks (Γ * exp ((2 * Real.pi * Complex.I : ℂ) • A)) 0 0 D) :
    ∃ (U : Matrix n n ℂ) (V : Matrix d d ℂ) (x q : n → ℝ) (r : d → ℝ),
      U ∈ unitary (Matrix n n ℂ) ∧ V ∈ unitary (Matrix d d ℂ) ∧
      (∀ i, 0 ≤ q i ∧ q i < 1) ∧ (∀ j, 0 ≤ r j ∧ r j < 1) ∧
      A = U * diagonal (fun i => (x i : ℂ)) * Uᴴ ∧
      Γ = U * diagonal (fun i => phase (-q i)) * Uᴴ ∧
      D = V * diagonal (fun j => phase (-r j)) * Vᴴ ∧
      let B' := Uᴴ * B * V
      let a := fun i => phase (x i - q i)
      let b := fun j => phase (-r j)
      exp ((2 * Real.pi * Complex.I : ℂ) •
        fromBlocks (diagonal fun i => (x i : ℂ)) B' B'ᴴ 0) = diagonal (Sum.elim a b) ∧
      (∀ i j, a i ≠ b j → B' i j = 0) := by
  let z : ℂ := 2 * Real.pi * Complex.I
  have hAΓ := (endpoint_blocks A Γ B D z h).1
  obtain ⟨U, x, q, hU, hq, hAU, hΓU⟩ := hermitian_unitary_joint_diagonal A Γ hA hΓ hAΓ
  obtain ⟨V, _, r, hV, hr, _, hDV⟩ := hermitian_unitary_joint_diagonal 0 D
    (by simp [Matrix.IsHermitian]) hD (Commute.zero_left D)
  simp only [phase_neg_eq] at hΓU hDV
  refine ⟨U, V, x, q, r, hU, hV, hq, hr, hAU, hΓU, hDV, ?_⟩
  intro B' a b
  let C := fromBlocks U 0 0 V
  let H' := fromBlocks (diagonal fun i => (x i : ℂ)) B' B'ᴴ 0
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hU'U : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hVV : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  have hC : C ∈ unitary (Matrix (n ⊕ d) (n ⊕ d) ℂ) := block_mem_unitary U V hU hV
  have hB : U * B' * Vᴴ = B := by
    dsimp only [B']
    rw [← Matrix.mul_assoc U (Uᴴ * B) V, ← Matrix.mul_assoc U Uᴴ B, hUU, Matrix.one_mul,
      Matrix.mul_assoc B V Vᴴ, hVV, Matrix.mul_one]
  have hB' : V * B'ᴴ * Uᴴ = Bᴴ := by
    have hb := congrArg Matrix.conjTranspose hB
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      using hb
  have hH : C * H' * Cᴴ = fromBlocks A B Bᴴ 0 := by
    dsimp only [C, H']
    rw [block_unitary_mul_conj, ← hAU, hB, hB', Matrix.mul_zero, Matrix.zero_mul]
  have hEA : exp (z • A) = U * diagonal (fun i => phase (x i)) * Uᴴ := by
    rw [hAU, exp_smul_unitary_diagonal U hU]
    simp only [z, phase_pos_eq]
  have hphase (i : n) : phase (-q i) * phase (x i) = a i := by
    rw [← phase_add]
    change phase (-q i + x i) = phase (x i - q i)
    congr 1
    ring
  have hphaseD : diagonal (fun i => phase (-q i)) * diagonal (fun i => phase (x i)) =
      diagonal a := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext hphase)
  have hTop : Γ * exp (z • A) = U * diagonal a * Uᴴ := by
    rw [hΓU, hEA]
    simp only [mul_assoc, ← mul_assoc Uᴴ U, hU'U, one_mul]
    rw [← mul_assoc (diagonal fun i => phase (-q i)) (diagonal fun i => phase (x i)) Uᴴ,
      hphaseD]
  have hTarget : C * diagonal (Sum.elim a b) * Cᴴ =
      fromBlocks (Γ * exp (z • A)) 0 0 D := by
    rw [← Matrix.fromBlocks_diagonal]
    dsimp only [C]
    rw [block_unitary_mul_conj, ← hTop, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.zero_mul]
    exact congrArg (fun M => fromBlocks (Γ * exp (z • A)) 0 0 M) hDV.symm
  have heq : exp (z • H') = diagonal (Sum.elim a b) := by
    apply cancel_unitary_block_conj C _ _ hC
    rw [← exp_smul_block_conj C H' hC z, hH, h, hTarget]
  refine ⟨heq, ?_⟩
  have heq' : exp (z • fromBlocks (diagonal fun i => (x i : ℂ)) B' B'ᴴ 0) =
      fromBlocks (diagonal a) 0 0 (diagonal b) := by
    rw [Matrix.fromBlocks_diagonal]
    exact heq
  have htop : diagonal (fun i => phase (-q i)) * exp (z • diagonal (fun i => (x i : ℂ))) =
      diagonal a := by
    rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    change phase (-q i) * Complex.exp (z * (x i : ℂ)) = a i
    rw [phase_pos_eq]
    exact hphase i
  have hinter := (endpoint_blocks (diagonal fun i => (x i : ℂ))
    (diagonal fun i => phase (-q i)) B' (diagonal b) z
    (heq'.trans (by rw [htop]))).2.1
  rw [htop] at hinter
  exact intertwiner_zero_of_phase_ne a b B' hinter


omit [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d] in
/-- The endpoint phases that actually occur among the computational and normal coordinates. -/
abbrev PhaseIndex (x q : n → ℝ) (r : d → ℝ) :=
  Set.range (Sum.elim (fun i => phase (x i - q i)) (fun j => phase (-r j)))

omit [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d] in
/-- The endpoint phase label of a computational coordinate. -/
noncomputable def computationalPhase (x q : n → ℝ) (r : d → ℝ) (i : n) : PhaseIndex x q r :=
  ⟨phase (x i - q i), Sum.inl i, rfl⟩

omit [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d] in
/-- The endpoint phase label of a normal coordinate. -/
noncomputable def normalPhase (x q : n → ℝ) (r : d → ℝ) (j : d) : PhaseIndex x q r :=
  ⟨phase (-r j), Sum.inr j, rfl⟩

omit [DecidableEq n] [DecidableEq d] in
noncomputable instance phaseIndexFintype (x q : n → ℝ) (r : d → ℝ) : Fintype (PhaseIndex x q r) :=
  (Set.finite_range (Sum.elim (fun i => phase (x i - q i)) (fun j => phase (-r j)))).fintype

omit [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d] in
private theorem phaseIndex_exists_real (x q : n → ℝ) (r : d → ℝ) (c : PhaseIndex x q r) :
    ∃ β : ℝ, phase β = c.val := by
  obtain ⟨i | j, hij⟩ := c.property
  · exact ⟨x i - q i, hij⟩
  · exact ⟨-r j, hij⟩

/-- In each phase sector, full eigenvalues lie on an integer lattice. Computational
eigenvalues lie on the same lattice translated by their individual gate phases. -/
theorem sector_eigenvalue_lattices (x q : n → ℝ) (r : d → ℝ) (B : Matrix n d ℂ)
    (he : exp ((2 * Real.pi * Complex.I : ℂ) •
        fromBlocks (diagonal fun i => (x i : ℂ)) B Bᴴ 0) =
      diagonal (Sum.elim (fun i => phase (x i - q i)) (fun j => phase (-r j))))
    (hB : ∀ i j, phase (x i - q i) ≠ phase (-r j) → B i j = 0)
    (c : PhaseIndex x q r) :
    ∃ β : ℝ, phase β = c.val ∧
      (∀ i : {i // computationalPhase x q r i = c}, ∃ k : ℤ,
        x i.val - β = (k : ℝ) + q i.val) ∧
      ∀ j, ∃ k : ℤ,
        (normalSector_isHermitian (computationalPhase x q r) (normalPhase x q r) x B c).eigenvalues
          j -
          β = (k : ℝ) := by
  classical
  obtain ⟨β, hβ⟩ := phaseIndex_exists_real x q r c
  refine ⟨β, hβ, ?_, ?_⟩
  · intro i
    apply compression_eigenvalue_congruence
    rw [← phase_add]
    have hi := congrArg Subtype.val i.property
    change phase (x i.val - q i.val) = c.val at hi
    rw [hβ, ← hi]
    congr 1
    ring
  · intro j
    apply full_eigenvalue_congruence _ β _ j
    rw [hβ]
    apply normalSector_exp_eq_scalar _ _ _ _ (fun i j hne => hB i j (fun h => hne (Subtype.ext h)))
      _ Subtype.val _ c
    convert he using 2
    funext i
    cases i <;> rfl

omit [DecidableEq d] in
/-- Squared generator traces sum over the finite set of actual endpoint phases. -/
theorem phase_sectors_trace_mul_self (x q : n → ℝ) (r : d → ℝ) (B : Matrix n d ℂ)
    (hB : ∀ i j, phase (x i - q i) ≠ phase (-r j) → B i j = 0) :
    let H := fromBlocks (diagonal fun i => (x i : ℂ)) B Bᴴ 0
    (H * H).trace = ∑ c : PhaseIndex x q r,
      let M := normalSector (computationalPhase x q r) (normalPhase x q r) x B c
      (M * M).trace := by
  classical
  exact normalSector_trace_mul_self (computationalPhase x q r) (normalPhase x q r) x B
    (fun i j hne => hB i j (fun h => hne (Subtype.ext h)))

#print axioms normal_endpoint_diagonal
#print axioms sector_eigenvalue_lattices
#print axioms phase_sectors_trace_mul_self

end Isoholonomic.EndpointCoordinates

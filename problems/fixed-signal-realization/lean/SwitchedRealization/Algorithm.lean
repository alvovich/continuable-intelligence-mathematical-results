import SwitchedRealization.Model

open Matrix Set

namespace SwitchedRealization

noncomputable section

private abbrev V := State 3
private abbrev Space := Submodule ℝ V
private abbrev EndMatrix := Matrix (Fin 3) (Fin 3) ℝ

private def invariant (A : EndMatrix) (U : Space) : Prop :=
  ∀ x ∈ U, A *ᵥ x ∈ U

private def hull (A : EndMatrix) (U : Space) : Space :=
  sInf {W | U ≤ W ∧ invariant A W}

private def core (A : EndMatrix) (U : Space) : Space :=
  sSup {W | W ≤ U ∧ invariant A W}

private theorem le_hull (A : EndMatrix) (U : Space) : U ≤ hull A U :=
  le_sInf fun _ h => h.1

private theorem hull_invariant (A : EndMatrix) (U : Space) : invariant A (hull A U) :=
  fun x hx => Submodule.mem_sInf.2 fun W hW => hW.2 x (Submodule.mem_sInf.1 hx W hW)

private theorem hull_zero (U : Space) : hull 0 U = U := by
  apply le_antisymm _ (le_hull _ _)
  exact sInf_le ⟨le_rfl, fun x _ => by simp⟩

private theorem core_le (A : EndMatrix) (U : Space) : core A U ≤ U :=
  sSup_le fun _ h => h.1

private theorem core_invariant (A : EndMatrix) (U : Space) : invariant A (core A U) := by
  suffices h : core A U ≤ (core A U).comap A.mulVecLin by
    exact fun x hx => h hx
  exact sSup_le fun W hW _ hx => le_sSup hW (hW.2 _ hx)

private theorem core_zero (U : Space) : core 0 U = U := by
  apply le_antisymm (core_le _ _) _
  exact le_sSup ⟨le_rfl, fun x _ => by simp⟩

private def localReach (m : Mode 3) : Space :=
  hull m.A (Submodule.span ℝ {m.B})

private def row (m : Mode 3) : V →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ m.C

private def localUnobs (m : Mode 3) : Space :=
  core m.A (LinearMap.ker (row m))

/-- The three extended reachable spaces from equation (11). -/
def reach₀ : Space := localReach original.mode₀
def reach₁ : Space :=
  localReach original.mode₁ ⊔ hull original.mode₁.A (reach₀.map original.J₁.mulVecLin)
def reach₂ : Space :=
  localReach original.mode₂ ⊔ hull original.mode₂.A (reach₁.map original.J₂.mulVecLin)

/-- The three restricted unobservable spaces from equation (12). -/
def unobs₂ : Space := localUnobs original.mode₂
def unobs₁ : Space :=
  localUnobs original.mode₁ ⊓ core original.mode₁.A (unobs₂.comap original.J₂.mulVecLin)
def unobs₀ : Space :=
  localUnobs original.mode₀ ⊓ core original.mode₀.A (unobs₁.comap original.J₁.mulVecLin)

theorem reach₀_eq : reach₀ = Submodule.span ℝ {original.mode₀.B} :=
  hull_zero _

private theorem jump₁_eq : original.J₁.mulVecLin = LinearMap.id := by
  rw [show original.J₁ = 1 from rfl, Matrix.mulVecLin_one]

private theorem jump₂_eq : original.J₂.mulVecLin = LinearMap.id := by
  rw [show original.J₂ = 1 from rfl, Matrix.mulVecLin_one]

private theorem middle_action (x : V) :
    original.mode₁.A *ᵥ x = ![0, -x 2, x 1] := by
  ext i
  fin_cases i <;> simp [original, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem reach₁_eq : reach₁ = ⊤ := by
  suffices hh : hull original.mode₁.A reach₀ = ⊤ by
    simp [reach₁, jump₁_eq, hh]
  apply top_unique
  intro x _
  let W := hull original.mode₁.A reach₀
  have hInv := hull_invariant original.mode₁.A reach₀
  have hb : original.mode₀.B ∈ W :=
    le_hull _ _ (reach₀_eq ▸ Submodule.mem_span_singleton_self original.mode₀.B)
  have e₂ : ![0, 0, (1 : ℝ)] ∈ W := by
    have h := hInv _ hb
    change original.mode₁.A *ᵥ original.mode₀.B ∈ W at h
    rw [middle_action] at h
    simpa [original] using h
  have e₁ : ![0, (1 : ℝ), 0] ∈ W := by
    have h := W.neg_mem (hInv _ e₂)
    convert h using 1
    ext i
    fin_cases i <;> simp [middle_action]
  have e₀ : ![(1 : ℝ), 0, 0] ∈ W := by
    have h := W.sub_mem hb e₁
    convert h using 1
    ext i
    fin_cases i <;> simp [original]
  have h := W.add_mem (W.add_mem (W.smul_mem (x 0) e₀) (W.smul_mem (x 1) e₁))
    (W.smul_mem (x 2) e₂)
  convert h using 1
  ext i
  fin_cases i <;> simp

theorem reach₂_eq : reach₂ = ⊤ := by
  simp [reach₂, jump₂_eq, reach₁_eq, show original.mode₂.A = 0 from rfl, hull_zero]

theorem unobs₂_eq : unobs₂ = LinearMap.ker (row original.mode₂) :=
  core_zero _

private theorem row₁_apply (x : V) : row original.mode₁ x = x 0 := by
  simp [row, original, dotProduct, Fin.sum_univ_succ]

private theorem row₂_apply (x : V) : row original.mode₂ x = x 0 + x 1 := by
  simp [row, original, dotProduct, Fin.sum_univ_succ]

theorem unobs₁_eq : unobs₁ = ⊥ := by
  apply bot_unique
  intro x hx
  have hx₁ : x ∈ localUnobs original.mode₁ := hx.1
  have hx₂ : x ∈ core original.mode₁.A (unobs₂.comap original.J₂.mulVecLin) := hx.2
  have e₀ : x 0 = 0 := by
    have hh := LinearMap.mem_ker.mp (core_le _ _ hx₁)
    rwa [row₁_apply] at hh
  have hcore : core original.mode₁.A (unobs₂.comap original.J₂.mulVecLin) ≤ unobs₂ := by
    simpa [jump₂_eq] using
      core_le original.mode₁.A (unobs₂.comap original.J₂.mulVecLin)
  have e₁ : x 1 = 0 := by
    have hh : x ∈ LinearMap.ker (row original.mode₂) := unobs₂_eq ▸ hcore hx₂
    simpa [row₂_apply, e₀] using LinearMap.mem_ker.mp hh
  have e₂ : x 2 = 0 := by
    have hh : original.mode₁.A *ᵥ x ∈ LinearMap.ker (row original.mode₂) := by
      rw [← unobs₂_eq]
      exact hcore (core_invariant _ _ x hx₂)
    simpa [row₂_apply, middle_action] using LinearMap.mem_ker.mp hh
  change x = 0
  ext i
  fin_cases i
  · exact e₀
  · exact e₁
  · exact e₂

theorem unobs₀_eq : unobs₀ = ⊥ := by
  simp [unobs₀, jump₁_eq, unobs₁_eq, show original.mode₀.A = 0 from rfl, core_zero]

/-- The retained state dimension in the weak decomposition of Lemma 5. -/
def modeDimension (R U : Space) : ℕ :=
  Module.finrank ℝ R - Module.finrank ℝ ↥(R ⊓ U)

/-- Equation (11), equation (12), and Lemma 5 give a dwell-independent profile of (1,3,1). -/
theorem algorithm_profile :
    (modeDimension reach₀ unobs₀, modeDimension reach₁ unobs₁,
      modeDimension reach₂ unobs₂) = (1, 3, 1) := by
  have hb : original.mode₀.B ≠ 0 := by
    intro h
    have := congrFun h (0 : Fin 3)
    norm_num [original] at this
  have hr : Module.finrank ℝ (⊤ : Space) = 3 := by
    simp
  have hu : Module.finrank ℝ unobs₂ = 2 := by
    rw [unobs₂_eq]
    have hs : Function.Surjective (row original.mode₂) := by
      intro r
      exact ⟨![r, 0, 0], by simp [row₂_apply]⟩
    have h := LinearMap.finrank_range_add_finrank_ker (row original.mode₂)
    rw [LinearMap.range_eq_top.mpr hs] at h
    simp at h
    omega
  unfold modeDimension
  rw [reach₀_eq, reach₁_eq, reach₂_eq, unobs₀_eq, unobs₁_eq, inf_bot_eq, inf_bot_eq,
    top_inf_eq, finrank_bot, finrank_span_singleton hb, hr, hu]

end

end SwitchedRealization

import Mathlib

set_option autoImplicit false

/-!
# The exact four-cluster Kuramoto configuration: rigid energy and its cubic saddle

Source: Lepsveridze, Zhang, arXiv:2608.20010. A finite simple graph `G` on `n` vertices with
adjacency matrix `w`; phases `θ_v`; the energy (1)
`E_G(θ) = ½ ∑_{u,v} w_uv (1 - cos(θ_u - θ_v))`;
the first-order condition (2) `∑_v w_uv sin(θ_u - θ_v) = 0` for every `u`; the second-order
condition (3) `∑_{u,v} w_uv cos(θ_u - θ_v) |F(u) - F(v)|² ≥ 0` for every `F : V → ℂ`.
Lemma 11 of Section 6 (`lem:exact-four-cluster-final-step`) considers `V = B₀ ⊔ B₁ ⊔ B₂ ⊔ B₃` with
`θ_v = π j / 2` on `B_j`; Remark 1 (`rem:final-remark`) leaves the dynamical extension "to the
exactly clustered case" open.

Source: Achour, Hryniewicz, Westdickenberg, arXiv:2511.23268v2, Definition 1.1: a saddle point is
weakly strict if (with `P` the first nonzero homogeneous term of `f` at `w_*`, `p = P|_{S}` its
restriction to the unit sphere of the tangent space) "every `z ∈ CRIT(p)` satisfying `p(z) ≥ 0`
has positive Morse index"; it is tamed if "`CRIT(p)` consists of isolated points".

`Statement` says, for every graph and every quarter-turn configuration that satisfies the
conditions (2) and (3):
1. there are no edges between opposite clusters, the four numbers `m_j` of edges between `B_j`
   and `B_{j+1}` are equal to one number `m`, and on the torus of rigid rotations of the four
   clusters the energy is exactly `4m + 4m sin(A/2) sin(C/2) sin(D/2)` with
   `A = s₂ - s₀`, `C = s₁ - s₃`, `D = s₀ + s₂ - s₁ - s₃`;
2. the energy on that torus is `4m + (m/2) A C D + O(|s|⁴)`;
3. `A`, `C`, `D` are linearly independent and vanish on the common rotation `s = (1,1,1,1)`;
4. for every three-dimensional Euclidean space and every three linearly independent linear forms
   `l₀, l₁, l₂`, the cubic `P = l₀ l₁ l₂` and its restriction `p` to the unit sphere satisfy
   the condition on `p` of the second item of AHW Definition 1.1 and tameness:
   at every critical point `u` of `p` with `p(u) ≥ 0` there is a unit tangent vector along whose
   great circle the second derivative of `P` is negative, and the critical points of `p` form a
   finite set of isolated points.
-/

namespace KuramotoFourCluster

open Real

variable {n : ℕ}

/-! ## The Kuramoto energy and its conditions of order one and two -/

/-- The energy (1) of the source, `E_G(θ) = ½ ∑_{u,v} w_uv (1 - cos(θ_u - θ_v))`, with real lifts
of the phases and `w` the adjacency matrix of `G`. -/
noncomputable def energy (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (θ : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ u, ∑ v, G.adjMatrix ℝ u v * (1 - Real.cos (θ u - θ v))

/-- The first-order condition (2): `∑_v w_uv sin(θ_u - θ_v) = 0` for every vertex `u`. -/
def IsEquilibrium (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (θ : Fin n → ℝ) : Prop :=
  ∀ u, ∑ v, G.adjMatrix ℝ u v * Real.sin (θ u - θ v) = 0

/-- The second-order condition (3):
`∑_{u,v} w_uv cos(θ_u - θ_v) |F(u) - F(v)|² ≥ 0` for every `F : V → ℂ`. -/
def IsSecondOrder (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (θ : Fin n → ℝ) : Prop :=
  ∀ F : Fin n → ℂ,
    0 ≤ ∑ u, ∑ v, G.adjMatrix ℝ u v * Real.cos (θ u - θ v) * ‖F u - F v‖ ^ 2

/-! ## Quarter-turn configurations and rigid rotations of the clusters -/

/-- The quarter-turn configuration of a partition `V = B₀ ⊔ B₁ ⊔ B₂ ⊔ B₃` (`B v = j` for
`v ∈ B_j`): `θ_v = π j / 2` on `B_j`. -/
noncomputable def quarterTurn (B : Fin n → ZMod 4) : Fin n → ℝ :=
  fun v => π * ((B v).val : ℝ) / 2

/-- The rigid rotation of the four clusters by `s = (s₀, s₁, s₂, s₃)`:
`θ_v = π j / 2 + s_j` on `B_j`. -/
noncomputable def rigid (B : Fin n → ZMod 4) (s : ZMod 4 → ℝ) : Fin n → ℝ :=
  fun v => quarterTurn B v + s (B v)

/-- The number of edges between `B_a` and `B_b` for `a ≠ b`: ordered adjacent pairs `(u, v)` with
`u ∈ B_a`, `v ∈ B_b`. -/
def pairCount (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Fin n → ZMod 4) (a b : ZMod 4) :
    ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2 ∧ B p.1 = a ∧ B p.2 = b).card

/-- The coordinate `s ↦ s_j` of `ZMod 4 → ℝ`. -/
def coord (j : ZMod 4) : (ZMod 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j

/-- `A = s₂ - s₀`. -/
def formA : (ZMod 4 → ℝ) →ₗ[ℝ] ℝ := coord 2 - coord 0

/-- `C = s₁ - s₃`. -/
def formC : (ZMod 4 → ℝ) →ₗ[ℝ] ℝ := coord 1 - coord 3

/-- `D = s₀ + s₂ - s₁ - s₃`. -/
def formD : (ZMod 4 → ℝ) →ₗ[ℝ] ℝ :=
  coord 0 + coord 2 - coord 1 - coord 3

/-! ## Cubics on the unit sphere of a Euclidean space -/

/-- The product `P(v) = l₀(v) l₁(v) l₂(v)` of three linear forms. -/
def cubic {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (l : Fin 3 → E →ₗ[ℝ] ℝ)
    (v : E) : ℝ :=
  l 0 v * l 1 v * l 2 v

/-- `P` along the great circle `t ↦ cos t • u + sin t • z` through `u` with velocity `z`. -/
noncomputable def alongCircle {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l : Fin 3 → E →ₗ[ℝ] ℝ) (u z : E) (t : ℝ) : ℝ :=
  cubic l (Real.cos t • u + Real.sin t • z)

/-- `CRIT(p)` for `p = P|_{S}`: the unit vectors `u` at which the derivative of `P` along every
great circle through `u` vanishes. -/
def sphereCrit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l : Fin 3 → E →ₗ[ℝ] ℝ) : Set E :=
  {u | ‖u‖ = 1 ∧ ∀ z : E, ‖z‖ = 1 → inner ℝ u z = 0 → deriv (alongCircle l u z) 0 = 0}

/-! ## The statement -/

/-- See the module documentation. -/
def Statement : Prop :=
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Fin n → ZMod 4),
    IsEquilibrium G (quarterTurn B) → IsSecondOrder G (quarterTurn B) →
      (∀ a : ZMod 4, pairCount G B a (a + 2) = 0) ∧
      (∀ a : ZMod 4, pairCount G B a (a + 1) = pairCount G B 0 1) ∧
      ∀ s : ZMod 4 → ℝ, energy G (rigid B s) =
        4 * (pairCount G B 0 1 : ℝ) + 4 * (pairCount G B 0 1 : ℝ) *
          Real.sin (formA s / 2) * Real.sin (formC s / 2) * Real.sin (formD s / 2)) ∧
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Fin n → ZMod 4),
    IsEquilibrium G (quarterTurn B) → IsSecondOrder G (quarterTurn B) →
      (fun s : ZMod 4 → ℝ => energy G (rigid B s) - 4 * (pairCount G B 0 1 : ℝ) -
          (pairCount G B 0 1 : ℝ) / 2 * (formA s * formC s * formD s)) =O[nhds 0]
        fun s => ‖s‖ ^ 4) ∧
  (LinearIndependent ℝ ![formA, formC, formD] ∧
    formA (fun _ => 1) = 0 ∧ formC (fun _ => 1) = 0 ∧ formD (fun _ => 1) = 0) ∧
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E], Module.finrank ℝ E = 3 →
    ∀ l : Fin 3 → E →ₗ[ℝ] ℝ, LinearIndependent ℝ l →
      (∀ u ∈ sphereCrit l, 0 ≤ cubic l u →
        ∃ z : E, ‖z‖ = 1 ∧ inner ℝ u z = 0 ∧ deriv (deriv (alongCircle l u z)) 0 < 0) ∧
      (sphereCrit l).Finite ∧
      ∀ u ∈ sphereCrit l, ∃ ε > 0, ∀ v ∈ sphereCrit l, dist v u < ε → v = u

end KuramotoFourCluster

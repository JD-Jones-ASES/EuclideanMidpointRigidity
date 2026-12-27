module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Nielsen–Okamura Conjecture 9.1 in Euclidean space

The two connections have opposite Christoffel tensors. For nearby endpoints,
take the point at time one half along each short geodesic. If those two points
have the same arithmetic mean as the endpoints, the cubic field is constant.
The hypothesis concerns the actual geodesics for every sufficiently close pair.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace

namespace EuclideanMidpointRigidity

/-- Real Euclidean space of arbitrary finite dimension, including zero. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Raising the last index identifies a symmetric cubic with a symmetric
bilinear product whose left multiplication operators are self-adjoint. -/
def cubicSubspace (d : ℕ) :
    Submodule ℝ (Space d →L[ℝ] Space d →L[ℝ] Space d) where
  carrier := {B | (∀ u v, B u v = B v u) ∧
    ∀ u v w, ⟪B u v, w⟫_ℝ = ⟪v, B u w⟫_ℝ}
  zero_mem' := by simp
  add_mem' := by
    rintro B D ⟨hB, hB'⟩ ⟨hD, hD'⟩
    exact ⟨fun u v ↦ by simp [hB u v, hD u v],
      fun u v w ↦ by simp [inner_add_left, inner_add_right, hB', hD']⟩
  smul_mem' := by
    rintro a B ⟨hB, hB'⟩
    exact ⟨fun u v ↦ by simp [hB u v],
      fun u v w ↦ by simp [real_inner_smul_left, real_inner_smul_right, hB']⟩

/-- A cubic tensor at one point, represented by its metric-raised product. -/
abbrev Cubic (d : ℕ) : Type := cubicSubspace d

section
set_option backward.isDefEq.respectTransparency false

instance cubicNormedAddCommGroup (d : ℕ) : NormedAddCommGroup (Cubic d) :=
  Submodule.normedAddCommGroup (𝕜 := ℝ) (E := Space d →L[ℝ] Space d →L[ℝ] Space d)
    (cubicSubspace d)

instance cubicNormedSpace (d : ℕ) : NormedSpace ℝ (Cubic d) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := Space d →L[ℝ] Space d →L[ℝ] Space d)
    (cubicSubspace d)

end

variable {d : ℕ}
local notation "E" => Space d
local notation "Coeff" => Cubic d

/-- The Christoffel tensor with one index raised by the Euclidean metric. -/
def K (c : Coeff) (u v : E) : E := c.val u v

/-- Halfway in the affine parameter on the unit interval. -/
noncomputable abbrev midpointTime : ℝ := 1 / 2

/-- An affinely parametrized geodesic for the connection with coefficient `σ K`. -/
def IsGeodesicSegment (C : E → Coeff) (σ : ℝ) (γ v : ℝ → E) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (v t) t) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (-σ • K (C (γ t)) (v t) (v t)) t)

/-- A geodesic from P to Q whose distance from p and whose speed are both
strictly less than r throughout the unit interval. -/
def IsShortGeodesic (C : E → Coeff) (σ : ℝ) (p : E) (r : ℝ)
    (P Q : E) (γ v : ℝ → E) : Prop :=
  IsGeodesicSegment C σ γ v ∧ γ 0 = P ∧ γ 1 = Q ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - p‖ < r ∧ ‖v t‖ < r

/-- On an open neighborhood W of (p, p), A takes each pair to the midpoint of
its unique short geodesic. Uniqueness concerns position and velocity on [0, 1].
The ball about p lies in the domain, so only values of C in the domain enter. -/
def IsCanonicalLocalMidpoint (Ω : Set E) (C : E → Coeff) (σ : ℝ)
    (p : E) (r : ℝ) (W : Set (E × E)) (A : E → E → E) : Prop :=
  0 < r ∧ ball p r ⊆ Ω ∧ IsOpen W ∧ (p, p) ∈ W ∧
  ∀ P Q, (P, Q) ∈ W → ∃ γ v,
    IsShortGeodesic C σ p r P Q γ v ∧ A P Q = γ midpointTime ∧
    ∀ γ' v', IsShortGeodesic C σ p r P Q γ' v' →
      ∀ t ∈ Icc (0 : ℝ) 1, γ' t = γ t ∧ v' t = v t

/-- At each p in the domain both signs use the same open set of endpoint pairs.
Their radii may differ. On that set the two midpoints sum to the endpoint sum. -/
def LocalMidpointInvariance (Ω : Set E) (C : E → Coeff) : Prop :=
  ∀ p ∈ Ω, ∃ rPlus rMinus W APlus AMinus,
    IsCanonicalLocalMidpoint Ω C 1 p rPlus W APlus ∧
    IsCanonicalLocalMidpoint Ω C (-1) p rMinus W AMinus ∧
    ∀ P Q, (P, Q) ∈ W → APlus P Q + AMinus P Q = P + Q

/-- Nielsen–Okamura Conjecture 9.1. A smooth symmetric cubic with complementary
dual geodesic midpoints on a connected open Euclidean domain is constant. -/
theorem euclidean_midpoint_rigidity (Ω : Set E) (C : E → Coeff)
    (openΩ : IsOpen Ω) (connectedΩ : IsPreconnected Ω)
    (smoothC : ContDiffOn ℝ ∞ C Ω) (complementary : LocalMidpointInvariance Ω C) :
    ∃ c : Coeff, ∀ p ∈ Ω, C p = c := by
  sorry

end EuclideanMidpointRigidity

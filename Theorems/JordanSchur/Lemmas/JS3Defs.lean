import Mathlib

/-!
# JS3 definitions: representation choice

**Representation choice (issue #5).** The structural induction is run on *abstract* finite-dimensional
complex inner product spaces `E` (`E : Type`, `finrank ℂ E = n`), not on matrices, so that the
blocks `V₁, …, V_k` of a decomposition are literally `Submodule`s and restricting to a block
is again an instance of the same statement. A finite group `Γ` acts through a homomorphism
`ρ : Γ →* (E ≃ₗᵢ[ℂ] E)` (not necessarily injective; the conclusion is phrased on `ρ`).
Closeness to `1` is the operator norm of `ρ γ - 1` (`dist1`).
-/

namespace TuriMath.JordanSchur.JS3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A linear isometry equivalence seen as a continuous linear map. -/
noncomputable def toCLM (g : E ≃ₗᵢ[ℂ] E) : E →L[ℂ] E :=
  g.toLinearIsometry.toContinuousLinearMap

/-- A linear isometry equivalence seen as a linear map. -/
def toLin (g : E ≃ₗᵢ[ℂ] E) : E →ₗ[ℂ] E := g.toLinearEquiv.toLinearMap

/-- Operator-norm distance of a unitary operator to the identity. -/
noncomputable def dist1 (g : E ≃ₗᵢ[ℂ] E) : ℝ := ‖toCLM g - 1‖

/-- `g` is a scalar operator. -/
def IsScalar (g : E ≃ₗᵢ[ℂ] E) : Prop := ∃ c : ℂ, ∀ x : E, g x = c • x

/-- The image of a submodule under `g`. -/
def blockMap (g : E ≃ₗᵢ[ℂ] E) (W : Submodule ℂ E) : Submodule ℂ E := W.map (toLin g)

end TuriMath.JordanSchur.JS3

import Theorems.JordanSchur.Lemmas.JS3Cover
import Theorems.JordanSchur.Lemmas.JS3Norm

/-! # JS1: unitarize finite linear groups; commutator estimate

* `js1_commutator`: for unitary `A, B` (operator norm), `‖A B A⁻¹ B⁻¹ - 1‖ ≤ 2‖A - 1‖‖B - 1‖`.
* `js1_unitarize`: a finite group acting linearly and faithfully (e.g. a finite `G ≤ GL(n, ℂ)`)
  acts unitarily for the averaged inner product `⟨x, y⟩_G = Σ_g ⟨g x, g y⟩` (this is the
  form `xᴴ P y`, `P = Σ gᴴ g`, positive definite). Equivalently, in an orthonormal basis for
  this form, all `g` become unitary matrices (this is conjugation by `S = P^{1/2}`).
  Working with the averaged inner product avoids the matrix square root; the result is stated
  on abstract inner product spaces, which is the setting of the JS3 induction.
* `js1_transport`: commutativity of the image under an injective homomorphism transports back.
  `js1_gl_unitarize` is the version for a finite subgroup of `GL (Fin n) ℂ`. -/

namespace TuriMath.JordanSchur.JS1

open TuriMath.JordanSchur.JS3

/-! ### (b) commutator estimate -/

section comm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem js1_commutator (A B : E ≃ₗᵢ[ℂ] E) :
    ‖toCLM (A * B * A⁻¹ * B⁻¹) - 1‖ ≤ 2 * ‖toCLM A - 1‖ * ‖toCLM B - 1‖ := by
  have hA' : toCLM A * toCLM A⁻¹ = 1 := toCLM_mul_inv A
  have hB' : toCLM B * toCLM B⁻¹ = 1 := toCLM_mul_inv B
  have key : toCLM (A * B * A⁻¹ * B⁻¹) - 1
      = ((toCLM A - 1) * (toCLM B - 1) - (toCLM B - 1) * (toCLM A - 1))
        * (toCLM A⁻¹ * toCLM B⁻¹) := by
    have h2 : toCLM B * toCLM A * (toCLM A⁻¹ * toCLM B⁻¹) = 1 := by
      calc _ = toCLM B * (toCLM A * toCLM A⁻¹) * toCLM B⁻¹ := by simp only [mul_assoc]
        _ = 1 := by rw [hA', mul_one, hB']
    have h3 : (toCLM A - 1) * (toCLM B - 1) - (toCLM B - 1) * (toCLM A - 1)
        = toCLM A * toCLM B - toCLM B * toCLM A := by noncomm_ring
    rw [h3, sub_mul, h2]
    simp only [toCLM_mul, mul_assoc]
  rw [key]
  have hi : ‖toCLM A⁻¹ * toCLM B⁻¹‖ ≤ 1 := by
    calc _ ≤ ‖toCLM A⁻¹‖ * ‖toCLM B⁻¹‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_toCLM_le _) (norm_toCLM_le _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hc : ‖(toCLM A - 1) * (toCLM B - 1) - (toCLM B - 1) * (toCLM A - 1)‖
      ≤ 2 * ‖toCLM A - 1‖ * ‖toCLM B - 1‖ := by
    calc _ ≤ ‖(toCLM A - 1) * (toCLM B - 1)‖ + ‖(toCLM B - 1) * (toCLM A - 1)‖ := norm_sub_le _ _
      _ ≤ ‖toCLM A - 1‖ * ‖toCLM B - 1‖ + ‖toCLM B - 1‖ * ‖toCLM A - 1‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = _ := by ring
  calc _ ≤ ‖(toCLM A - 1) * (toCLM B - 1) - (toCLM B - 1) * (toCLM A - 1)‖
        * ‖toCLM A⁻¹ * toCLM B⁻¹‖ := norm_mul_le _ _
    _ ≤ (2 * ‖toCLM A - 1‖ * ‖toCLM B - 1‖) * 1 :=
        mul_le_mul hc hi (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

end comm


/-! ### (a) unitarization by averaging the inner product -/

section avg

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {Γ : Type} [Group Γ] [Fintype Γ]

/-- `V` with the averaged inner product `Σ_g ⟨ρ g x, ρ g y⟩`. -/
def Tw (_ρ : Γ →* (V ≃ₗ[ℂ] V)) : Type := V

variable (ρ : Γ →* (V ≃ₗ[ℂ] V))

instance : AddCommGroup (Tw ρ) := inferInstanceAs (AddCommGroup V)
instance : Module ℂ (Tw ρ) := inferInstanceAs (Module ℂ V)

/-- The identity as a linear equivalence `V ≃ₗ Tw ρ`. -/
def twEquiv : V ≃ₗ[ℂ] Tw ρ := LinearEquiv.refl ℂ V

@[instance_reducible] noncomputable def avgCore : InnerProductSpace.Core ℂ (Tw ρ) where
  inner x y := ∑ g : Γ, inner ℂ (ρ g (twEquiv ρ |>.symm x)) (ρ g ((twEquiv ρ).symm y))
  conj_inner_symm x y := by
    simp only [map_sum, inner_conj_symm]
  re_inner_nonneg x := by
    rw [RCLike.re_to_complex, Complex.re_sum]
    exact Finset.sum_nonneg fun g _ => by
      simpa using inner_self_nonneg (𝕜 := ℂ) (x := ρ g ((twEquiv ρ).symm x))
  add_left x y z := by
    simp only [map_add, inner_add_left, Finset.sum_add_distrib]
  smul_left x y r := by
    simp only [map_smul, inner_smul_left, Finset.mul_sum]
  definite x hx := by
    have h := congrArg Complex.re hx
    rw [Complex.re_sum, Complex.zero_re] at h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun g _ => by
        simpa using inner_self_nonneg (𝕜 := ℂ) (x := ρ g ((twEquiv ρ).symm x)))).1 h 1 (Finset.mem_univ _)
    have h2 : ρ 1 ((twEquiv ρ).symm x) = 0 := by
      rw [map_one]
      exact inner_self_eq_zero.1 (by
        apply Complex.ext
        · simpa using h1
        · simpa using inner_self_im (𝕜 := ℂ) ((twEquiv ρ).symm x))
    simpa using h2


noncomputable instance : NormedAddCommGroup (Tw ρ) :=
  letI := avgCore ρ
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

noncomputable instance : InnerProductSpace ℂ (Tw ρ) :=
  by exact InnerProductSpace.ofCore (avgCore ρ).toCore

lemma tw_inner (x y : Tw ρ) :
    inner ℂ x y = ∑ g : Γ, inner ℂ (ρ g ((twEquiv ρ).symm x)) (ρ g ((twEquiv ρ).symm y)) := rfl

/-- The action of `γ` on `Tw ρ`, as an isometry for the averaged inner product. -/
noncomputable def twAct (γ : Γ) : Tw ρ ≃ₗᵢ[ℂ] Tw ρ where
  toLinearEquiv := ((twEquiv ρ).symm.trans (ρ γ)).trans (twEquiv ρ)
  norm_map' x := by
    have hinner : ∀ x y : Tw ρ, inner ℂ (((twEquiv ρ).symm.trans (ρ γ)).trans (twEquiv ρ) x)
        (((twEquiv ρ).symm.trans (ρ γ)).trans (twEquiv ρ) y) = inner ℂ x y := by
      intro x y
      rw [tw_inner, tw_inner]
      refine Fintype.sum_equiv (Equiv.mulRight γ) _ _ fun g => ?_
      simp [twEquiv]
      rfl
    have h := hinner x x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]
    simp only [h]

/-- The unitary representation on the averaged inner product space. -/
noncomputable def twHom : Γ →* (Tw ρ ≃ₗᵢ[ℂ] Tw ρ) where
  toFun := twAct ρ
  map_one' := by
    ext x
    show ρ 1 ((twEquiv ρ).symm x) = (twEquiv ρ).symm x
    rw [map_one]; rfl
  map_mul' a b := by
    ext x
    show ρ (a * b) ((twEquiv ρ).symm x) = ρ a (ρ b ((twEquiv ρ).symm x))
    rw [map_mul]; rfl

lemma twHom_apply (γ : Γ) (x : V) : twHom ρ γ (twEquiv ρ x) = twEquiv ρ (ρ γ x) := rfl

end avg

/-- **JS1(a)**: a finite group acting linearly on an inner product space `V` acts unitarily for
a suitable inner product on (a copy of) `V`; the identification `e` intertwines the actions, so
faithfulness and dimension are preserved. -/
theorem js1_unitarize {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {Γ : Type} [Group Γ] [Finite Γ] (ρ : Γ →* (V ≃ₗ[ℂ] V)) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (e : V ≃ₗ[ℂ] E)
      (ρ' : Γ →* (E ≃ₗᵢ[ℂ] E)),
      (∀ γ x, ρ' γ (e x) = e (ρ γ x)) ∧ (Function.Injective ρ → Function.Injective ρ') := by
  have := Fintype.ofFinite Γ
  refine ⟨Tw ρ, inferInstance, inferInstance, twEquiv ρ, twHom ρ, twHom_apply ρ, ?_⟩
  intro hinj a b hab
  apply hinj
  ext x
  have := congrArg (fun f => (twEquiv ρ).symm (f (twEquiv ρ x))) hab
  simpa [twHom_apply] using this

/-- **Transport**: commutativity of the image under an injective homomorphism pulls back. -/
theorem js1_transport {Γ H : Type} [Group Γ] [Group H] (ρ : Γ →* H) (hρ : Function.Injective ρ)
    (N : Subgroup Γ) (h : ∀ a ∈ N, ∀ b ∈ N, ρ a * ρ b = ρ b * ρ a) : IsMulCommutative N :=
  ⟨⟨fun a b => Subtype.ext (hρ (by simpa using h a a.2 b b.2))⟩⟩

/-- Faithful linear action of a finite subgroup of `GL (Fin n) ℂ`. -/
noncomputable def glRep (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)) :
    G →* (EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n)) where
  toFun g :=
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).trans
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin n → ℂ)
        (Matrix.GeneralLinearGroup.toLin (g : GL (Fin n) ℂ))).trans
        (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm)
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp

lemma glRep_injective (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)) : Function.Injective (glRep n G) := by
  intro a b hab
  have hv : ∀ v : Fin n → ℂ, ((a : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).mulVec v
      = ((b : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).mulVec v := by
    intro v
    have := congrArg (fun f => f (WithLp.toLp 2 v)) hab
    simpa [glRep] using this
  apply Subtype.ext
  apply Units.ext
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

/-- **JS1(a), matrix form**: a finite subgroup `G ≤ GL(n, ℂ)` acts faithfully and unitarily on an
`n`-dimensional inner product space; so an abelian normal subgroup of the abstract unitary
representation is one of `G` (`js1_transport`). -/
theorem js1_gl_unitarize (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)) [Finite G] :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E),
      Module.finrank ℂ E = n ∧ ∃ ρ' : G →* (E ≃ₗᵢ[ℂ] E), Function.Injective ρ' := by
  obtain ⟨E, i1, i2, e, ρ', -, hinj⟩ := js1_unitarize (glRep n G)
  refine ⟨E, i1, i2, ?_, ρ', hinj (glRep_injective n G)⟩
  rw [← e.finrank_eq]; simp

end TuriMath.JordanSchur.JS1

import Theorems.JordanSchur.Lemmas.JS3Defs

/-! # JS3: the block system from joint eigenspaces of a normal abelian subgroup. -/

namespace TuriMath.JordanSchur.JS3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
set_option linter.unusedSectionVars false

theorem eig_toLin_mul (g h : E ≃ₗᵢ[ℂ] E) : toLin (g * h) = toLin g * toLin h := rfl

theorem eig_toLin_one : toLin (1 : E ≃ₗᵢ[ℂ] E) = 1 := rfl

theorem eig_toLin_pow (g : E ≃ₗᵢ[ℂ] E) (n : ℕ) : toLin (g ^ n) = toLin g ^ n := by
  induction n with
  | zero => simpa using eig_toLin_one
  | succ n ih => rw [pow_succ, eig_toLin_mul, ih, pow_succ]

theorem eig_toLin_apply (g : E ≃ₗᵢ[ℂ] E) (x : E) : toLin g x = g x := rfl

theorem semisimple_toLin {Γ : Type} [Group Γ] [Finite Γ] (ρ : Γ →* (E ≃ₗᵢ[ℂ] E)) (g : Γ) :
    Module.End.IsSemisimple (toLin (ρ g)) := by
  have hm : 0 < Nat.card Γ := Nat.card_pos
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := (Polynomial.X ^ Nat.card Γ - 1 : Polynomial ℂ))
  · apply Polynomial.Separable.squarefree
    rw [Polynomial.X_pow_sub_one_separable_iff]
    exact_mod_cast hm.ne'
  · have : (ρ g) ^ Nat.card Γ = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
    have h2 := congrArg toLin this
    rw [eig_toLin_pow, eig_toLin_one] at h2
    simp [h2]

section
variable {Γ : Type} [Group Γ] (ρ : Γ →* (E ≃ₗᵢ[ℂ] E)) (A : Subgroup Γ)

/-- Joint generalized eigenspace. -/
def jointV (χ : A → ℂ) : Submodule ℂ E :=
  ⨅ a : A, Module.End.maxGenEigenspace (toLin (ρ a.1)) (χ a)

theorem mem_V [Finite Γ] (χ : A → ℂ) (x : E) :
    x ∈ jointV ρ A χ ↔ ∀ a : A, toLin (ρ a.1) x = χ a • x := by
  simp only [jointV, Submodule.mem_iInf]
  refine forall_congr' fun a => ?_
  rw [(semisimple_toLin ρ a.1).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    Module.End.mem_eigenspace_iff]

theorem conj_mem' (hA : A.Normal) (g : Γ) (a : A) : g⁻¹ * a.1 * g ∈ A := by
  have := hA.conj_mem a.1 a.2 g⁻¹
  simpa using this

/-- Conjugated character. -/
def conjχ (hA : A.Normal) (g : Γ) (χ : A → ℂ) : A → ℂ :=
  fun a => χ ⟨g⁻¹ * a.1 * g, conj_mem' A hA g a⟩

theorem map_V_le [Finite Γ] (hA : A.Normal) (g : Γ) (χ : A → ℂ) :
    blockMap (ρ g) (jointV ρ A χ) ≤ jointV ρ A (conjχ A hA g χ) := by
  rintro _ ⟨x, hx, rfl⟩
  replace hx : x ∈ jointV ρ A χ := hx
  rw [mem_V] at hx
  show _ ∈ jointV ρ A _
  rw [mem_V]
  intro a
  have h1 := hx ⟨g⁻¹ * a.1 * g, conj_mem' A hA g a⟩
  have h3 : ρ a.1 * ρ g = ρ g * ρ (g⁻¹ * a.1 * g) := by
    rw [← map_mul, ← map_mul]; congr 1; group
  have h2 : toLin (ρ a.1) (toLin (ρ g) x) = toLin (ρ g) (toLin (ρ (g⁻¹ * a.1 * g)) x) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← eig_toLin_mul, ← eig_toLin_mul, h3]
  rw [h2, h1, map_smul]
  rfl

theorem blockMap_V [Finite Γ] (hA : A.Normal) (g : Γ) (χ : A → ℂ) :
    blockMap (ρ g) (jointV ρ A χ) = jointV ρ A (conjχ A hA g χ) := by
  refine le_antisymm (map_V_le ρ A hA g χ) ?_
  intro w hw
  have h := map_V_le ρ A hA g⁻¹ (conjχ A hA g χ)
  have hc : conjχ A hA g⁻¹ (conjχ A hA g χ) = χ := by
    funext a
    simp only [conjχ]
    congr 1
    apply Subtype.ext
    simp [mul_assoc]
  rw [hc] at h
  have hmem : toLin (ρ g⁻¹) w ∈ jointV ρ A χ := h ⟨w, hw, rfl⟩
  refine ⟨toLin (ρ g⁻¹) w, hmem, ?_⟩
  rw [← mul_apply_eq_comp, ← eig_toLin_mul, ← map_mul]
  simp [eig_toLin_one]

end

/-- If `A ⊴ Γ` has pairwise commuting image under `ρ` which is not all scalar, the joint
eigenspaces of `ρ(A)` form a `Γ`-invariant independent family `T` of nonzero subspaces with sum
`⊤` and at least two members. -/
theorem exists_blocks {Γ : Type} [Group Γ] [Finite Γ] (ρ : Γ →* (E ≃ₗᵢ[ℂ] E))
    (A : Subgroup Γ) (hA : A.Normal)
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, ρ a * ρ b = ρ b * ρ a)
    (hnon : ∃ z ∈ A, ¬ IsScalar (ρ z)) :
    ∃ T : Set (Submodule ℂ E),
      (∀ W ∈ T, W ≠ ⊥) ∧
      iSupIndep (fun W : T => (W : Submodule ℂ E)) ∧
      (⨆ W : T, (W : Submodule ℂ E)) = ⊤ ∧
      (∀ γ, ∀ W ∈ T, blockMap (ρ γ) W ∈ T) ∧
      ∃ W₁ ∈ T, ∃ W₂ ∈ T, W₁ ≠ W₂ := by
  classical
  let f : A → Module.End ℂ E := fun a => toLin (ρ a.1)
  have hfc : ∀ i j, Commute (f i) (f j) := fun i j => by
    have := congrArg toLin (hcomm i.1 i.2 j.1 j.2)
    simpa [f, Commute, SemiconjBy, eig_toLin_mul] using this
  have hmaps : ∀ i j φ, Set.MapsTo (f i) ((f j).maxGenEigenspace φ) ((f j).maxGenEigenspace φ) :=
    fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hfc j i) φ
  have hind : iSupIndep (jointV ρ A) := by
    unfold jointV; exact
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f hmaps
  have htop : (⨆ χ, jointV ρ A χ) = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f hmaps
      (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)
  let T : Set (Submodule ℂ E) := {W | ∃ χ, W = jointV ρ A χ ∧ W ≠ ⊥}
  have hTsup : (⨆ W : T, (W : Submodule ℂ E)) = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine iSup_le fun χ => ?_
    by_cases h : jointV ρ A χ = ⊥
    · rw [h]; exact bot_le
    · exact le_iSup_of_le (⟨jointV ρ A χ, χ, rfl, h⟩ : T) le_rfl
  refine ⟨T, fun W hW => hW.choose_spec.2, ?_, hTsup, ?_, ?_⟩
  · let φ : T → (A → ℂ) := fun W => W.2.choose
    have hφ : ∀ W : T, jointV ρ A (φ W) = W.1 := fun W => W.2.choose_spec.1.symm
    have hinj : Function.Injective φ := fun W W' h => Subtype.ext (by rw [← hφ W, ← hφ W', h])
    have := hind.comp hinj
    convert this using 1
    funext W
    exact (hφ W).symm
  · intro γ W hW
    obtain ⟨χ, rfl, hne⟩ := hW
    refine ⟨conjχ A hA γ χ, blockMap_V ρ A hA γ χ, ?_⟩
    intro h
    apply hne
    have hinj : Function.Injective (toLin (ρ γ)) := (ρ γ).toLinearEquiv.injective
    exact Submodule.map_injective_of_injective hinj (h.trans (Submodule.map_bot _).symm)
  · by_contra hcon
    push Not at hcon
    obtain ⟨z, hz, hzn⟩ := hnon
    by_cases hTe : T.Nonempty
    · obtain ⟨W₀, hW₀⟩ := hTe
      have hle : (⊤ : Submodule ℂ E) ≤ W₀ := by
        rw [← hTsup]
        exact iSup_le fun W => (hcon _ W.2 _ hW₀).le
      obtain ⟨χ₀, rfl, -⟩ := hW₀
      apply hzn
      refine ⟨χ₀ ⟨z, hz⟩, fun x => ?_⟩
      exact (mem_V ρ A χ₀ x).1 (hle Submodule.mem_top) ⟨z, hz⟩
    · have hbot : (⊤ : Submodule ℂ E) = ⊥ := by
        rw [← hTsup]
        have : IsEmpty T := ⟨fun W => hTe ⟨W.1, W.2⟩⟩
        exact iSup_of_empty _
      apply hzn
      refine ⟨0, fun x => ?_⟩
      have hx : x ∈ (⊥ : Submodule ℂ E) := hbot ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at hx
      subst hx
      simp

end TuriMath.JordanSchur.JS3

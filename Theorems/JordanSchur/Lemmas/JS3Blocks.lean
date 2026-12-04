import Theorems.JordanSchur.Lemmas.JS3Defs

/-! # JS3: the block-system induction step (pure group theory + restriction to blocks).

Given a `Γ`-invariant independent family `T` of nonzero subspaces spanning `E` (with at least two
members), and the induction hypothesis in smaller dimensions, produce a normal subgroup of `Γ`
whose image is commutative and whose index is bounded in terms of `n`, the bound `F` of the
induction hypothesis. -/

namespace TuriMath.JordanSchur.JS3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma blk_toLin_mul (g g' : E ≃ₗᵢ[ℂ] E) : toLin (g * g') = toLin g ∘ₗ toLin g' := rfl

lemma blk_toLin_apply (g : E ≃ₗᵢ[ℂ] E) (x : E) : toLin g x = g x := rfl

lemma blockMap_one (W : Submodule ℂ E) : blockMap (1 : E ≃ₗᵢ[ℂ] E) W = W := by
  unfold blockMap
  have : toLin (1 : E ≃ₗᵢ[ℂ] E) = LinearMap.id := rfl
  rw [this, Submodule.map_id]

lemma blockMap_mul (g g' : E ≃ₗᵢ[ℂ] E) (W : Submodule ℂ E) :
    blockMap (g * g') W = blockMap g (blockMap g' W) := by
  unfold blockMap
  rw [blk_toLin_mul, Submodule.map_comp]

/-- Restriction of an isometry equivalence to an invariant subspace. -/
def restrictBlock (g : E ≃ₗᵢ[ℂ] E) (W : Submodule ℂ E) (h : blockMap g W = W) :
    W ≃ₗᵢ[ℂ] W where
  toFun x := ⟨g x, by
    have : g x ∈ blockMap g W := Submodule.mem_map_of_mem (f := toLin g) x.2
    rwa [h] at this⟩
  invFun x := ⟨g.symm x, by
    have hx : (x : E) ∈ blockMap g W := by rw [h]; exact x.2
    obtain ⟨y, hy, hyx⟩ := hx
    have : g.symm x = y := by
      rw [← hyx]; exact g.symm_apply_apply y
    rw [this]; exact hy⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  norm_map' x := by simp

lemma restrictBlock_apply (g : E ≃ₗᵢ[ℂ] E) (W : Submodule ℂ E) (h : blockMap g W = W) (x : W) :
    ((restrictBlock g W h x : W) : E) = g x := rfl


variable [FiniteDimensional ℂ E]

/-- The induction hypothesis in dimension `< n` with bound `F`. -/
def IHBound (n F : ℕ) : Prop :=
  ∀ m < n, ∀ (E' : Type) [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'],
    Module.finrank ℂ E' = m → ∀ (Γ' : Type) [Group Γ'] [Finite Γ'] (ρ' : Γ' →* (E' ≃ₗᵢ[ℂ] E')),
    ∃ N : Subgroup Γ', N.Normal ∧ (∀ a ∈ N, ∀ b ∈ N, ρ' a * ρ' b = ρ' b * ρ' a) ∧ N.index ≤ F

/-- The action of `Γ` on a `Γ`-invariant set of subspaces. -/
@[instance_reducible] def actT {Γ : Type} [Group Γ] (ρ : Γ →* (E ≃ₗᵢ[ℂ] E)) (T : Set (Submodule ℂ E))
    (hT : ∀ γ, ∀ W ∈ T, blockMap (ρ γ) W ∈ T) : MulAction Γ T where
  smul γ W := ⟨blockMap (ρ γ) W.1, hT γ W.1 W.2⟩
  one_smul W := Subtype.ext (by
    show blockMap (ρ 1) W.1 = W.1
    rw [map_one, blockMap_one])
  mul_smul γ γ' W := Subtype.ext (by
    show blockMap (ρ (γ * γ')) W.1 = blockMap (ρ γ) (blockMap (ρ γ') W.1)
    rw [map_mul, blockMap_mul])


section block_step

variable {T : Set (Submodule ℂ E)}

lemma blocks_card (hne : ∀ W ∈ T, W ≠ ⊥) (hind : iSupIndep (fun W : T => (W : Submodule ℂ E))) :
    ∃ _ : Fintype T, Fintype.card T ≤ Module.finrank ℂ E := by
  classical
  have hfin := hind.fintypeNeBotOfFiniteDimensional
  have e : {W : T // (W : Submodule ℂ E) ≠ ⊥} ≃ T :=
    Equiv.subtypeUnivEquiv (fun W => hne W.1 W.2)
  letI : Fintype T := Fintype.ofEquiv _ e
  refine ⟨this, ?_⟩
  have := hind.subtype_ne_bot_le_finrank
  rwa [Fintype.card_congr e] at this

lemma blocks_finrank_lt (hne : ∀ W ∈ T, W ≠ ⊥)
    (hind : iSupIndep (fun W : T => (W : Submodule ℂ E)))
    (htwo : ∃ W₁ ∈ T, ∃ W₂ ∈ T, W₁ ≠ W₂) (W : Submodule ℂ E) (hW : W ∈ T) :
    Module.finrank ℂ W < Module.finrank ℂ E := by
  apply Submodule.finrank_lt
  intro htop
  obtain ⟨W₁, h₁, W₂, h₂, h12⟩ := htwo
  obtain ⟨W', hW', hne'⟩ : ∃ W' ∈ T, W' ≠ W := by
    by_cases h : W₁ = W
    · exact ⟨W₂, h₂, fun e => h12 (h.trans e.symm)⟩
    · exact ⟨W₁, h₁, h⟩
  have hdis : Disjoint W W' :=
    hind.pairwiseDisjoint (i := (⟨W, hW⟩ : T)) (j := (⟨W', hW'⟩ : T))
      (fun e => hne' (congrArg Subtype.val e).symm)
  rw [htop, top_disjoint] at hdis
  exact hne W' hW' hdis


/-- **Block step.** -/
theorem block_step (n F : ℕ) (IH : IHBound n F) (hE : Module.finrank ℂ E = n)
    {Γ : Type} [Group Γ] [Finite Γ] (ρ : Γ →* (E ≃ₗᵢ[ℂ] E))
    (hne : ∀ W ∈ T, W ≠ ⊥)
    (hind : iSupIndep (fun W : T => (W : Submodule ℂ E)))
    (htop : (⨆ W : T, (W : Submodule ℂ E)) = ⊤)
    (hT : ∀ γ, ∀ W ∈ T, blockMap (ρ γ) W ∈ T)
    (htwo : ∃ W₁ ∈ T, ∃ W₂ ∈ T, W₁ ≠ W₂) :
    ∃ N : Subgroup Γ, N.Normal ∧ (∀ a ∈ N, ∀ b ∈ N, ρ a * ρ b = ρ b * ρ a) ∧
      N.index ≤ (n.factorial * F ^ n).factorial := by
  classical
  obtain ⟨hfin, hcard⟩ := blocks_card hne hind
  rw [hE] at hcard
  letI : MulAction Γ T := actT ρ T hT
  -- the kernel of the permutation action
  let K0 : Subgroup Γ := (MulAction.toPermHom Γ T).ker
  have hK0 : ∀ γ ∈ K0, ∀ W : T, blockMap (ρ γ) W.1 = W.1 := by
    intro γ hγ W
    have h1 : (MulAction.toPermHom Γ T γ) = 1 := hγ
    have h2 : γ • W = W := by
      have := congrArg (fun σ : Equiv.Perm T => σ W) h1
      simpa using this
    exact (congrArg Subtype.val h2 : blockMap (ρ γ) W.1 = W.1)
  have hK0idx : K0.index ≤ n.factorial := by
    rw [Subgroup.index_ker]
    have h1 : Nat.card (MulAction.toPermHom Γ T).range ≤ Nat.card (Equiv.Perm T) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    have h2 : Nat.card (Equiv.Perm T) = (Fintype.card T).factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    exact h1.trans (h2 ▸ Nat.factorial_le hcard)
  -- the restrictions to blocks
  have hmem : ∀ (W : T) (γ : K0), blockMap (ρ γ.1) W.1 = W.1 := fun W γ => hK0 γ.1 γ.2 W
  let ρW : ∀ W : T, K0 →* (W.1 ≃ₗᵢ[ℂ] W.1) := fun W =>
    { toFun := fun γ => restrictBlock (ρ γ.1) W.1 (hmem W γ)
      map_one' := by
        apply LinearIsometryEquiv.ext; intro x; apply Subtype.ext
        simp [restrictBlock_apply]
      map_mul' := by
        intro a b
        apply LinearIsometryEquiv.ext; intro x; apply Subtype.ext
        simp [restrictBlock_apply] }
  have hIH : ∀ W : T, ∃ N : Subgroup K0, N.Normal ∧
      (∀ a ∈ N, ∀ b ∈ N, ρW W a * ρW W b = ρW W b * ρW W a) ∧ N.index ≤ F := by
    intro W
    exact IH _ (hE ▸ blocks_finrank_lt hne hind htwo W.1 W.2) W.1 rfl K0 (ρW W)
  choose N hNn hNc hNi using hIH
  haveI := hfin
  have hFpos : 0 < F := by
    obtain ⟨W₁, h₁, _⟩ := htwo
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) (hNi ⟨W₁, h₁⟩)
  let N0 : Subgroup K0 := ⨅ W : T, N W
  have hN0idx : N0.index ≤ F ^ n := by
    calc N0.index ≤ ∏ W, (N W).index := Subgroup.index_iInf_le N
      _ ≤ ∏ _W : T, F := Finset.prod_le_prod' (fun W _ => hNi W)
      _ = F ^ Fintype.card T := by simp
      _ ≤ F ^ n := Nat.pow_le_pow_right hFpos (by convert hcard)
  have hcomm : ∀ a ∈ N0, ∀ b ∈ N0, ρ a.1 * ρ b.1 = ρ b.1 * ρ a.1 := by
    intro a ha b hb
    have key : toLin (ρ a.1 * ρ b.1) = toLin (ρ b.1 * ρ a.1) := by
      have : (⊤ : Submodule ℂ E) ≤ LinearMap.eqLocus (toLin (ρ a.1 * ρ b.1))
          (toLin (ρ b.1 * ρ a.1)) := by
        rw [← htop]
        refine iSup_le fun W x hx => ?_
        have ha' : a ∈ N W := (Subgroup.mem_iInf.mp ha) W
        have hb' : b ∈ N W := (Subgroup.mem_iInf.mp hb) W
        have h := congrArg (fun φ : W.1 ≃ₗᵢ[ℂ] W.1 => ((φ ⟨x, hx⟩ : W.1) : E))
          (hNc W a ha' b hb')
        show (ρ a.1) ((ρ b.1) x) = (ρ b.1) ((ρ a.1) x)
        simpa [restrictBlock_apply, ρW] using h
      ext x
      exact this (Submodule.mem_top (x := x))
    apply LinearIsometryEquiv.ext
    intro x
    exact congrArg (fun φ : E →ₗ[ℂ] E => φ x) key
  have hN1idx : (N0.map K0.subtype).index ≤ n.factorial * F ^ n := by
    rw [Subgroup.index_map_subtype]
    calc N0.index * K0.index = K0.index * N0.index := mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul hK0idx hN0idx
  refine ⟨(N0.map K0.subtype).normalCore, inferInstance, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := Subgroup.mem_map.mp (Subgroup.normalCore_le _ ha)
    obtain ⟨b', hb', rfl⟩ := Subgroup.mem_map.mp (Subgroup.normalCore_le _ hb)
    exact hcomm a' ha' b' hb'
  · exact (Subgroup.index_normalCore_le_factorial_index _).trans (Nat.factorial_le hN1idx)

end block_step

end TuriMath.JordanSchur.JS3

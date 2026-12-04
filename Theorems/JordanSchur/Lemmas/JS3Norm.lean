import Theorems.JordanSchur.Lemmas.JS3Defs

/-! # JS3: norm estimates and the dichotomy (scalar near-identity set, or a non-scalar element
commuting with the group it generates). -/

namespace TuriMath.JordanSchur.JS3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma toCLM_apply (g : E ≃ₗᵢ[ℂ] E) (x : E) : toCLM g x = g x := rfl

lemma toCLM_mul (a b : E ≃ₗᵢ[ℂ] E) : toCLM (a * b) = toCLM a * toCLM b := by
  ext x; rfl

lemma toCLM_one : toCLM (1 : E ≃ₗᵢ[ℂ] E) = 1 := by
  ext x; rfl

lemma toCLM_inv_mul (a : E ≃ₗᵢ[ℂ] E) : toCLM a⁻¹ * toCLM a = 1 := by
  rw [← toCLM_mul, inv_mul_cancel, toCLM_one]

lemma toCLM_mul_inv (a : E ≃ₗᵢ[ℂ] E) : toCLM a * toCLM a⁻¹ = 1 := by
  rw [← toCLM_mul, mul_inv_cancel, toCLM_one]

lemma norm_toCLM_le (a : E ≃ₗᵢ[ℂ] E) : ‖toCLM a‖ ≤ 1 :=
  a.toLinearIsometry.norm_toContinuousLinearMap_le

lemma conj_norm_le (g : E ≃ₗᵢ[ℂ] E) (X : E →L[ℂ] E) :
    ‖toCLM g * X * toCLM g⁻¹‖ ≤ ‖X‖ := by
  calc ‖toCLM g * X * toCLM g⁻¹‖ ≤ ‖toCLM g * X‖ * ‖toCLM g⁻¹‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖toCLM g‖ * ‖X‖) * 1 := by
        gcongr
        · exact ContinuousLinearMap.opNorm_comp_le _ _
        · exact norm_toCLM_le _
    _ ≤ 1 * ‖X‖ * 1 := by
        gcongr
        exact norm_toCLM_le _
    _ = ‖X‖ := by ring

lemma dist1_conj (g a : E ≃ₗᵢ[ℂ] E) : dist1 (g * a * g⁻¹) = dist1 a := by
  have h : ∀ g a : E ≃ₗᵢ[ℂ] E, dist1 (g * a * g⁻¹) ≤ dist1 a := by
    intro g a
    have : toCLM (g * a * g⁻¹) - 1 = toCLM g * (toCLM a - 1) * toCLM g⁻¹ := by
      rw [toCLM_mul, toCLM_mul, mul_sub, sub_mul, mul_one, toCLM_mul_inv]
    unfold dist1
    rw [this]
    exact conj_norm_le _ _
  apply le_antisymm (h g a)
  have := h g⁻¹ (g * a * g⁻¹)
  simpa [mul_assoc] using this

lemma dist1_comm_le (a b : E ≃ₗᵢ[ℂ] E) : dist1 (a * b * a⁻¹ * b⁻¹) ≤ 2 * dist1 a * dist1 b := by
  have key : toCLM (a * b * a⁻¹ * b⁻¹) - 1 =
      ((toCLM a - 1) * (toCLM b - 1) - (toCLM b - 1) * (toCLM a - 1)) * toCLM a⁻¹ * toCLM b⁻¹ := by
    have h1 := toCLM_mul_inv a
    have h2 := toCLM_mul_inv b
    have h3 := toCLM_inv_mul a
    have h4 := toCLM_inv_mul b
    simp only [toCLM_mul]
    set A := toCLM a
    set B := toCLM b
    set A' := toCLM a⁻¹
    set B' := toCLM b⁻¹
    have : B * A * A' * B' = 1 := by rw [mul_assoc B, h1, mul_one, h2]
    calc A * B * A' * B' - 1 = A * B * A' * B' - B * A * A' * B' := by rw [this]
      _ = _ := by noncomm_ring
  unfold dist1
  rw [key]
  calc _ ≤ ‖(toCLM a - 1) * (toCLM b - 1) - (toCLM b - 1) * (toCLM a - 1)‖ * ‖toCLM a⁻¹‖ * ‖toCLM b⁻¹‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖toCLM a - 1‖ * ‖toCLM b - 1‖ + ‖toCLM b - 1‖ * ‖toCLM a - 1‖) * 1 * 1 := by
        gcongr
        · refine (norm_sub_le _ _).trans ?_
          gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
        · exact norm_toCLM_le _
        · exact norm_toCLM_le _
    _ = 2 * ‖toCLM a - 1‖ * ‖toCLM b - 1‖ := by ring

lemma root_isolated (n : ℕ) (hn : 1 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℂ, l ^ n = 1 → ‖l - 1‖ < δ → l = 1 := by
  have hfin : ({l : ℂ | l ^ n = 1} \ {1}).Finite := by
    have : {l : ℂ | l ^ n = 1} = ↑((Polynomial.nthRoots n (1 : ℂ)).toFinset) := by
      ext l; simp [Polynomial.mem_nthRoots (by omega : 0 < n)]
    rw [this]; exact (Finset.finite_toSet _).sdiff
  have hopen : IsOpen (({l : ℂ | l ^ n = 1} \ {1})ᶜ) := hfin.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hopen 1 (by simp)
  refine ⟨δ, hδ, fun l hl hd => ?_⟩
  by_contra hne
  have : l ∈ Metric.ball (1 : ℂ) δ := by rw [Metric.mem_ball, dist_eq_norm]; exact hd
  exact hb this ⟨hl, hne⟩

lemma toLin_mul (a b : E ≃ₗᵢ[ℂ] E) : toLin (a * b) = toLin a * toLin b := by
  ext x; rfl

lemma toLin_one : toLin (1 : E ≃ₗᵢ[ℂ] E) = 1 := by
  ext x; rfl

/-- A scalar commutator close to `1` is `1` (roots of unity are isolated; `det = 1`). -/
lemma exists_delta (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E], Module.finrank ℂ E = n →
    ∀ a b : E ≃ₗᵢ[ℂ] E, IsScalar (a * b * a⁻¹ * b⁻¹) → dist1 (a * b * a⁻¹ * b⁻¹) < δ → (a * b * a⁻¹ * b⁻¹) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun E _ _ _ hE a b _ _ => ?_⟩
    haveI : Subsingleton E := Module.finrank_zero_iff.mp hE
    ext x; exact Subsingleton.elim _ _
  obtain ⟨δ, hδ, hroot⟩ := root_isolated n hn
  refine ⟨δ, hδ, fun E _ _ _ hE a b hs hd => ?_⟩
  obtain ⟨l, hl⟩ := hs
  set c := a * b * a⁻¹ * b⁻¹ with hc
  have hm : ∀ x y : E ≃ₗᵢ[ℂ] E, LinearMap.det (toLin (x * y)) =
      LinearMap.det (toLin x) * LinearMap.det (toLin y) := by
    intro x y; rw [toLin_mul, map_mul]
  have hinv : ∀ x : E ≃ₗᵢ[ℂ] E, LinearMap.det (toLin x) * LinearMap.det (toLin x⁻¹) = 1 := by
    intro x; rw [← hm, mul_inv_cancel, toLin_one, map_one]
  have hdet : LinearMap.det (toLin c) = 1 := by
    rw [hc, hm, hm, hm]
    have h1 := hinv a
    have h2 := hinv b
    calc _ = (LinearMap.det (toLin a) * LinearMap.det (toLin a⁻¹)) *
          (LinearMap.det (toLin b) * LinearMap.det (toLin b⁻¹)) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have hlin : toLin c = l • (LinearMap.id : E →ₗ[ℂ] E) := by
    ext x; exact hl x
  have hln : l ^ n = 1 := by
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, hE] at hdet
    exact hdet
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  have hcl : toCLM c - 1 = (l - 1) • (1 : E →L[ℂ] E) := by
    ext x; simp [toCLM_apply, hl, sub_smul]
  have hnorm : dist1 c = ‖l - 1‖ := by
    unfold dist1
    rw [hcl, norm_smul, norm_one, mul_one]
  have := hroot l hln (hnorm ▸ hd)
  subst this
  ext x
  simp [hl]

/-- **Dichotomy.** For each `n` there is `ε > 0` such that for every finite group representation
`ρ` on an `n`-dimensional `E`, either every element within `ε` of `1` is scalar, or there is a
non-scalar `z` within `ε` of `1` whose image commutes with the image of every element within `ε`. -/
theorem dichotomy (n : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E], Module.finrank ℂ E = n →
    ∀ (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* (E ≃ₗᵢ[ℂ] E)),
    (∀ γ, dist1 (ρ γ) < ε → IsScalar (ρ γ)) ∨
    ∃ z, dist1 (ρ z) < ε ∧ ¬ IsScalar (ρ z) ∧ ∀ s, dist1 (ρ s) < ε → ρ z * ρ s = ρ s * ρ z := by
  obtain ⟨δ, hδ, hex⟩ := exists_delta n
  have hε : 0 < min (1/4 : ℝ) (δ/4) := lt_min (by norm_num) (by linarith)
  refine ⟨min (1/4 : ℝ) (δ/4), hε, fun E _ _ _ hE Γ _ _ ρ => ?_⟩
  set ε := min (1/4 : ℝ) (δ/4) with hεdef
  have hε1 : ε ≤ 1/4 := min_le_left _ _
  have hε2 : ε ≤ δ/4 := min_le_right _ _
  by_cases hall : ∀ γ, dist1 (ρ γ) < ε → IsScalar (ρ γ)
  · exact Or.inl hall
  right
  push_neg at hall
  obtain ⟨γ0, h0, h0'⟩ := hall
  set S' : Set Γ := {γ | dist1 (ρ γ) < ε ∧ ¬ IsScalar (ρ γ)} with hS'
  obtain ⟨z, hz, hzmin⟩ := Set.exists_min_image S' (fun γ => dist1 (ρ γ))
    (Set.toFinite S') ⟨γ0, h0, h0'⟩
  obtain ⟨hzε, hzns⟩ := hz
  have hzpos : 0 < dist1 (ρ z) := by
    rcases (norm_nonneg (toCLM (ρ z) - 1)).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hzns
      refine ⟨1, fun x => ?_⟩
      have h' : toCLM (ρ z) - 1 = 0 := norm_eq_zero.mp h.symm
      have := congrArg (fun T : E →L[ℂ] E => T x) h'
      simp only [ContinuousLinearMap.sub_apply, toCLM_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.zero_apply, sub_eq_zero] at this
      simp [this]
  refine ⟨z, hzε, hzns, fun s hs => ?_⟩
  have hρc : ρ (z * s * z⁻¹ * s⁻¹) = ρ z * ρ s * (ρ z)⁻¹ * (ρ s)⁻¹ := by
    simp [map_mul, map_inv]
  have hle := dist1_comm_le (ρ z) (ρ s)
  rw [← hρc] at hle
  have hnn : 0 ≤ dist1 (ρ s) := norm_nonneg _
  have hlt : dist1 (ρ (z * s * z⁻¹ * s⁻¹)) < dist1 (ρ z) := by
    have : 2 * dist1 (ρ z) * dist1 (ρ s) ≤ 2 * dist1 (ρ z) * ε := by
      gcongr
    nlinarith
  have hcε : dist1 (ρ (z * s * z⁻¹ * s⁻¹)) < ε := hlt.trans hzε
  have hsc : IsScalar (ρ (z * s * z⁻¹ * s⁻¹)) := by
    by_contra hns
    have := hzmin _ ⟨hcε, hns⟩
    linarith
  rw [hρc] at hsc hcε
  have h1 := hex E hE _ _ hsc (by linarith)
  have h2 := mul_inv_eq_one.mp h1
  exact mul_inv_eq_iff_eq_mul.mp h2

end TuriMath.JordanSchur.JS3

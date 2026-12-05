import Theorems.JordanSchur.A
import Theorems.JordanSchur.Lemmas.JS1
import Theorems.JordanSchur.Lemmas.JS2
import Theorems.JordanSchur.Lemmas.JS3Main

/-! # Jordan–Schur theorem: assembly

* JS1 (`js1_unitarize`, `glRep`): a finite `G ≤ GL(n, ℂ)` acts faithfully and unitarily on a
  copy `E` of `ℂⁿ` carrying the averaged inner product.
* JS3 (`exists_bound`, built on JS2's covering bound and JS1's commutator estimate): in dimension
  `n`, every finite group acting unitarily has a normal subgroup of index `≤ F n` whose image
  commutes.
* Faithfulness (`js1_transport`) turns "image commutes" into "is abelian".
-/

namespace TuriMath.JordanSchur

open TuriMath.JordanSchur.JS1 TuriMath.JordanSchur.JS3

theorem main : A.Statement := by
  choose F hF using exists_bound
  refine ⟨F, fun n G hG => ?_⟩
  obtain ⟨E, i1, i2, e, ρ, -, hinj⟩ := js1_unitarize (glRep n G)
  have hρ := hinj (glRep_injective n G)
  haveI : FiniteDimensional ℂ E := LinearEquiv.finiteDimensional e
  have hE : Module.finrank ℂ E = n := by rw [← e.finrank_eq]; simp
  obtain ⟨N, hN, hc, hi⟩ := hF n n le_rfl E hE G ρ
  exact ⟨N, js1_transport ρ hρ N hc, hN, hi⟩

end TuriMath.JordanSchur

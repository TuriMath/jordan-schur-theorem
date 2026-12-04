import Theorems.JordanSchur.A
import Theorems.JordanSchur.B

namespace TuriMath.JordanSchur

open Matrix

/-- A ↔ B: matched hypothesis-to-hypothesis and conclusion-to-conclusion.
`H : Subgroup G` (A) corresponds to `H.map G.subtype ≤ G` (B), and `H.index ≤ f n`
to `Nat.card G ≤ f n * Nat.card H` via `|G| = (G:H)·|H|`. -/
theorem equiv : A.Statement ↔ B.Statement := by
  unfold A.Statement B.Statement
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun n G hG => ?_⟩
    have : Finite G := hG.to_subtype
    obtain ⟨H, hab, hnorm, hidx⟩ := hf n G this
    refine ⟨H.map G.subtype, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, _, rfl⟩; exact x.2
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have := hab.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩
      have h3 : a * b = b * a := congrArg Subtype.val this
      exact congrArg Subtype.val h3
    · rintro g hg _ ⟨h, hh, rfl⟩
      have hm := hnorm.conj_mem h hh ⟨g, hg⟩
      exact Subgroup.mem_map.2 ⟨_, hm, rfl⟩
    · have hc : Nat.card (H.map G.subtype) = Nat.card H :=
        Nat.card_congr (H.equivMapOfInjective G.subtype G.subtype_injective).toEquiv.symm
      rw [hc, ← Subgroup.card_mul_index H]
      calc Nat.card H * H.index ≤ Nat.card H * f n := Nat.mul_le_mul_left _ hidx
        _ = _ := Nat.mul_comm _ _
  · rintro ⟨f, hf⟩
    refine ⟨f, fun n G hG => ?_⟩
    have hGf : (G : Set (GL (Fin n) ℂ)).Finite := Set.toFinite _
    obtain ⟨H, hHG, hab, hnorm, hcard⟩ := hf n G hGf
    have : Finite G := hG
    refine ⟨H.subgroupOf G, ⟨⟨?_⟩⟩, ⟨?_⟩, ?_⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      have h3 : (a : GL (Fin n) ℂ) * b = b * a := hab a ha b hb
      exact Subtype.ext (Subtype.ext h3)
    · intro n' hn' g
      exact hnorm g.1 g.2 n'.1 hn'
    · have hc : Nat.card (H.subgroupOf G) = Nat.card H :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHG).toEquiv
      have h1 := Subgroup.card_mul_index (H.subgroupOf G)
      rw [hc] at h1
      have : Finite H := Finite.of_injective (Set.inclusion hHG) (Set.inclusion_injective hHG)
      have hpos : 0 < Nat.card H := Nat.card_pos
      have : (H.subgroupOf G).index * Nat.card H ≤ f n * Nat.card H := by
        rw [mul_comm, h1]; exact hcard
      exact Nat.le_of_mul_le_mul_right this hpos

end TuriMath.JordanSchur

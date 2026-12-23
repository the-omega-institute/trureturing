/- GID: D5/S1/Words/LayerFrameBudget
   generality: I
   mirror-B: D5/B/S1/Words/LayerFrameBudget
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A uniform allocation of three-bit frames has an exact bit-address budget, distinct from the capacity of whole six-bit shells. -/

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

namespace D5.S1.Words.LayerFrameBudget

/-- Lay out a uniform matrix of octant frames in layer-major order. -/
def frameAddress (layers horizon : Nat) :
    (Fin layers × Fin horizon × Fin 3) ≃ Fin (3 * layers * horizon) :=
  ((Equiv.prodAssoc (Fin layers) (Fin horizon) (Fin 3)).symm.trans
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))).trans
      (finProdFinEquiv.trans (finCongr (by ac_rfl)))

/-- A frame uses three bit positions. The remaining positions form the residual window. -/
theorem frame_budget (layers horizon width : Nat) :
    (Nonempty ((Fin layers × Fin horizon × Fin 3) ↪ Fin width) ↔ layers * horizon ≤ width / 3) ∧
    (Nonempty ((Fin layers × Fin horizon × Fin 3) ≃ Fin width) ↔
      3 ∣ width ∧ layers * horizon = width / 3) := by
  have hc : Fintype.card (Fin layers × Fin horizon × Fin 3) = 3 * (layers * horizon) := by
    simp [Nat.mul_assoc, Nat.mul_comm]
  constructor
  · constructor
    · rintro ⟨e⟩
      have h := Fintype.card_le_of_embedding e
      rw [hc, Fintype.card_fin] at h
      omega
    · intro h
      exact ⟨(frameAddress layers horizon).toEmbedding.trans
        (Fin.castLEEmb (by rw [Nat.mul_assoc]; omega))⟩
  · constructor
    · rintro ⟨e⟩
      have h := Fintype.card_congr e
      rw [hc, Fintype.card_fin] at h
      exact ⟨⟨layers * horizon, h.symm⟩, by omega⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      exact ⟨(frameAddress layers horizon).trans (finCongr (by rw [Nat.mul_assoc]; omega))⟩

/-- A raw window keeps as many complete shells as the available bits and shells allow. -/
theorem complete_shell_capacity (shells width : Nat) :
    IsGreatest {k : Nat | k ≤ shells ∧ 6 * k ≤ width} (min shells (width / 6)) ∧
      (width ≥ 6 * shells → 6 * shells - 6 * min shells (width / 6) = 0) := by
  constructor
  · refine ⟨⟨min_le_left _ _, ?_⟩, ?_⟩
    · have h := min_le_right shells (width / 6)
      omega
    · intro k hk
      exact le_min hk.1 (by have h := hk.2; omega)
  · intro h
    have hh : shells ≤ width / 6 := by omega
    rw [min_eq_left hh, Nat.sub_self]


end D5.S1.Words.LayerFrameBudget

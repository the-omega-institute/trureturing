/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CycleMisses
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/CycleMisses
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A six-cycle with at most one missing edge forces a shared miss. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking

/-! A common missed neighbor forced by the off-diagonal six-cycle. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

theorem cycle_miss_obstruction {V : Type*} (S : Finset V) (miss : V → V → Prop)
    [DecidableRel miss] (label : Fin 6 → V) (gap : Fin 6)
    (edge : ∀ i : Fin 6, i ≠ gap → label i = label (i + 1))
    (cover : ∀ x ∈ S, ∃ i, miss x (label i))
    (size : 29 ≤ S.card)
    (cap : ∀ i, (S.filter fun x => miss x (label i)).card ≤ 21) : False := by
  have same (i : Fin 6) : label i = label 0 := by
    have gaps : gap = 0 ∨ gap = 1 ∨ gap = 2 ∨ gap = 3 ∨ gap = 4 ∨ gap = 5 := by omega
    have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases gaps with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 : label 1 = label 2 := edge 1 (by decide)
      have h2 : label 2 = label 3 := edge 2 (by decide)
      have h3 : label 3 = label 4 := edge 3 (by decide)
      have h4 : label 4 = label 5 := edge 4 (by decide)
      have h5 : label 5 = label 0 := edge 5 (by decide)
      rcases indices with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [h1, h2, h3, h4, h5]
    · have h2 : label 2 = label 3 := edge 2 (by decide)
      have h3 : label 3 = label 4 := edge 3 (by decide)
      have h4 : label 4 = label 5 := edge 4 (by decide)
      have h5 : label 5 = label 0 := edge 5 (by decide)
      have h0 : label 0 = label 1 := edge 0 (by decide)
      rcases indices with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [h2, h3, h4, h5, h0]
    · have h3 : label 3 = label 4 := edge 3 (by decide)
      have h4 : label 4 = label 5 := edge 4 (by decide)
      have h5 : label 5 = label 0 := edge 5 (by decide)
      have h0 : label 0 = label 1 := edge 0 (by decide)
      have h1 : label 1 = label 2 := edge 1 (by decide)
      rcases indices with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [h3, h4, h5, h0, h1]
    · have h4 : label 4 = label 5 := edge 4 (by decide)
      have h5 : label 5 = label 0 := edge 5 (by decide)
      have h0 : label 0 = label 1 := edge 0 (by decide)
      have h1 : label 1 = label 2 := edge 1 (by decide)
      have h2 : label 2 = label 3 := edge 2 (by decide)
      rcases indices with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [h4, h5, h0, h1, h2]
    · have h5 : label 5 = label 0 := edge 5 (by decide)
      have h0 : label 0 = label 1 := edge 0 (by decide)
      have h1 : label 1 = label 2 := edge 1 (by decide)
      have h2 : label 2 = label 3 := edge 2 (by decide)
      have h3 : label 3 = label 4 := edge 3 (by decide)
      rcases indices with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [h5, h0, h1, h2, h3]
    · have h0 : label 0 = label 1 := edge 0 (by decide)
      have h1 : label 1 = label 2 := edge 1 (by decide)
      have h2 : label 2 = label 3 := edge 2 (by decide)
      have h3 : label 3 = label 4 := edge 3 (by decide)
      have h4 : label 4 = label 5 := edge 4 (by decide)
      rcases indices with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [h0, h1, h2, h3, h4]
  have sub : S ⊆ S.filter (fun x => miss x (label 0)) := by
    intro x hx
    obtain ⟨i, h⟩ := cover x hx
    rw [same i] at h
    exact Finset.mem_filter.mpr ⟨hx, h⟩
  have := (Finset.card_le_card sub).trans (cap 0)
  omega

end CPECCBridge

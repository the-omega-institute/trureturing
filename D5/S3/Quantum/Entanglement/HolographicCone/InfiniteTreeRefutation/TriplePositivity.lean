/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/TriplePositivity
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/TriplePositivity
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Positivity after splitting -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.TripleExtremality
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.TripleRigidity

/-! Positivity after splitting -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation

/-- Strict positivity on every proper nonempty old coalition. -/
def CoarsePositive {α : Type} [Fintype α] [DecidableEq α] (r : CoarseProfile α) : Prop :=
  ∀ A b, (A.Nonempty ∨ b = true) → (A ≠ Finset.univ ∨ b = false) → 0 < r A b

/-- Strict positivity on every proper nonempty new coalition. -/
def TriplePositive {α : Type} [Fintype α] [DecidableEq α] (f : TripleProfile α) : Prop :=
  ∀ A B, (A.Nonempty ∨ B.Nonempty) →
    (A ≠ Finset.univ ∨ B ≠ Finset.univ) → 0 < f A B

/-- Three-leaf splitting preserves strict nowhere-zero entropy. -/
theorem triple_positive {α : Type} [Fintype α] [DecidableEq α]
    (r : CoarseProfile α) (hr : CoarseSAC r) (hp : CoarsePositive r)
    (hw : 0 < r ∅ true) : TriplePositive (tripleFormula r (r ∅ true)) := by
  intro A B hne hproper
  by_cases h0 : B.card = 0
  · have he : B = ∅ := Finset.card_eq_zero.mp h0
    subst B
    have hA : A.Nonempty := hne.resolve_right (by simp)
    simpa [tripleFormula] using hp A false (Or.inl hA) (Or.inr rfl)
  by_cases h3 : B.card = 3
  · have he : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using h3)
    subst B
    have hA : A ≠ Finset.univ := hproper.resolve_right (by simp)
    simpa [tripleFormula] using hp A true (Or.inr rfl) (Or.inl hA)
  have hb : B.card ≤ 3 := by simpa using Finset.card_le_univ B
  have hm : B.card = 1 ∨ B.card = 2 := by omega
  simp only [tripleFormula, ite_eq_left hm]
  exact add_pos_of_nonneg_of_pos (hr.nonneg _ _) hw

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation

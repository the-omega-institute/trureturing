/- GID: D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Partition enumerators distinguish full binary rooted trees with marked covers. -/

import D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator.BinaryInduction

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

variable {P Q : Type} [Fintype P] [Fintype Q] [PartialOrder P] [PartialOrder Q]

/-- The coefficient counts valid assignments with the prescribed value multiplicities. -/
noncomputable def partitionCount (label : P ≃ Fin (Fintype.card P)) (m : ℕ →₀ ℕ) : ℕ :=
  Nat.card {f : P → ℕ // Valid label f ∧ ∀ i : ℕ, Nat.card {v : P // f v = i} = m i}

/-- Aval, Djenabou and McNamara, Conjecture 1.3 restricted to the full binary trees
from the third bullet of Section 5.1. Equal partition coefficients give an order
isomorphism preserving both markings of every cover. -/
theorem result (ω : P ≃ Fin (Fintype.card P)) (η : Q ≃ Fin (Fintype.card Q))
    (hP : BinaryRooted P) (hQ : BinaryRooted Q)
    (heq : ∀ m : ℕ →₀ ℕ, partitionCount ω m = partitionCount η m) :
    ∃ e : P ≃o Q, ∀ a b : P, a ⋖ b →
      (ω b < ω a ↔ η (e b) < η (e a)) := by
  have h : enumerator ω = enumerator η := by
    apply Subtype.ext
    apply MvPowerSeries.ext
    intro m
    change (Nat.card (Assignments ω m) : ℚ) = (Nat.card (Assignments η m) : ℚ)
    rw [target_card_eq,target_card_eq]
    exact_mod_cast heq m
  exact marked_iso_of_equal hP hQ ω η h

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

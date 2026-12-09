/- GID: D5/S3/Geometry/AngularReadouts/ExactOnePairChoiceObstruction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOnePairChoiceObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A pruned five-by-five mask has a unique maximum-degree vertex. Every pair containing it requires at least twenty candidates while two other vertices need only sixteen. -/
import D5.S3.Geometry.AngularReadouts.ExactOnePairChoice

namespace D5.S3.Geometry.AngularReadouts.ExactOnePairChoiceObstruction
open ExactOneMatchingSupport ExactOneMatchingEdges ExactOneMatchingChordCode ExactOneSingleVertexChoice ExactOnePairChoice
set_option autoImplicit false

/-- Rows, from column zero upwards: 11111, 01001, 11110, 00011, 10001. -/
def mask (i j : Fin 5) := (18628191 : ℕ).testBit (5*i.val+j.val)

theorem supported : Supported mask (Equiv.refl _) := by
  change ∀ j : Fin 5, mask j j=true
  decide

theorem all_used : prune mask (Equiv.refl _)=mask := by
  funext i j
  revert i j
  decide

theorem maximum : degree mask (.inl 0)=5 ∧ ∀ v : Vertex 5, v≠.inl 0 → degree mask v<5 := by decide

theorem greedy_gap :
    (∀ w : Vertex 5, w≠.inl 0 → 20≤cost mask (Equiv.refl _) (.inl 0,w)) ∧
    cost mask (Equiv.refl _) (.inl 2,.inr 4)=16 := by decide

theorem optimum :
    (∀ u w : Vertex 5, u≠w → 16≤cost mask (Equiv.refl _) (u,w)) ∧
    cost mask (Equiv.refl _) (.inl 0,.inl 1)=20 := by decide

end D5.S3.Geometry.AngularReadouts.ExactOnePairChoiceObstruction

/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATOrderedFaceWidth
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATOrderedFaceWidth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The three 64-valued vertex addresses of one shared tetrahedral face cannot realize an exact or existential middle cut at dimension 152 under any fixed read-once order. A linear batch with a common middle partition has a quantitative total-width lower bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATOrderedCutBounds
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFaceLocalTransfer

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATOrderedFaceWidth
set_option autoImplicit false

open Matrix
open KleinOctantSATOrderedCutBounds KleinOctantSATOrderedPermanentProbe
open KleinOctantSATBalancedCellPacking KleinOctantSATFaceLocalTransfer TwoSquareTransfer

variable {n : ℕ}

theorem face_budget (order : Cell n ≃ Fin (n*n)) (left right : Square n → List (Local ℚ))
    (start ending : Square n → Face → ℚ)
    (correct : ∀ A B,(splice (firstHalf order) A B).permanent =
      value (left A++right B) (start A) (ending B)) : 2^(n/8)≤64^3 := by
  have h := exact_width order (fun A => start A ᵥ* KleinOctantSATFaceLocalTransfer.product (left A)) (fun B => direct (right B) (ending B))
    (fun A B => (correct A B).trans (split ..))
  simpa [Face,Address] using h

theorem batch_budget (order : Cell n ≃ Fin (n*n)) {T J : Type*} [Fintype T] [Fintype J]
    (L R : T → Square n → J → ℚ)
    (correct : ∀ A B,(splice (firstHalf order) A B).permanent=∑ t,∑ j,L t A j*R t B j) :
    2^(n/8)≤Fintype.card T*Fintype.card J := by
  have h := exact_width order (fun A (p : T×J) => L p.1 A p.2) (fun B (p : T×J) => R p.1 B p.2)
    (fun A B => (correct A B).trans (Fintype.sum_prod_type (fun p : T×J => L p.1 A p.2*R p.1 B p.2)).symm)
  simpa only [Fintype.card_prod] using h

theorem witness_face_budget (order : Cell n ≃ Fin (n*n)) (L R : Square n → Face → Prop)
    (correct : ∀ A B,Binary A → Binary B →
      (0<(splice (firstHalf order) A B).permanent ↔ ∃ j,L A j ∧ R B j)) : 2^(n/8)≤64^3 := by
  simpa [Face,Address] using witness_width order L R correct

theorem beyond_one_face (hn : 152≤n) : 64^3 < 2^(n/8) := by
  calc
    64^3 < 2^19 := by decide
    _ ≤ 2^(n/8) := Nat.pow_le_pow_right (by decide) (by omega)


end D5.S3.Geometry.AngularReadouts.KleinOctantSATOrderedFaceWidth

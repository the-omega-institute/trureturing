/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantRookPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantRookPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The low physical bits of the first root on clause-restricted folded arrays read a permutation matrix. Their independent matrix-entry weights sum to the permanent over any commutative semiring. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantRookMasks
import D5.S3.Geometry.AngularReadouts.KleinOctantClauseWeights
import D5.S3.Geometry.AngularReadouts.KleinOctantPhysicalCube
import Mathlib.LinearAlgebra.Matrix.Permanent

namespace D5.S3.Geometry.AngularReadouts.KleinOctantRookPermanent
set_option autoImplicit false

open KleinOctantClauseBits KleinOctantClauseReduction KleinOctantClauseWeights
open KleinOctantRookMasks KleinOctantPhysicalCube KleinOctantEndpointLifts TernarySupportTransfer
variable {m q : ℕ}

abbrev checks (e : Fin (m+1) ≃ Test q) := mask ∘ e
abbrev signs (e : Fin (m+1) ≃ Test q) := polarity ∘ e

noncomputable def assignments (e : Fin (m+1) ≃ Test q) :
    Equiv.Perm (Fin q) ≃ Solutions (checks e) (signs e) := by
  let f (σ : Equiv.Perm (Fin q)) : Solutions (checks e) (signs e) := ⟨board σ,fun j => board_ok σ (e j)⟩
  exact Equiv.ofBijective f ⟨fun _ _ h => board_injective (congrArg Subtype.val h),by
    intro x
    obtain ⟨σ,h⟩ := decode x.val (fun j => by simpa using x.property (e.symm j))
    exact ⟨σ,Subtype.ext h.symm⟩⟩

noncomputable def weight {R : Type*} [CommSemiring R] (A : Matrix (Fin q) (Fin q) R)
    (a : Fin (m+1) → Array107 ℚ) : R :=
  ∏ j, ∏ i, if (⌊rootWord a (scale m (q*q))⌋₊).testBit (cell i j).val then A i j else 1

theorem root_digit (s : Clauses m (q*q)) (pos : Fin (m+1) → Bool) (x : Bits (q*q)) (t : Fin (q*q)) :
    (⌊rootWord (encode s pos x) (scale m (q*q))⌋₊).testBit t.val=decide ((x t).val=1) := by
  have h := root_read s pos x
  have eq : rootWord (encode s pos x) (scale m (q*q))=
      (padded 0 (32*4^m+1) x:ℕ) := by
    rw [h]; simp [padded,scale]; ring
  rw [eq,Nat.floor_natCast]
  simpa using middle 0 (32*4^m+1) x t

theorem permanent (hq : 0<q) (e : Fin (m+1) ≃ Test q) {R : Type*} [CommSemiring R]
    (A : Matrix (Fin q) (Fin q) R) :
    letI : Fintype (Solutions (checks e) (signs e)) := Fintype.ofFinite _
    letI : Fintype (Arrays (checks e) (signs e)) := Fintype.ofEquiv _ (correspond _ _ (fun i => nonempty hq (e i)))
    ∑ a : Arrays (checks e) (signs e), weight A a.val=A.permanent := by
  classical
  let : Fintype (Solutions (checks e) (signs e)) := Fintype.ofFinite _
  let : Fintype (Arrays (checks e) (signs e)) := Fintype.ofEquiv _ (correspond _ _ (fun i => nonempty hq (e i)))
  let F (x : Solutions (checks e) (signs e)) := weight A (encode (checks e) (signs e) x.val)
  refine (weighted (checks e) (signs e) (fun i => nonempty hq (e i)) (weight A)).trans ?_
  refine ((assignments e).sum_comp F).symm.trans ?_
  apply Finset.sum_congr rfl
  intro σ _
  change (∏ j, ∏ i, if (⌊rootWord (encode (checks e) (signs e) (board σ)) (scale m (q*q))⌋₊).testBit
    (cell i j).val then A i j else 1)=∏ j, A (σ j) j
  apply Finset.prod_congr rfl
  intro j _
  simp_rw [root_digit,board_cell]
  rw [Finset.prod_eq_single (σ j)]
  · simp
  · intro i _ ne; simp [ne]
  · simp



end D5.S3.Geometry.AngularReadouts.KleinOctantRookPermanent

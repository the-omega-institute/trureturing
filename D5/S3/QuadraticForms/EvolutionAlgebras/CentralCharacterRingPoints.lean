/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: The central-character construction realizes the finite group over point rings. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRealization
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedConstantPoints

/-!
# Ring points of the central-character construction

If the scalar polynomial splits into distinct roots, the weighted paired
product of the quotient subdivision realizes the constant finite group.
-/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRingPoints

open scoped BigOperators
open Polynomial CentralCharacterRealization
open D5.S3.FiniteGroups.CayleyDigraph
open PairedDigraphEvolutionAlgebra (Coordinates)
open PairedDigraphRingPoints (Aut)

variable {H K S I : Type*} [Group H] [Fintype H] [Field K] [CommRing S] [Fintype I]
variable (C : Subgroup H) (hC : C ≤ Subgroup.center H) {m : ℕ}
variable (χ : C ≃* rootsOfUnity (m - 1) K)

/-- The central-character product with weights transported to the point ring. -/
def pointProduct (φ : K →+* S) :
    MultilinearMap S (fun _ : Fin m => Coordinates S (Vertices C)) (Coordinates S (Vertices C)) :=
  letI : C.Normal := Subgroup.normal_of_le_center hC
  letI := Fintype.ofFinite (Vertices C)
  WeightedPairedDigraphEvolutionAlgebra.product (fun v u => φ (weights C χ v u)) m

/-- Over every point ring, the automorphisms of the central-character product
are the complete idempotent partitions indexed by the prescribed group. -/
def pointsEquiv (φ : K →+* S) (hm : 2 ≤ m)
    (r : I → rootsOfUnity (m - 1) K) (hr : Function.Injective r)
    (hsplit : X ^ (m - 1) - 1 = ∏ t, (X - Polynomial.C (r t).val.val)) :
    WeightedPairedConstantPoints.Partition H S ≃ Aut (pointProduct C hC χ φ) := by
  letI : C.Normal := Subgroup.normal_of_le_center hC
  letI := Fintype.ofFinite (Vertices C)
  let G := action C χ hC
  have hw : WeightedPairedDigraphRingPoints.UnitWeights Subdivision.adj (weights C χ) := by
    intro v u
    refine ⟨fun h => ((weights_support C χ v u).mpr h).isUnit, fun h => ?_⟩
    exact not_ne_iff.mp (fun he => h ((weights_support C χ v u).mp he))
  choose d hd hphase using fun t => action_scalar C χ hC (r t)
  exact WeightedPairedConstantPoints.pointsEquiv φ G hm Subdivision.adj_irrefl hw
    (.core 1) (fun v => (Subdivision.stronglyConnected (.core 1) v).to_reflTransGen)
    (action_perm_surjective C χ hC) (faithful C χ hC)
    (fun t => (r t).val.val) (rootsOfUnity.coe_injective.comp hr) hsplit d hd
    (fun t v => congrArg (fun z : rootsOfUnity (m - 1) K => z.val.val) (hphase t v))

end D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRingPoints

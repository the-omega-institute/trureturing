import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureReduction
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureNamedUnsigned

/-! Transverse affine actions preserve the geometry of two inactive free axes.
Exterior cancellation reduces the fourteen-pure branch to named incidence and
vertex-level contradictions. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureComplete

open Finset
open scoped Classical
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9GeometricNumericalBridge (pureWords)
open Q9FourteenPureAmbient (Geometry)
open Q9FourteenPureGeometricCases (exists_remaining_geometry)

/-- Two separated balanced cubic subgraphs with 258 vertices in total cannot have
fourteen pure chosen-parity fibres when two free axes are inactive for transverse
distance-two contacts and all chosen cross-colour distance-two contacts use a
transverse coordinate. -/
theorem no_fourteen_pure {R B : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, 2 ≤ hammingDist x y)
    (hbR : IsBalanced R) (hbB : IsBalanced B)
    (hrR : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hrB : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hlargeR : 66 ≤ R.card) (hlargeB : 66 ≤ B.card) (htotal : R.card + B.card = 258)
    (hpure : (pureWords R B b g).card = 14)
    (hinside : ∀ A ∈ minimumDisplacements R B b 2, ¬ A ⊆ univ.map e)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i : Fin 4,
      ({j, g i} : Finset (Fin 9)) ∉ minimumDisplacements R B b 2 ∧
      ({k, g i} : Finset (Fin 9)) ∉ minimumDisplacements R B b 2) : False := by
  have h : Geometry R B (univ.map e) g b j k :=
    ⟨hcover, hj, hk, hjk, hrR, hrB, hbR, hbB, hsep, hlargeR, hlargeB, htotal,
      hpure, hinside, hmissing⟩
  obtain ⟨_, _, _, _, _, _, _, _, h'⟩ := Q9FourteenPureAmbient.exists_normalized (e := e) h
  obtain ⟨_, _, _, hcase, hc, hRC, hBC⟩ := exists_remaining_geometry h'
  exact Q9FourteenPureNamedUnsigned.no_named_unsigned hc hcase hRC hBC

#print axioms no_fourteen_pure

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureComplete

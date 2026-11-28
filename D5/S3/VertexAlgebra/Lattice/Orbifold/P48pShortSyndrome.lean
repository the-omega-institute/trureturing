/- GID: D5/S3/VertexAlgebra/Lattice/Orbifold/P48pShortSyndrome
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/Orbifold/P48pShortSyndrome
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The first nineteen P48p pairing rows distinguish short ternary words. -/

import D5.S3.VertexAlgebra.Lattice.Orbifold.P48pSyndromeFrame
import D5.S3.VertexAlgebra.Lattice.Orbifold.ShortTernarySyndrome

/-!
The first nineteen rows of the catalogue pairing matrix distinguish ternary
words of weight at most three, checked by the shared packed syndrome enumeration.
-/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48pShortSyndrome

open LatticeGeneratingFieldLocality (Charge bilinear)
open NormTwoTernarySyndrome (ternarySyndrome)
open P48pShortSyndromeCertificate (all_bucket_nodup columnData)
open P48pSyndromeFrame (p48pPairingFrame p48pCatalogueData)
open ShortTernarySyndrome (wideColumn injective_of_bucket_nodup)

private def rowIndex (i : ℕ) : Fin 48 := ⟨i % 48, Nat.mod_lt _ (by decide)⟩

private def column (i : Fin 48) : ℕ × ℕ := columnData.getD i.val (0, 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem column_eq (i : Fin 48) : column i =
    (wideColumn p48pPairingFrame rowIndex 19 (i, 1),
      wideColumn p48pPairingFrame rowIndex 19 (i, 2)) := by
  fin_cases i <;> decide +kernel

/-- The first nineteen syndrome trits distinguish every two words of Hamming
weight at most three. -/
theorem p48p_short_syndrome_injective :
    Set.InjOn (ternarySyndrome p48pPairingFrame) {u | hammingNorm u ≤ 3} :=
  injective_of_bucket_nodup p48pPairingFrame rowIndex column 16 column_eq all_bucket_nodup

/-- The catalogue P48p lattice has no vectors of norm two. -/
theorem p48p_catalogue_rootless (x : Charge p48pCatalogueData) :
    bilinear p48pCatalogueData x x ≠ 2 :=
  P48pSyndromeFrame.p48p_catalogue_rootless p48p_short_syndrome_injective x

#print axioms p48p_short_syndrome_injective
#print axioms p48p_catalogue_rootless

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48pShortSyndrome

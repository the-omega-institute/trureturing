/- GID: D5/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/OddSource
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/OddSource
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual odd-source mode compatibility between the standard and Leech frame coordinates. -/

import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneFieldTransport
import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechOddCurrentComplementaryCommutation
import D5.S3.VertexAlgebra.Modules.RankOne.ActualCoordinateDiagonalCurrent
import Batteries.Tactic.OpenPrivate

/-! Transport the untwisted odd-source action used by mixed Borcherds. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction

open ActualLeechHyperbolic (leechData)
open ActualLeechNormFourFrame (Index)
open ActualLeechHalfFockCurrents (orthonormalBasis)
open ActualLeechHalfFockTensorSplit (SinglePolynomial polynomialSign)
open LeechFrameRankOneFieldTransport
  (embed embed_injective source source_apply source_parity standard standard_embed
    standard_unit frame_standard_untwisted)
open LatticeGeneratingFieldLocality (Carrier Charge Oscillator)
open LatticeInvolution (FixedCarrier theta mem_fixedSpace mem_eigenspace)
open TwistedGround.Orbifold.NativeOddTwistedIntertwiner (OddCarrier oddMode)
open RankOneTwistedParity (evenHeisenberg evenHeisenberg_fixed)
open ActualCoordinateDiagonalCurrent (oddCoordinate oddModes)
open MvPolynomial

open private Supported coordinateSpace even_coordinate from
  D5.S3.VertexAlgebra.Modules.RankOne.RankOneSource
open private untwistedModes oddMode_val from
  D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechOddCurrentComplementaryCommutation

noncomputable section

variable {i : Fin leechData.rank} {a : ℂ}
  (ha : a^2 * (leechData.G i i : ℂ) = 1)

include ha in
private theorem scale_ne_zero : a ≠ 0 := by
  intro h
  simp [h] at ha

private def readCoordinate (a : ℂ) : Oscillator leechData →ₐ[ℂ] SinglePolynomial :=
  aeval fun x => a⁻¹ • (X x.2 : SinglePolynomial)

include ha in
private theorem embed_readCoordinate {q : Oscillator leechData} (hq : q ∈ coordinateSpace i) :
    embed (standard i a) (readCoordinate a q) = q := by
  classical
  let F := (embed (standard i a)).comp (readCoordinate a)
  have hX (x : Fin leechData.rank × ℕ) (hx : x.1 = i) : F (X x) = X x := by
    change embed (standard i a) (readCoordinate a (X x)) = X x
    rw [standard_embed, readCoordinate, aeval_X, map_smul, aeval_X, smul_smul,
      inv_mul_cancel₀ (scale_ne_zero ha), one_smul]
    exact congrArg X (Prod.ext hx.symm rfl)
  change F q = q
  rw [q.as_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hs : Supported i d := by
    by_contra h
    exact (mem_support_iff.mp hd) (hq d h)
  have hp : d.prod (fun x k => (F ∘ X) x ^ k) =
      d.prod (fun x k => (X x : Oscillator leechData) ^ k) := by
    unfold Finsupp.prod
    apply Finset.prod_congr rfl
    intro x hx
    change F (X x) ^ (d x) = (X x : Oscillator leechData) ^ (d x)
    rw [hX x (hs x hx)]
  rw [MvPolynomial.aeval_unique F, aeval_monomial, hp, MvPolynomial.algebraMap_eq,
    ← monomial_eq]

include ha in
/-- Every vector in either actual source carrier has a normalized polynomial
representative. The choice below is linear because it is coordinate substitution. -/
private theorem source_cover {v : Carrier leechData}
    (hv : v ∈ (coordinateSpace i).map (Finsupp.lsingle (0 : Charge leechData))) :
    source (standard i a) (readCoordinate a (v 0)) = v := by
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hv
  change Finsupp.single 0 (embed (standard i a) (readCoordinate a
    (Finsupp.single (0 : Charge leechData) q 0))) = Finsupp.single 0 q
  rw [Finsupp.single_eq_same, embed_readCoordinate ha hq]

private def sourcePolynomial (a : ℂ) :
    Carrier leechData →ₗ[ℂ] SinglePolynomial :=
  (readCoordinate a).toLinearMap.comp (Finsupp.lapply 0)

include ha in
private theorem polynomial_parity {v : Carrier leechData} {sign : ℂ}
    (hv : theta leechData v = sign • v)
    (hcover : source (standard i a) (sourcePolynomial a v) = v) :
    polynomialSign ℕ (sourcePolynomial a v) = sign • sourcePolynomial a v := by
  have h := congrArg (fun w : Carrier leechData => w 0)
    ((source_parity (standard i a) (sourcePolynomial a v)).symm.trans
      (show theta leechData (source (standard i a) (sourcePolynomial a v)) =
          source (standard i a) (sign • sourcePolynomial a v) from by
        rw [hcover, hv, map_smul, hcover]))
  apply embed_injective (standard i a) (standard_unit i a ha)
  simpa only [source_apply, Finsupp.single_eq_same] using h

/-- The actual fixed source in the chosen frame, with the same polynomial
as in the standard coordinate. -/
def fixedSource (c : Index) : evenHeisenberg leechData i →ₗ[ℂ] FixedCarrier leechData :=
  (((source (orthonormalBasis c)).comp (sourcePolynomial a)).comp
    (evenHeisenberg leechData i).subtype).codRestrict _ fun v => by
      have hc : source (standard i a) (sourcePolynomial a v.val) = v.val :=
        source_cover ha (even_coordinate v.property)
      have hv : theta leechData v.val = (1 : ℂ) • v.val := by
        simpa only [one_smul] using evenHeisenberg_fixed leechData i v.val v.property
      exact (mem_fixedSpace leechData _).mpr (by
        change theta leechData (source (orthonormalBasis c) (sourcePolynomial a v.val)) = _
        rw [source_parity, polynomial_parity ha hv hc, one_smul] <;> rfl)

/-- The corresponding odd charge-zero source in the same frame direction. -/
def oddSource (c : Index) : oddCoordinate leechData i →ₗ[ℂ] OddCarrier leechData :=
  (((source (orthonormalBasis c)).comp (sourcePolynomial a)).comp
    (oddCoordinate leechData i).subtype).codRestrict _ fun v => by
      have hc : source (standard i a) (sourcePolynomial a v.val) = v.val :=
        source_cover ha v.property.2
      have hv := (mem_eigenspace leechData (-1) v.val).mp v.property.1
      exact (mem_eigenspace leechData (-1) _).mpr (by
        change theta leechData (source (orthonormalBasis c) (sourcePolynomial a v.val)) = _
        rw [source_parity, polynomial_parity ha hv hc, map_smul] <;> rfl)

/-- The frame embedding of the odd source intertwines the actual fixed-source modes. -/
theorem oddSource_mode (c : Index) (n : ℤ) (v : evenHeisenberg leechData i)
    (u : oddCoordinate leechData i) :
    oddSource ha c (oddModes leechData i n v u) =
      untwistedModes n (fixedSource ha c v) (oddSource ha c u) := by
  let p := sourcePolynomial a v.val
  let q := sourcePolynomial a u.val
  let x := oddModes leechData i n v u
  have hv : source (standard i a) p = v.val := source_cover ha (even_coordinate v.property)
  have hu : source (standard i a) q = u.val := source_cover ha u.property.2
  obtain ⟨w, hframe, hstd⟩ := frame_standard_untwisted c i a ha p q n
  rw [hv, hu] at hstd
  have hx : source (standard i a) w = x.val := hstd.symm
  have hre : sourcePolynomial a x.val = w := by
    apply embed_injective (standard i a) (standard_unit i a ha)
    change embed (standard i a) (readCoordinate a (x.val 0)) = embed (standard i a) w
    have he := (source_cover ha x.property.2).trans hx.symm
    simpa only [source_apply, Finsupp.single_eq_same] using
      congrArg (fun y : Carrier leechData => y 0) he
  apply Subtype.ext
  change source (orthonormalBasis c) (sourcePolynomial a x.val) =
    (oddMode leechData (fixedSource ha c v) n
      (oddSource ha c u)).val
  rw [oddMode_val, hre]
  exact hframe.symm

end
end D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction

#print axioms D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction.oddSource_mode

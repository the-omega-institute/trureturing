/- GID: D5/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/NativeParityFusion
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneJacobiRestriction/NativeParityFusion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The original Leech odd field generates the actual rank-one parity-changing channel. -/

import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.ProjectedBorcherds
import D5.S3.VertexAlgebra.Modules.RankOne.ActualRankOneOddFusion

/-!
The normalized frame projection of the original native Leech intertwiner
recovers the corrected standard-coordinate coefficient. The complementary
oscillators and the ambient ground module enter only through their contraction
pairing. The literal standard sectors share the ground line used by the
rank-one uniqueness theorem.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction

noncomputable section

open ActualLeechHyperbolic (leechData)
open ActualLeechNormFourFrame (Index)
open ActualLeechHalfFockCurrents (orthonormalBasis)
open ActualLeechHalfFockTensorSplit (ComplementPolynomial polynomialSign)
open ActualLeechOddCurrentComplementaryCommutation (native_mixedJacobi)
open ActualCoordinateDiagonalCurrent (oddCoordinate oddGrade oddModes current)
open HalfFock.ActualEnergyCovariance (correctedField_L_zero_commutator)
open IntertwinerZhuTop (Modes Borcherds shiftedModes)
open LatticeHalfFockChargedTensorCoefficients (ActualGround)
open LatticeHalfFockCorrectedField (correctedField)
open LatticeHalfFockGradedTrace (actualTensorL0)
open LeechFrameRankOneFieldTransport (embed source standard)
open RankOneTwistedTopDetection
  (Sector PhysicalCoefficients PhysicalCovariance sectorModes lowestWeight lowestVector
    mem_sectorGrade_iff)
open TwistedGround.Orbifold.NativeOddTwistedIntertwiner (J field field_coeff)
open scoped TensorProduct VertexOperator

open private scale_ne_zero sourcePolynomial source_cover from
  D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.OddSource
open private parityInclusion from
  D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechFrameRankOneJacobiRestriction.ProjectedBorcherds
open private normalized from
  D5.S3.VertexAlgebra.Modules.RankOne.ActualCoordinateDiagonalCurrent
open private Admissible corrected_lowest_coefficient from
  D5.S3.VertexAlgebra.Modules.RankOne.ActualRankOneOddFusion

variable {hu : IsUnit leechData.G.det} {i : Fin leechData.rank} {a : ℂ}
  {g : ActualGround leechData hu} {e f : ℕ} {s : Bool}
  (ha : a ^ 2 * (leechData.G i i : ℂ) = 1) (hg : g ≠ 0) (he : e < 2) (hf : f < 2)
  (c : Index) (k : ComplementPolynomial c) (z : ActualGround leechData hu)
  (q : ComplementPolynomial c →ₗ[ℂ] ℂ) (r : ActualGround leechData hu →ₗ[ℂ] ℂ)
  (t : ℂ) (ht : t * t = 1)
  (hk : polynomialSign _ k = t • k) (hq : ∀ v, q (polynomialSign _ v) = t * q v)
  (hIn : TwistedGround.Orbifold.NativeOddTwistedIntertwiner.paritySign s =
    RankOneTwistedTopDetection.paritySign e * t)
  (hOut : TwistedGround.Orbifold.NativeOddTwistedIntertwiner.paritySign (!s) =
    RankOneTwistedTopDetection.paritySign f * t)

local notation "Y" => Sector leechData hu i a g e
local notation "X" => Sector leechData hu i a g f
local notation "U" => oddCoordinate leechData i
local notation "P" =>
  projectedModes ha hg hg he hf c k z q r t ht hk hq hIn hOut (J leechData hu s)

/-- The native half-integer modes, extended by zero to complex indices. -/
def nativeProjectedParityField : PhysicalCoefficients U Y X := by
  classical
  exact fun p => if h : ∃ n : ℤ, p = (1 / 2 : ℂ) + (n : ℂ) then P h.choose else 0

local notation "H" => nativeProjectedParityField ha hg he hf c k z q r t ht hk hq hIn hOut

private theorem nativeProjected_half (n : ℤ) : H ((1 / 2 : ℂ) + (n : ℂ)) = P n := by
  unfold nativeProjectedParityField
  split_ifs with h
  · have hn : h.choose = n := Int.cast_injective (α := ℂ) (add_left_cancel h.choose_spec.symm)
    rw [hn]
  · exact (h ⟨n, rfl⟩).elim

set_option maxHeartbeats 1600000 in
-- Both parity casts preserve the underlying tensor, while the two coordinate
-- equivalences determine the input and output standard polynomials.
private theorem nativeProjected_coefficient (n : ℤ) (u : U) (v : Y) :
    (P n u v).val = (q k * r z) • (correctedField leechData hu u.val).coeff (-2*n-3) v.val := by
  let scale := scale_ne_zero ha
  let Cin := sectorCoordinates leechData hu i a scale g hg e
  let Cout := sectorCoordinates leechData hu i a scale g hg f
  let p := sourcePolynomial a u.val
  let w := (Cin.symm v).val
  have hp : source (standard i a) p = u.val := source_cover ha u.property.2
  have hv : v.val = embed (standard i a) w ⊗ₜ[ℂ] g := by
    simpa only [Cin, w, LinearEquiv.apply_symm_apply] using
      sectorCoordinates_val leechData hu i a scale g hg e (Cin.symm v)
  obtain ⟨A, hframe, hstandard⟩ :=
    twistedProjection_coefficient c hu q r i a ha g hg p (-2*n-3)
  let out := P n u v
  have hpoly : (Cout.symm out).val =
      (q k * r z) • A w := by
    simp only [out, Cout, projectedModes, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.comp_apply, sectorOutput,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.codRestrict_apply,
      Submodule.subtype_apply]
    change twistedProjection c hu q r (((field leechData hu s (oddSource ha c u)).coeff (-2*n-3))
          (parityInclusion hIn.symm (sectorInput scale hg he c k z t hk v))).val =
      (q k * r z) • A w
    rw [field_coeff]
    change twistedProjection c hu q r
        ((correctedField leechData hu (source (orthonormalBasis c) p)).coeff (-2*n-3)
          (twistedInclusion c hu k z w)) = _
    have h := LinearMap.congr_fun hframe (twistedInclusion c hu k z w)
    simp only [LinearMap.comp_apply] at h
    rw [h]
    change A (twistedProjection c hu q r
      ((ActualLeechHalfFockTensorSplit.nativeTensorSplit c hu).symm ((w ⊗ₜ[ℂ] k) ⊗ₜ[ℂ] z))) = _
    rw [twistedProjection_tmul, smul_smul, map_smul]
  have hout : out.val = embed (standard i a) (Cout.symm out).val ⊗ₜ[ℂ] g := by
    simpa only [Cout, LinearEquiv.apply_symm_apply] using
      sectorCoordinates_val leechData hu i a scale g hg f (Cout.symm out)
  rw [hout, hpoly, hv, ← hp, hstandard g w, map_smul, TensorProduct.smul_tmul']

set_option maxHeartbeats 1400000 in
-- Rewriting the coefficient and the commutator checks the nested sector subtypes.
private theorem nativeProjected_covariance : PhysicalCovariance 1 (oddGrade leechData i) H := by
  intro j d b u v
  by_cases hj : ∃ n : ℤ, j = (1 / 2 : ℂ) + (n : ℂ)
  · obtain ⟨n, rfl⟩ := hj
    rw [nativeProjected_half, nativeProjected_coefficient]
    have hgrade : u.val.val ∈
        LatticePositiveEnergy.grade leechData (1 + d) := u.property
    have hv := mem_sectorGrade_iff.mp v.property
    have h := LinearMap.congr_fun (correctedField_L_zero_commutator leechData hu (1 + d)
      u.val.val hgrade (-2*n-3)) v.val.val
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      hv, map_smul, sub_eq_iff_eq_add, ← add_smul] at h
    rw [map_smul, h, smul_comm (q k * r z)]
    congr 2
    push_cast
    ring
  · simp only [nativeProjectedParityField, dite_eq_right hj, LinearMap.zero_apply,
      Submodule.coe_zero, map_zero, smul_zero]

local notation "sigma" => (1 + lowestWeight leechData e - lowestWeight leechData f)

set_option maxHeartbeats 1200000 in
-- Reindexing preserves the actions on all three dependent carriers.
private theorem nativeProjected_jacobi (hne : e ≠ f) :
    Borcherds (oddModes leechData i) (sectorModes (normalized ha) he)
      (sectorModes (normalized ha) hf) (shiftedModes H sigma) := by
  have hhalf : shiftedModes H (1 / 2) = P := by
    funext n
    exact nativeProjected_half ha hg he hf c k z q r t ht hk hq hIn hOut n
  have hB := projectedBorcherds ha hg hg he hf c k z q r t ht hk hq hIn hOut
    (J leechData hu s) (native_mixedJacobi hu s)
  rw [← hhalf] at hB
  have hsigma : sigma = (1 / 2 : ℂ) + ((e : ℤ) : ℂ) := by
    have hef : (e : ℂ) + (f : ℂ) = 1 := by
      exact_mod_cast (show e + f = 1 by omega)
    unfold lowestWeight
    push_cast
    linear_combination -hef / 2
  rw [hsigma]
  exact hB.reindex_physical (e : ℤ)

set_option maxHeartbeats 1600000 in
-- The uniqueness application compares all of the instantiated sector actions.
/-- For either parity flip, the original projected Leech field has the corrected
coefficients on the literal rank-one sectors, with lowest-current coefficient
one or one half. Every mixed-Jacobi family with actual tensor energy covariance
is a unique scalar multiple of it. The normalized contraction can use any frame
coordinate and any ambient ground vector paired with its functional. -/
theorem native_projected_parity_fusion (hne : e ≠ f) (hpair : q k * r z = 1) :
    let H₀ := H
    PhysicalCovariance 1 (oddGrade leechData i) H₀ ∧
    Borcherds (oddModes leechData i) (sectorModes (normalized ha) he)
      (sectorModes (normalized ha) hf) (shiftedModes H₀ sigma) ∧
    (∀ (n : ℤ) (u : U) (v : Y), (H₀ ((1 / 2 : ℂ) + (n : ℂ)) u v).val =
      (correctedField leechData hu u.val).coeff (-2*n-3) v.val) ∧
    H₀ (((e : ℂ) - (f : ℂ)) / 2) (current i a) (lowestVector he) =
      (if e = 0 then (1 : ℂ) else 1 / 2) • lowestVector hf ∧
    ∀ F : PhysicalCoefficients U Y X,
      PhysicalCovariance 1 (oddGrade leechData i) F →
      Borcherds (oddModes leechData i) (sectorModes (normalized ha) he)
        (sectorModes (normalized ha) hf) (shiftedModes F sigma) →
      ∃! scalar : ℂ, F = scalar • H₀ := by
  dsimp only
  have hCov := nativeProjected_covariance ha hg he hf c k z q r t ht hk hq hIn hOut
  have hJac := nativeProjected_jacobi ha hg he hf c k z q r t ht hk hq hIn hOut hne
  have hcoeff (n : ℤ) (u : U) (v : Y) :
      (H ((1 / 2 : ℂ) + (n : ℂ)) u v).val =
        (correctedField leechData hu u.val).coeff (-2*n-3) v.val := by
    rw [nativeProjected_half, nativeProjected_coefficient, hpair, one_smul]
  let n := (e : ℤ) - 1
  have hIndex : (1 / 2 : ℂ) + (n : ℂ) = ((e : ℂ) - (f : ℂ)) / 2 := by
    have hef : (e : ℂ) + (f : ℂ) = 1 := by
      exact_mod_cast (show e + f = 1 by omega)
    dsimp [n]
    push_cast
    linear_combination hef / 2
  have hExponent : -2*n-3 = -(e : ℤ) + (f : ℤ) - 2 := by
    dsimp [n]
    omega
  have hcurrent := hcoeff n (current i a) (lowestVector he)
  rw [hIndex, hExponent] at hcurrent
  refine ⟨hCov, hJac, hcoeff, Subtype.ext (hcurrent.trans
    (corrected_lowest_coefficient ha he hf hne)), ?_⟩
  intro F hFcov hFjac
  exact ActualRankOneOddFusion.physical_unique_up_to_scalar ha hg he hf
    (show Admissible ha he hf F from ⟨hFcov, hFjac⟩)
    (show Admissible ha he hf H from ⟨hCov, hJac⟩) hne hcurrent

end
end D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction

#print axioms D5.S3.VertexAlgebra.LeechFrameRankOneJacobiRestriction.native_projected_parity_fusion

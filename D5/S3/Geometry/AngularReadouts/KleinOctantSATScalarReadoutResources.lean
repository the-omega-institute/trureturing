/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATScalarReadoutResources
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATScalarReadoutResources
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound the actual Euclidean candidate count and binary continuant sizes on the fixed board sample by explicit polynomials in matrix order and total entry precision. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBoundedScalarQuery

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarReadoutResources
open KleinOctantSATTwoClauseFixedNodes (fileValue)
open KleinOctantSATRationalBoardClearing (inputBits)
open KleinOctantSATTwoClauseResidueBounds (radius exponent)
open KleinOctantSATBoundedScalarQuery (node nodeExponent)
open KleinOctantSATBoundedRationalReadout (scale)
open KleinOctantSATConvergentScan (candidates)
open KleinOctantSATEuclideanQuotients (digits)
set_option autoImplicit false

/-- Unreduced integer representations also bound the normalized input to Euclid. -/
private theorem normalize (a d : ℕ) (hd : 0<d) :
    let x := (a : ℚ)/d
    x.num.natAbs≤a ∧ x.den≤d := by
  let x := (a : ℚ)/d
  obtain ⟨c,hn,ht⟩ := Rat.num_den_mk (q:=x) (n:=(a : ℤ)) (d:=(d : ℤ))
    (by exact_mod_cast hd.ne') (by rw [Rat.divInt_eq_div]; simp [x])
  have hc : c≠0 := by rintro rfl; simp at ht; omega
  have hnum := congrArg Int.natAbs hn
  have hden := congrArg Int.natAbs ht
  simp only [Int.natAbs_natCast,Int.natAbs_mul] at hnum hden
  exact ⟨(Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hc)).trans_eq hnum.symm,
    (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hc)).trans_eq hden.symm⟩

private theorem normalized_sample (z : ℤ) (d M : ℕ) :
    |(z : ℚ)/d|/(M : ℚ)=(z.natAbs : ℚ)/(d*M : ℕ) := by
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) d),div_div,Nat.cast_mul]
  apply congrArg (fun t : ℚ => t/(d*M))
  rw [←Int.cast_abs]
  exact congrArg (Int.cast : ℤ → ℚ) (Int.natCast_natAbs z).symm

def denominatorBits (k b : ℕ) := b+nodeExponent k b+2
def candidateBits (k b : ℕ) := 2*denominatorBits k b+
  max (exponent k (b+nodeExponent k b)) (b+nodeExponent k b+1)+2

theorem bounds {k b : ℕ} (A : Matrix (Fin k) (Fin k) ℚ) (hb : inputBits A≤b) :
    let y := fileValue A (node k b : ℚ)
    let x := |y|/(scale (2^b) (radius k b) : ℚ)
    let vs := candidates x.num.natAbs x.den
    vs.length≤2*denominatorBits k b ∧ ∀ v∈vs,
      v.1.size≤candidateBits k b ∧ v.2.size≤candidateBits k b := by
  dsimp only
  let e := nodeExponent k b
  let U := exponent k (b+e)
  let M := scale (2^b) (radius k b)
  have hm : 0<M := by dsimp [M,scale]; omega
  have modEq : M=node k b+1 := by
    simp only [M,scale,node,nodeExponent,pow_add,pow_one,radius]
  have mBound : M≤2^(e+1) := by
    rw [modEq,pow_succ]; change 2^e+1≤2^e*2
    have := Nat.two_pow_pos e
    omega
  obtain ⟨z,d,hd,hdD,hz,hy⟩ := KleinOctantSATBoundedScalarQuery.answer_representation A hb
  let x := |fileValue A (node k b : ℚ)|/(M : ℚ)
  have hx : x=(z.natAbs : ℚ)/(d*M : ℕ) := by
    change |fileValue A (node k b : ℚ)|/(M : ℚ)=_
    rw [hy]
    exact normalized_sample z d M
  have ⟨boundNum,boundDen⟩ := normalize z.natAbs (d*M) (Nat.mul_pos hd hm)
  rw [←hx] at boundNum boundDen
  have hB : x.den≤2^(b+e+1) := by
    apply boundDen.trans
    simpa [pow_add,mul_assoc] using Nat.mul_le_mul hdD mBound
  have hA : x.num.natAbs≤2^U := boundNum.trans hz
  have bits : x.den.size≤denominatorBits k b := by
    apply Nat.size_le.mpr
    change x.den<2^((b+e+1)+1)
    rw [pow_succ]; have := Nat.two_pow_pos (b+e+1); omega
  let a := x.num.natAbs
  let B := x.den
  let t := (digits a B).length
  let P := max U (b+e+1)
  have length : t≤2*denominatorBits k b :=
    (KleinOctantSATEuclideanQuotients.length_bound a B).trans (Nat.mul_le_mul_left _ bits)
  refine ⟨(KleinOctantSATConvergentScan.count a B).trans (Nat.mul_le_mul_left _ bits),?_⟩
  intro v hv
  have ha : a≤2^P := hA.trans (Nat.pow_le_pow_right (by decide) (le_max_left ..))
  have hB' : B≤2^P := hB.trans (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  have sumBound : a+B+1<2^(P+2) := by
    rw [pow_add]; have := Nat.two_pow_pos P; omega
  have mag := KleinOctantSATConvergentScan.magnitude (a:=a) (b:=B) hv
  have sizeOf (v : ℕ) (h : v≤2^t*(a+B+1)) : v.size≤candidateBits k b := by
    apply Nat.size_le.mpr
    change v<2^(2*denominatorBits k b+P+2)
    apply (h.trans_lt (Nat.mul_lt_mul_of_pos_left sumBound (Nat.two_pow_pos t))).trans_le
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide); omega
  exact ⟨sizeOf _ mag.1,sizeOf _ mag.2⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarReadoutResources

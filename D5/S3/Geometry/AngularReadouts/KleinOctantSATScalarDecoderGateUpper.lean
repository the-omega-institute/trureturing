/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATScalarDecoderGateUpper
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATScalarDecoderGateUpper
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Realize the pole-free scalar quotient in the same shared constant-free circuit model, at b plus four gates per positive magnitude and six fixed gates. The upper bound does not use any integer-root conjecture. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATIntegerProductCircuit
import D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarTauBarrier

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarDecoderGateUpper
open Polynomial
open KleinOctantSATIntegerDecoderCircuit (Program Has)
open KleinOctantSATIntegerProductCircuit (term product)
open KleinOctantSATScalarIntegerRoots (liftQ)
open KleinOctantSATScalarIntervalProducts (nodes base numerator denominator)
open KleinOctantSATScalarTauBarrier (Decoder)
set_option autoImplicit false

noncomputable def center (t : ℤ) : ℤ[X] := X-C (1+t)

private theorem map_product (t slope : ℤ) (n : ℕ) :
    liftQ (product (center t) (C slope) n)=nodes n t slope := by
  induction n with
  | zero => simp [product,nodes,liftQ]
  | succ n ih =>
    change liftQ (product (center t) (C slope) n*term (center t) (C slope) (n+1))=_
    unfold liftQ; rw [Polynomial.map_mul]
    change liftQ (product (center t) (C slope) n)*_=_
    rw [ih]
    unfold nodes
    rw [Fin.prod_univ_castSucc]
    congr 1
    simp [term,center,base,KleinOctantSATScalarIntervalProducts.offset]
    ring

theorem upper (b : ℕ) :
    ∃ A : Program (b+4*(2^b-1)+6),Decoder b A := by
  let t := (2:ℤ)^b
  let n := (2:ℕ)^b-1
  let x := center t
  obtain ⟨T,_,ht⟩ := KleinOctantSATIntegerDecoderCircuit.power .start b
  obtain ⟨S,ks,diff⟩ := KleinOctantSATIntegerDecoderCircuit.append T .sub
    (KleinOctantSATIntegerDecoderCircuit.inputs T).2 (KleinOctantSATIntegerDecoderCircuit.inputs T).1
  obtain ⟨U,ku,shift⟩ := KleinOctantSATIntegerDecoderCircuit.append S .sub diff (ks _ ht)
  have hx : Has U x := by
    change Has U (X-1-C t) at shift
    simpa [x,center,sub_sub] using shift
  have ht' : Has U (C t) := ku _ (ks _ ht)
  obtain ⟨A,hp,hq⟩ := KleinOctantSATIntegerProductCircuit.readout U hx ht' n
  have size : b+4*(2^b-1)+6=(0+b+1+1)+4*n+4 := by dsimp [n]; omega
  rw [size]
  refine ⟨A,_,_,hp,hq,?_⟩
  have t_cast : (t:ℚ)=(2:ℚ)^b := by simp [t]
  have t_pos : 0<(2:ℕ)^b := by positivity
  have sep : KleinOctantSATScalarSignedInterval.Separated n (t:ℚ) := by
    have frac := (KleinOctantSATScalarSignedInterval.fraction n (2^b) 1 t_pos (by decide) (by simp)).mpr
      (Or.inl (show n<2^b by dsimp [n]; omega))
    simpa [t] using frac
  have pos : (0:ℚ)<t := by rw [t_cast]; positivity
  have good := KleinOctantSATScalarIntervalOptimal.reads sep pos.ne' (by linarith)
  change KleinOctantSATScalarSignedInterval.Reads n ((2:ℚ)^b) _ _
  rw [←t_cast]
  convert good using 1
  · simp only [Polynomial.map_mul,Polynomial.map_sub,liftQ] at *
    change _*(liftQ (product (center t) (C t) n)-liftQ (product (center t) (C 1) n))=_
    rw [map_product,map_product]
    simp [numerator,x,center,base]
  · simp only [Polynomial.map_add,Polynomial.map_mul,liftQ] at *
    change liftQ (product (center t) (C t) n)+_*liftQ (product (center t) (C 1) n)=_
    rw [map_product,map_product]
    simp [denominator]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarDecoderGateUpper

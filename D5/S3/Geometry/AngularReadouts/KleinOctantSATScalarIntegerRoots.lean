/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATScalarIntegerRoots
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATScalarIntegerRoots
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Produce at least 2^b distinct integer roots of the circuit residual and certify its nonvanishing at the immediately following integer. The proof uses correctness only on the promised signed one-cell file answers. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATIntegerDecoderCircuit

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarIntegerRoots
open Polynomial Finset
open KleinOctantSATScalarSignedInterval (Reads answer neg_query)
open KleinOctantSATIntegerDecoderCircuit (residual)
set_option autoImplicit false

noncomputable abbrev liftQ (p : ℤ[X]) := p.map (Int.castRingHom ℚ)
def Correct (b : ℕ) (p q : ℤ[X]) :=
  Reads (2^b-1) ((2:ℚ)^b) (liftQ p) (liftQ q)
def first (b : ℕ) : ℤ := 1+2^b

theorem map_residual (b : ℕ) (p q : ℤ[X]) :
    liftQ (residual b p q)=KleinOctantSATScalarIntervalLower.residual (2^b) (liftQ p) (liftQ q) := by
  simp [liftQ,KleinOctantSATIntegerDecoderCircuit.residual,KleinOctantSATScalarIntervalLower.residual,sub_sub]
  left; congr 1

private theorem cast_eval (p : ℤ[X]) (a : ℤ) : ((p.eval a : ℤ):ℚ)=(liftQ p).eval (a:ℚ) := by
  exact (eval_map_apply (p:=p) (Int.castRingHom ℚ) a).symm

theorem interval {b : ℕ} {p q : ℤ[X]} (valid : Correct b p q) {i : ℕ} (hi : i<2^b) :
    (residual b p q).eval (first b+i)=0 := by
  apply (Int.cast_injective (α:=ℚ))
  rw [cast_eval,map_residual]
  push_cast [first]
  exact KleinOctantSATScalarIntervalLower.at_positive valid (by omega : i≤2^b-1)

theorem next {b : ℕ} (hb : 0<b) {p q : ℤ[X]} (valid : Correct b p q) :
    (residual b p q).eval (first b+2^b)≠0 := by
  let t : ℚ := 2^b
  have tp : 0<t := by dsimp [t]; positivity
  have width : 1<(2:ℕ)^b := one_lt_pow₀ (by decide) hb.ne'
  have hit := valid (-1) (by norm_num; omega)
  have neg : answer t (-1)=1+t+t := by simpa using neg_query t 1
  change (liftQ q).eval (answer t (-1))≠0 ∧ (liftQ p).eval (answer t (-1))/(liftQ q).eval (answer t (-1))= -1 at hit
  rw [neg] at hit
  intro h
  have val := congrArg (Int.cast : ℤ → ℚ) h
  rw [cast_eval,map_residual] at val
  push_cast [first] at val
  change (KleinOctantSATScalarIntervalLower.residual t (liftQ p) (liftQ q)).eval (1+t+t)=0 at val
  simp only [KleinOctantSATScalarIntervalLower.residual,eval_sub,eval_mul,eval_X,eval_C,add_sub_cancel_left] at val
  have clash := mul_right_cancel₀ hit.1 ((sub_eq_zero.mp val).symm.trans ((div_eq_iff hit.1).mp hit.2))
  linarith

theorem nonzero {b : ℕ} (hb : 0<b) {p q : ℤ[X]} (valid : Correct b p q) : residual b p q≠0 := by
  intro h; exact next hb valid (by simp [h])

theorem count {b : ℕ} (hb : 0<b) {p q : ℤ[X]} (valid : Correct b p q) :
    2^b≤(residual b p q).roots.toFinset.card := by
  let points := (range (2^b)).image (fun i : ℕ => first b+(i:ℤ))
  have size : points.card=2^b := by
    have inj : Function.Injective (fun i : ℕ => first b+(i:ℤ)) := by
      intro i j eq; exact_mod_cast add_left_cancel eq
    simp [points,card_image_of_injective _ inj]
  rw [←size]
  apply card_le_card
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact Multiset.mem_toFinset.mpr ((mem_roots (nonzero hb valid)).mpr (interval valid (mem_range.mp hi)))

end D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarIntegerRoots

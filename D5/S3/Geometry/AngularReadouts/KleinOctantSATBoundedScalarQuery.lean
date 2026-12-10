/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBoundedScalarQuery
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBoundedScalarQuery
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Determine the exact number of scalar queries on rational boards of prescribed total precision. One binary node and a matrix-independent decoder suffice above the zero-query threshold. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATIntegralBoardCurve
import D5.S3.Geometry.AngularReadouts.KleinOctantSATConvergentReadout
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPermanentBitThreshold
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveTranscript

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBoundedScalarQuery
open KleinOctantSATTwoClauseFixedNodes (fileValue)
open KleinOctantSATAdaptiveTranscript (Strategy result)
open KleinOctantSATTwoClauseResidueBounds (exponent radius)
open KleinOctantSATRationalBoardClearing (inputBits denominator cleared)
open KleinOctantSATIntegralBoardCurve (integralCurve)
set_option autoImplicit false
variable {k b : ℕ}

def nodeExponent (k b : ℕ) := 1+b+exponent k b
def node (k b : ℕ) : ℕ := 2^nodeExponent k b
def read (k b : ℕ) := KleinOctantSATConvergentReadout.decode (2^b) (radius k b)

theorem node_bits (k b : ℕ) : (node k b).size=nodeExponent k b+1 := Nat.size_pow

private theorem modulus (k b : ℕ) :
    node k b+1=KleinOctantSATBoundedRationalReadout.scale (2^b) (radius k b) := by
  simp only [node,nodeExponent,pow_add,pow_one,KleinOctantSATBoundedRationalReadout.scale,radius]

private theorem sample (A : Matrix (Fin k) (Fin k) ℚ) :
    (((integralCurve A).eval (node k b : ℤ) : ℤ) : ℚ)=
       (denominator A : ℚ)*fileValue A (node k b : ℚ) := by
  simpa only [fileValue,KleinOctantSATTwoClauseNonnegativeQueries.sample,Option.getD_some,Int.cast_natCast]
    using KleinOctantSATIntegralBoardCurve.evaluate A (node k b)

theorem answer_representation (A : Matrix (Fin k) (Fin k) ℚ) (hb : inputBits A≤b) :
    ∃ (z : ℤ) (d : ℕ), 0<d ∧ d≤2^b ∧ z.natAbs≤radius k (b+nodeExponent k b) ∧
      fileValue A (node k b : ℚ)=(z : ℚ)/d := by
  have hd := KleinOctantSATRationalBoardClearing.denominator_pos A
  refine ⟨_,denominator A,hd,(KleinOctantSATRationalBoardClearing.denominator_bound A).trans
    (Nat.pow_le_pow_right (by decide) hb),KleinOctantSATIntegralBoardCurve.sample_bound A hb (le_refl (node k b)),?_⟩
  apply (eq_div_iff (by exact_mod_cast hd.ne')).mpr
  rw [mul_comm]
  exact (sample A).symm

theorem read_sample (A : Matrix (Fin k) (Fin k) ℚ) (hb : inputBits A≤b) :
    read k b (fileValue A (node k b : ℚ))=A.permanent := by
  let d := denominator A
  let z := (cleared A).permanent
  have hd := KleinOctantSATRationalBoardClearing.denominator_pos A
  have hdD := (KleinOctantSATRationalBoardClearing.denominator_bound A).trans
    (Nat.pow_le_pow_right (by decide) hb)
  obtain ⟨u,hu⟩ := KleinOctantSATIntegralBoardCurve.difference A (node k b)
  have he : (integralCurve A).eval (node k b : ℤ)=
      ((node k b+1 : ℕ) : ℤ)*u+z := by push_cast; dsimp [z]; omega
  have he' := congrArg (Int.cast : ℤ → ℚ) he
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,sample,modulus] at he'
  apply (KleinOctantSATConvergentReadout.recover hd hdD
    (KleinOctantSATIntegralBoardCurve.signed_bound A hb) he').trans
  apply (div_eq_iff (by exact_mod_cast hd.ne')).mpr
  exact KleinOctantSATRationalBoardClearing.permanent A

def Correct (k b : ℕ) {r : ℕ} (s : Strategy r) := ∀ A : Matrix (Fin k) (Fin k) ℚ,
  inputBits A≤b → result s (fileValue A)=A.permanent

def queries (k b : ℕ) := if k=0 ∨ b<k*k+k then 0 else 1

theorem exact_complexity (k b : ℕ) :
    (∃ s : Strategy (queries k b),Correct k b s) ∧
      ∀ r (s : Strategy r),Correct k b s → queries k b≤r := by
  by_cases small : k=0 ∨ b<k*k+k
  · rw [show queries k b=0 from ite_eq_left small]
    refine ⟨?_,fun _ _ _ => Nat.zero_le _⟩
    rcases small with rfl | low
    · exact ⟨.done 1,fun A _ => by simp [result,Matrix.permanent]⟩
    · refine ⟨.done 0,fun A hb => Eq.symm (by_contradiction (fun h => ?_))⟩
      have := KleinOctantSATPermanentBitThreshold.nonzero_cost A h
      omega
  · rw [show queries k b=1 from ite_eq_right small]
    push Not at small
    let oneQuery : Strategy 1 := .ask (node k b) (Nat.cast_nonneg _) (fun y => .done (read k b y))
    refine ⟨⟨oneQuery,?_⟩,?_⟩
    · intro A hb
      simp only [oneQuery,result]
      exact read_sample A hb
    intro r s h
    by_contra! low
    have : r=0 := by omega
    subst r
    cases s with
    | done y =>
      have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero small.1)
      have zero := h 0 (by rw [KleinOctantSATPermanentBitThreshold.zero_bits]; omega)
      have one := h 1 (by rw [KleinOctantSATPermanentBitThreshold.identity_bits]; exact small.2)
      simp only [result,Matrix.permanent_zero,Matrix.permanent_one] at zero one
      linarith

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBoundedScalarQuery

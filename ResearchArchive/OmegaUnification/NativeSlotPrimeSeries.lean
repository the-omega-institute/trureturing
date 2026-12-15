import D5.S3.Weil.Mertens.IntegratedExplicit.WholeFormula
import D5.S3.Weil.ZetaBridge.RhLocatesZeroData
namespace NativeSlotPrimeSeries
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open D5.S3.Weil.ZetaBridge.RhLocatesZeroData
open D5.S3.Arith.Robin.CompleteMertensPeak (U)
open D5.S3.Weil.Mertens.IntegratedExplicit
open Real
noncomputable section

def prime (y : ℝ) := exp (-y/2)*(U (exp y) - log (2*π) + trivialT y)
def mode (y : ℝ) (k : ℕ) := cos (y*(actualZero k).im)/((actualZero k).im^2+1/4)

theorem term (rh : RiemannHypothesis) (k : ℕ) (y : ℝ) :
    exp (-y/2) * (actualCoeff k * Complex.exp (y * actualZero k)).re = mode y k := by
  have h : (actualZero k).re = 1 / 2 := by
    simpa only [actualZero, D5.S3.Weil.Convention.criticalAbscissa] using
      zeroData_zero_on_critical_line_of_rh rh actualData (actualOccurrenceEquiv k).1
  have j : actualZero k * (1-actualZero k) = (((actualZero k).im^2+1/4 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,h] <;> ring
  rw [actualCoeff,j,← Complex.ofReal_one,← Complex.ofReal_div]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.exp_re,Complex.mul_im,h,add_zero,mode]
  rw [show y*(1/2 : ℝ) = y/2 by ring,neg_div,Real.exp_neg]
  field_simp

theorem series (rh : RiemannHypothesis) (y : ℝ) (hy : 0 < y) :
    HasSum (mode y) (prime y) := by
  have l := (actualH_summable y).hasSum
  change HasSum _ (actualH y) at l
  rw [actual_integrated_explicit_formula hy] at l
  convert ((Complex.hasSum_re l).mul_left (exp (-y/2))) using 1
  funext k
  exact (term rh k y).symm
  rfl

#print axioms term
#print axioms series
end
end NativeSlotPrimeSeries

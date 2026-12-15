import NativeSlotCurvature
namespace NativeSlotTailBend
open Real NativeSlotFinitePrime NativeSlotCurvature
open D5.S3.Weil.Mertens.IntegratedExplicit
noncomputable section

def rate (n : ℕ) : ℝ := 2*((n:ℝ)+1)+1/2
def term (n : ℕ) (x : ℝ) := trivialCoeff n * exp (-(rate n)*x)
def tail (x : ℝ) := exp (-x/2)*correction (exp (-x)) - term 0 x

theorem series (x : ℝ) (p : 0 < x) :
    HasSum (fun n : ℕ => term (n+1) x) (tail x) := by
  have a : HasSum (fun n => term n x) (exp (-x/2)*correction (exp (-x))) := by
    rw [← NativeSlotFinitePrime.closed x p]
    have b := (trivialT_summable p.le).hasSum.mul_left (exp (-x/2))
    unfold trivialT
    convert b using 1
    funext n
    unfold term rate
    rw [show -(2*((n:ℝ)+1)+1/2)*x = -x/2 + -(2*((n:ℝ)+1))*x by ring,exp_add]
    ring
  simpa [tail] using (hasSum_nat_add_iff' 1).mpr a

def diff (f : ℝ → ℝ) (t x : ℝ) := f (x+t)-2*f x+f (x-t)

theorem factor (n : ℕ) (t x : ℝ) :
    diff (term n) t x = trivialCoeff n * exp (-(rate n)*(x+t)) * (exp (rate n*t)-1)^2 := by
  unfold diff term
  rw [show -(rate n)*(x-t) = -(rate n)*(x+t) + (rate n*t + rate n*t) by ring,
    show -(rate n)*x = -(rate n)*(x+t) + rate n*t by ring]
  simp only [exp_add]
  ring

theorem tail_le (a b t : ℝ) (p : 0 < a-t) (q : a < b) (pt : 0 < t) :
    diff tail t b ≤ diff tail t a := by
  have sums (x : ℝ) (h : 0 < x-t) :
      HasSum (fun n => diff (term (n+1)) t x) (diff tail t x) :=
    ((series (x+t) (by linarith)).sub ((series x (by linarith)).mul_left 2)).add
      (series (x-t) h)
  apply hasSum_le _ (sums b (by linarith)) (sums a p)
  intro n
  rw [factor,factor]
  have r : 0 < rate (n+1) := by unfold rate; positivity
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (trivialCoeff_nonneg _)
  exact exp_le_exp.mpr (by nlinarith)

#print axioms tail_le
end
end NativeSlotTailBend

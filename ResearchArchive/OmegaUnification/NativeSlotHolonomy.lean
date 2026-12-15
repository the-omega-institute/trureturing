import NativeSlotRayLoss
namespace NativeSlotHolonomy
open NativeSlotPath NativeSlotSymmetry NativeSlotLocalGap NativeSlotRayLoss Filter
open scoped Topology
noncomputable section

def changeLift (x : ℕ → H) (s : ℕ → ℝ) (k : ℕ) := dil (s k) (x k)
def loopGain (x : ℕ → H) (n : ℕ) := gain x n * dot (x 0) (x n)

theorem scaleDot (a b : H) (s t : ℝ) :
    dot (dil s a) (dil t b) = s*t*dot a b := by
  unfold dil dot
  ring

theorem openGain (x : ℕ → H) (s : ℕ → ℝ) (h : ∀ k, s k*s k = 1) (n : ℕ) :
    gain (changeLift x s) n = s 0*s n*gain x n := by
  induction n with
  | zero => simp [gain,h]
  | succ n ih =>
    unfold gain at *
    rw [Finset.prod_range_succ,Finset.prod_range_succ,ih]
    simp only [changeLift,scaleDot]
    rw [show ∀ a b c d e : ℝ, a*b*c*(d*b*e) = a*d*(c*e)*(b*b) by intros; ring,h,mul_one]

theorem invariant (x : ℕ → H) (s : ℕ → ℝ) (h : ∀ k, s k*s k = 1) (n : ℕ) :
    loopGain (changeLift x s) n = loopGain x n := by
  unfold loopGain
  rw [openGain x s h]
  simp only [changeLift,scaleDot]
  rw [show ∀ a b c d : ℝ, a*b*c*(a*b*d) = (a*a)*(b*b)*(c*d) by intros; ring,h,h,one_mul,one_mul]


open NativeSlotCrossFrame

theorem returnRead (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1)
    (z : H) (n : ℕ) (i j : Fin 8) :
    applyP (x 0) (path x z n) i j = loopGain x n * NativeSlotFrame.read (x 0) z i j := by
  have t := transfer (x 0) (x n) z (by rw [h]; norm_num) i j
  rw [h,div_one] at t
  rw [loopGain,mul_assoc,← t]
  unfold applyP
  simp only [Finset.mul_sum,exactPath x h]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

#print axioms invariant
#print axioms returnRead
end
end NativeSlotHolonomy

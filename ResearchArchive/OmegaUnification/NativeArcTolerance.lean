import NativeRotorTolerance
namespace NativeArcTolerance
open NativeRotorTolerance NativePrimeReach NativePrimeDelay NativeWords Real
noncomputable section

def scale (i j : ℕ) := |squareError i ^ 2 - squareError j ^ 2|

theorem estimate (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    scale i j / 16384 ≤ |D i - D j| ∧
    |D i - D j| ≤ (π/256)^2 * scale i j := by
  let x := squareError i
  let y := squareError j
  have a : |x| < 8 := arc i hi
  have b : |y| < 8 := arc j hj
  rw [abs_lt] at a b
  have l := NativeHopfRaw.bounds (x-y)
  have r := NativeHopfRaw.bounds (x+y)
  rw [circular_small _ (by rw [abs_le]; constructor <;> linarith)] at l r
  have e : D i - D j = sin (π*(x-y)/256) * sin (π*(x+y)/256) := by
    change sin (π*x/256)^2 - sin (π*y/256)^2 = _
    rw [mul_sub,mul_add,sub_div,add_div,sin_sub,sin_add]
    linear_combination sin (π*y/256)^2 * sin_sq_add_cos_sq (π*x/256) -
      sin (π*x/256)^2 * sin_sq_add_cos_sq (π*y/256)
  have h : scale i j = |x-y| * |x+y| := by
    rw [← abs_mul,show (x-y)*(x+y) = x^2-y^2 by ring]; rfl
  rw [e,abs_mul,h]
  constructor
  · convert mul_le_mul l.1 r.1 (by positivity) (abs_nonneg _) using 1
    ring
  · convert mul_le_mul l.2 r.2 (abs_nonneg _) (by positivity) using 1
    ring

def radius (s t : Setup) (r i j : ℕ) := sep s t r i j / 2
def spanSq (r i j : ℕ) := max (scale i j) (scale (i+r) (j+r))

theorem tolerance (s t : Setup) (r i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    spanSq r i j / 16384 ≤ radius s t r i j ∧
    radius s t r i j ≤ 2*(π/256)^2 * spanSq r i j := by
  obtain ⟨a,b⟩ := estimate i j hi hj
  obtain ⟨c,d⟩ := estimate (i+r) (j+r) (by omega) (by omega)
  obtain ⟨l,u⟩ := transfer s t r i j
  unfold NativePrimeTolerance.gap at l u
  unfold spanSq radius
  constructor
  · rcases le_total (scale i j) (scale (i+r) (j+r)) with h|h
    · rw [max_eq_right h]
      linarith [le_max_right |D i-D j| |D (i+r)-D (j+r)|]
    · rw [max_eq_left h]
      linarith [le_max_left |D i-D j| |D (i+r)-D (j+r)|]
  · have z := max_le_max b d
    rw [← mul_max_of_nonneg _ _ (by positivity : 0 ≤ (π/256)^2)] at z
    linarith

theorem decision (s t : Setup) (r i j : ℕ) (hi : 0 < i) (hj : 0 < j) (ε : ℝ) :
    (ε < spanSq r i j / 16384 → ¬ ambiguous s t r i j ε) ∧
    (2*(π/256)^2 * spanSq r i j ≤ ε → ambiguous s t r i j ε) := by
  obtain ⟨a,b⟩ := tolerance s t r i j hi hj
  unfold radius at a b
  rw [four]
  constructor <;> intro e <;> linarith

#print axioms decision
#print axioms estimate
#print axioms tolerance
end
end NativeArcTolerance

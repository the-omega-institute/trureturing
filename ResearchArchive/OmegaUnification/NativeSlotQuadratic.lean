import NativeSlotLag
namespace NativeSlotQuadratic
open Real NativeSlotLag NativeSlotSpectralOrbit NativeSlotCosine
noncomputable section

def square (j : ℕ) : ℝ := (j:ℝ)^2
def adjusted (z g : ℝ) (F : ℕ → ℝ) (j : ℕ) := F j + 2*z*g*square j

theorem sixth : row 6 square = 6 := by
  norm_num [row,square,ev,cos2]

theorem changeWeight (z g : ℝ) (hz : 0 < z) (F : ℕ → ℝ) (k : ℤ) :
    weight z (adjusted z g F) k = weight z F k + g*(row k square/6) := by
  unfold weight adjusted row
  field_simp
  ring

theorem cancel (z g : ℝ) (hz : 0 < z) (F : ℕ → ℝ) (h : weight z F 6 = -g) :
    weight z (adjusted z g F) 6 = 0 := by
  rw [changeWeight _ _ hz,h,sixth]
  ring

theorem restore (z g v m R J : ℝ) (hz : 0 < z) (F : ℕ → ℝ) (j h : ℕ)
    (hp : m*R = m*J - 2*g*(square j-h)*v^h) :
    adjusted z g F j/z*v^h - m*J + m*R - 2*g*h*v^h = F j/z*v^h := by
  rw [hp]
  unfold adjusted
  field_simp
  ring

theorem bound (k : ℤ) (l : 0 ≤ k) (u : k ≤ 11) :
    |row k square/6| ≤ 25 := by
  have a := Real.sqrt_nonneg 3
  have b : √3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  interval_cases k <;> norm_num [row,square,ev,cos2,abs_le] <;>
    constructor <;> linarith

theorem keep (z g : ℝ) (hz : 0 < z) (F : ℕ → ℝ) (k : ℤ)
    (l : 0 ≤ k) (u : k ≤ 11) (hg : 0 ≤ g) (hw : 50*g ≤ weight z F k) :
    weight z F k/2 ≤ weight z (adjusted z g F) k := by
  rw [changeWeight _ _ hz]
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp (bound k l u)).1 hg]

#print axioms bound
#print axioms keep
#print axioms sixth
#print axioms changeWeight
#print axioms cancel
#print axioms restore
end
end NativeSlotQuadratic

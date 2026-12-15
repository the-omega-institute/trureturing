import NativeHopfHex
import NativePrimeLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace NativeHopfRaw
open NativeWords NativeHopfHex NativeHopfFrame NativeHopfStability NativeHopfTime
open NativeHopfRigidity Quaternion Filter Real
local notation "Q" => Quaternion ℝ
noncomputable section

def axisI : Q := ⟨0,1,0,0⟩
def rot (x : ℝ) : Q := ⟨cos (π*x/256),sin (π*x/256),0,0⟩

theorem compose_raw (x y : ℝ) : rot (x+y) = rot x * rot y := by
  have e : π*(x+y)/256 = π*x/256+π*y/256 := by ring
  ext <;> simp [rot,e,cos_add,sin_add] <;> ring

theorem normalized (x : ℝ) : normSq (rot x) = 1 := by
  simp [normSq_def',rot,cos_sq_add_sin_sq]

theorem blind (x : ℝ) : H 1 axisI = H (rot x) axisI := by
  apply (single (map_one _) (normalized x)).mpr
  ext <;> simp [axisI,rot]

def second (g : Fin 64) (x : ℝ) :=
  loss (spin (g.val/8)*1*star (spin (g.val%8)))
    (spin (g.val/8)*rot x*star (spin (g.val%8))) axisI

theorem exact_loss (g : Fin 64) (x : ℝ) :
    second g x = 4*sin (π*x/256)^2 := by
  let r := star (spin (g.val%8))
  have hn : dot axisI axisI = 1 := by norm_num [axisI,dot]
  have hr : normSq r = 1 := by unfold r; rw [normSq_star,unit]
  have hd : dot axisI (H r axisI) = 0 := by
    unfold r
    rw [formula]
    simp [response,axisI]
  have hi : (H r axisI).imI = 0 := by simpa [dot,axisI] using hd
  rw [second,transport (unit _),loss_eq (map_one _) (normalized x) (direction hr rfl hn)]
  have he : dot (rot x) (H r axisI) = 0 := by simp [dot,rot,hi]
  rw [drift,star_one,one_mul,he]
  simp only [rot]
  linarith [sin_sq_add_cos_sq (π*x/256)]

theorem bounds (x : ℝ) :
    circular x / 128 ≤ |sin (π*x/256)| ∧ |sin (π*x/256)| ≤ π/256*circular x := by
  let m := -⌊x/256+1/2⌋
  let y := x+256*(m:ℝ)
  have h : |y| ≤ 128 := by
    unfold y m
    rw [abs_le,Int.cast_neg]
    constructor <;> linarith [Int.floor_le (x/256+1/2), Int.lt_floor_add_one (x/256+1/2)]
  have e : |sin (π*y/256)| = |sin (π*x/256)| := by
    rw [show π*y/256 = π*x/256 + (m:ℝ)*π by unfold y; ring, sin_add_int_mul_pi,
      abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
  rw [← e,← circular_shift x m,circular_small _ h]
  change |y|/128 ≤ _ ∧ _ ≤ π/256*|y|
  have a : |π*y/256| = π/256*|y| := by
    rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<256)]
    ring
  refine ⟨?_,abs_sin_le_abs.trans a.le⟩
  have b := Real.mul_le_sin (abs_nonneg (π*y/256))
    (by rw [a]; linarith [mul_le_mul_of_nonneg_left h pi_pos.le])
  rw [a, show 2/π*(π/256*|y|) = |y|/128 by field_simp; ring, ← a] at b
  rcases le_total 0 (π*y/256) with hp|hp
  · rw [abs_of_nonneg hp] at b
    exact b.trans (le_abs_self _)
  · rw [abs_of_nonpos hp,sin_neg] at b
    exact b.trans (neg_le_abs _)

def signal (S : Finset ℕ) (k : ℕ → ℤ) (n : ℕ) :=
  threeScale (fun j => observed S blockBase j+256*(k j:ℝ)) n

theorem distance (g : Fin 64) (x : ℝ) :
    √(second g x) = 2*|sin (π*x/256)| := by
  rw [exact_loss, Real.sqrt_mul (by norm_num),Real.sqrt_sq_eq_abs]
  norm_num

theorem raw_iff_rh (S : Finset ℕ) (k : ℕ → ℤ) (g : ℕ → Fin 64) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      √(second (g n) (signal S k n)) ≤ C*windowRate n) ↔ RiemannHypothesis := by
  rw [← readout_iff_rh S k]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨64*C,by positivity,?_⟩
    filter_upwards [h] with n hn
    rw [distance] at hn
    change circular (signal S k n) ≤ _
    linarith [(bounds (signal S k n)).1]
  · rintro ⟨C,hC,h⟩
    refine ⟨π/128*C,by positivity,?_⟩
    filter_upwards [h] with n hn
    rw [distance]
    change circular (signal S k n) ≤ C*windowRate n at hn
    linarith [(bounds (signal S k n)).2,mul_le_mul_of_nonneg_left hn pi_pos.le]

#print axioms compose_raw
#print axioms normalized
#print axioms blind
#print axioms exact_loss
#print axioms bounds
#print axioms raw_iff_rh
end
end NativeHopfRaw

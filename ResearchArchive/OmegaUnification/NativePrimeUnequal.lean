import NativePrimeOrderNoise
namespace NativePrimeUnequal
open NativePrimeOrderNoise NativePrimeSigned NativePrimeSignedOrder NativeHopfOrderPeak
open NativeHopfRigidity NativeHopfStability Quaternion Real
local notation "Q" => Quaternion ℝ
noncomputable section

def feasible (x y ε : ℝ) := ∃ p : Q, normSq p = 1 ∧ ∀ i,
  |obs (rotor x y) i-obs p i| ≤ ε ∧ |obs (rev x y) i-obs p i| ≤ ε

theorem move (a u v w r : ℝ) (h : |u|+|v| ≤ a) (d : |a-r| ≤ |w|)
    (i : Fin 5) :
    |obs ⟨a,u,v,w⟩ i-obs ⟨r,u,v,0⟩ i| ≤ 2*a*|w| := by
  have p := (abs_nonneg u).trans ((le_add_of_nonneg_right (abs_nonneg v)).trans h)
  have m := mul_le_mul_of_nonneg_right h (abs_nonneg w)
  have b (s : ℝ) : |s*(a-r)| ≤ |s| * |w| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left d (abs_nonneg _)
  have e (s : ℝ) := abs_le.mp (le_of_eq (abs_mul s w))
  have j := abs_le.mp (b u)
  have k := abs_le.mp (b v)
  have z := abs_le.mp (le_of_eq (abs_mul a w))
  rw [abs_of_nonneg p] at z
  have l := e u
  have n := e v
  fin_cases i <;> simp [obs,tag,leftRead,rightRead,H,axis,abs_le] <;>
    constructor <;> linarith

theorem small (x : ℝ) (h : |x| ≤ 1/4) : 2*|sin x| ≤ cos x := by
  have b : |sin x| ≤ 1/4 := abs_sin_le_abs.trans h
  have p : 0 ≤ cos x := cos_nonneg_of_mem_Icc (by
    obtain ⟨u,v⟩ := abs_le.mp h
    constructor <;> linarith [pi_gt_three])
  have d := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at d
  nlinarith [sin_sq_add_cos_sq x]

theorem sharpImage (x y ε : ℝ) (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4) :
    feasible x y ε ↔ |signed x*signed y| ≤ 2*ε := by
  constructor
  · rintro ⟨p,_,h⟩
    exact (sharp x y ε (by linarith) (by linarith)).mp ⟨obs p,h⟩
  intro he
  let a := cos x*cos y
  let u := sin x*cos y
  let v := cos x*sin y
  let w := sin x*sin y
  let r := √(a^2+w^2)
  have sx := small x hx
  have sy := small y hy
  have px : 0 ≤ cos x := by linarith [abs_nonneg (sin x)]
  have py : 0 ≤ cos y := by linarith [abs_nonneg (sin y)]
  have pa : 0 ≤ a := mul_nonneg px py
  have h : |u|+|v| ≤ a := by
    unfold u v a
    rw [abs_mul,abs_mul,abs_of_nonneg px,abs_of_nonneg py]
    linarith [mul_le_mul_of_nonneg_right sx py,mul_le_mul_of_nonneg_left sy px]
  have pr : 0 ≤ r := sqrt_nonneg _
  have e : r^2 = a^2+w^2 := sq_sqrt (by positivity)
  have d : |a-r| ≤ |w| := by
    rw [abs_le]
    constructor <;> nlinarith [sq_abs w,abs_nonneg w,mul_nonneg pa (abs_nonneg w),sq_nonneg w]
  have z : 2*a*|w| ≤ ε := by
    rw [formula,formula,sin_two_mul,sin_two_mul,
      show 2*sin x*cos x*(2*sin y*cos y) = 4*a*w by unfold a w; ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*a)] at he
    linarith
  have f : rotor x y = (⟨a,u,v,w⟩ : Q) := by
    ext <;> simp [rotor,X,Y,a,u,v,w]
  have g : rev x y = (⟨a,u,v,-w⟩ : Q) := by
    ext <;> simp [rev,X,Y,a,u,v,w] <;> ring
  refine ⟨⟨r,u,v,0⟩,?_,?_⟩
  · have n : a^2+u^2+v^2+w^2 = 1 := by
      unfold a u v w
      linear_combination (cos y^2+sin y^2)*cos_sq_add_sin_sq x + cos_sq_add_sin_sq y
    simp [normSq_def']
    linarith
  intro i
  rw [f,g]
  constructor
  · exact (move a u v w r h d i).trans z
  · have m := move a u v (-w) r h (by rwa [abs_neg]) i
    rw [abs_neg] at m
    exact m.trans z

#print axioms move
#print axioms sharpImage
end
end NativePrimeUnequal

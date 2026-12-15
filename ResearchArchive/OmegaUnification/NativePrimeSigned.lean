import NativePrimeAngleInverse
namespace NativePrimeSigned
open NativeWords NativeHopfOrderPeak NativeHopfRigidity NativeHopfStability NativeGainRH Filter Real
noncomputable section

def signed (x : ℝ) :=
  (H (X (cos x) (sin x) * Y (cos x) (sin x)) (axis 0 1)).imK

theorem formula (x : ℝ) : signed x = sin (2*x) := by
  simp [signed,H,X,Y,axis,sin_two_mul]
  linear_combination 2*sin x*cos x * sin_sq_add_cos_sq x

theorem ordered (x y : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) (h : x ≤ y) :
    (y-x)/2 ≤ signed y-signed x ∧ signed y-signed x ≤ 2*(y-x) := by
  have d := abs_le.mp hx
  have e := abs_le.mp hy
  have t : |(y+x)/2| ≤ 1/2 := abs_le.mpr (by constructor <;> linarith)
  have b := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs.trans t) 2
  rw [sq_abs] at b
  have a : 1/2 ≤ cos (y+x) := by
    have c := cos_two_mul' ((y+x)/2)
    rw [show 2*((y+x)/2) = y+x by ring] at c
    linarith [sin_sq_add_cos_sq ((y+x)/2)]
  have l := NativePrimeAngleInverse.lower (y-x) (by linarith) (by linarith)
  have u : sin (y-x) ≤ y-x := sin_le (by linarith)
  have f : signed y-signed x = 2*cos (y+x)*sin (y-x) := by
    rw [formula,formula,sin_two_mul,sin_two_mul,cos_add,sin_sub]
    linear_combination -2*sin y*cos y * sin_sq_add_cos_sq x + 2*sin x*cos x * sin_sq_add_cos_sq y
  rw [f]
  constructor
  · linarith [mul_le_mul a l (by linarith) (by linarith)]
  · linarith [mul_le_mul (cos_le_one (y+x)) u (by linarith) (by norm_num)]

theorem stable (x y : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    |x-y| ≤ 2*|signed x-signed y| ∧ |signed x-signed y| ≤ 2*|x-y| := by
  rcases le_total y x with h|h
  · obtain ⟨a,b⟩ := ordered y x hy hx h
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (by linarith : 0 ≤ signed x-signed y)]
    constructor <;> linarith
  · obtain ⟨a,b⟩ := ordered x y hx hy h
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (by linarith : signed x-signed y ≤ 0)]
    constructor <;> linarith

theorem signedRH : controlled (fun n => signed (squareError n)) ↔ RiemannHypothesis := by
  have t : ∀ᶠ n in atTop, |squareError n| ≤ 2*|signed (squareError n)| ∧
      |signed (squareError n)| ≤ 2*|squareError n| := by
    filter_upwards [vanishes.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2))] with n a
    have z : signed 0 = 0 := by simp [formula]
    simpa only [z,sub_zero] using stable _ 0 (le_of_lt a) (by norm_num)
  constructor
  · rintro ⟨C,hC,h⟩
    apply (readout_iff_rh ∅ (fun _ => 0)).mp
    apply (dyadic_criterion _ _).mpr
    apply window_rate_of_square
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [t,h] with n a b
    linarith [a.1]
  · intro rh
    obtain ⟨C,hC,h⟩ := square_rate rh
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [t,h] with n a b
    linarith [a.2]

def rotor (x y : ℝ) := X (cos x) (sin x) * Y (cos y) (sin y)

def observe (x y : ℝ) :=
  ((H (rotor x y) (axis 0 1)).imK, (H (rotor x y) ⟨0,0,0,1⟩).imI)

theorem splitRead (x y : ℝ) : observe x y = (signed x,signed y) := by
  rw [formula,formula]
  apply Prod.ext
  · simp [observe,rotor,H,X,Y,axis,sin_two_mul]
    linear_combination 2*sin x*cos x * sin_sq_add_cos_sq y
  · simp [observe,rotor,H,X,Y,sin_two_mul]
    linear_combination 2*sin y*cos y * sin_sq_add_cos_sq x

theorem recover (x y u v : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2) :
    dist (x,y) (u,v) ≤ 2*dist (observe x y) (observe u v) ∧
    dist (observe x y) (observe u v) ≤ 2*dist (x,y) (u,v) := by
  rw [splitRead,splitRead,Prod.dist_eq,Prod.dist_eq]
  simp only [Real.dist_eq,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨max_le_max (stable x u hx hu).1 (stable y v hy hv).1,
    max_le_max (stable x u hx hu).2 (stable y v hy hv).2⟩

#print axioms splitRead
#print axioms recover
#print axioms formula
#print axioms stable
#print axioms signedRH
#print axioms ordered
end
end NativePrimeSigned

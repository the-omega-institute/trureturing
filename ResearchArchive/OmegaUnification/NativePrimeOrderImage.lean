import NativePrimeOrderNoise
namespace NativePrimeOrderImage
open NativePrimeOrderNoise NativePrimeSigned NativePrimeSignedOrder NativePrimeEnvelope
open NativeHopfRigidity NativeHopfStability Quaternion Real
local notation "Q" => Quaternion ℝ
noncomputable section

def feasible (x ε : ℝ) := ∃ p : Q, normSq p = 1 ∧ ∀ i,
  |obs (rotor x x) i-obs p i| ≤ ε ∧ |obs (rev x x) i-obs p i| ≤ ε

def center (r u : ℝ) : Q := ⟨r,u,u,0⟩

theorem readCenter (r u : ℝ) :
    obs (center r u) = ![2*u^2,2*u*r,2*u*r,2*u*r,2*u*r] := by
  funext i
  fin_cases i <;> simp [obs,center,tag,leftRead,rightRead,H,axis] <;> ring

theorem estimate (x : ℝ) (hx : |x| ≤ 1/4) :
    ∃ r : ℝ, r^2 + 2*(signed x/2)^2 = 1 ∧
      |1-r| ≤ |signed x/2| ∧ |cos (2*x)-r| ≤ |signed x/2| := by
  let u := signed x/2
  have h : |u| ≤ 1/4 := by
    unfold u
    rw [formula,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have e : |sin (2*x)| ≤ |2*x| := abs_sin_le_abs
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at e
    linarith
  have a := abs_nonneg u
  have b : u^2 ≤ |u|/4 := by nlinarith [sq_abs u]
  have c : 0 ≤ cos (2*x) := cos_nonneg_of_mem_Icc (by
    obtain ⟨l,k⟩ := abs_le.mp hx
    constructor <;> linarith [pi_gt_three])
  have e : cos (2*x)^2 = 1-4*u^2 := by
    unfold u
    rw [formula]
    linarith [sin_sq_add_cos_sq (2*x)]
  let r := √(1-2*u^2)
  have hr : r^2 = 1-2*u^2 := sq_sqrt (by linarith)
  have rp : 0 ≤ r := sqrt_nonneg _
  have t : r ≤ 1 := by nlinarith [sq_nonneg u]
  have k : cos (2*x) ≤ r := by nlinarith [sq_nonneg u]
  have j : 1-cos (2*x) ≤ |u| := by nlinarith [cos_le_one (2*x)]
  refine ⟨r,?_,?_,?_⟩
  · change r^2+2*u^2 = 1
    linarith
  · change |1-r| ≤ |u|
    rw [abs_le]; constructor <;> linarith
  · change |cos (2*x)-r| ≤ |u|
    rw [abs_le]; constructor <;> linarith

theorem image (x ε : ℝ) (hx : |x| ≤ 1/4) :
    feasible x ε ↔ signed x ^ 2 / 2 ≤ ε := by
  constructor
  · rintro ⟨p,_,h⟩
    have b := (sharp x x ε (by linarith) (by linarith)).mp ⟨obs p,h⟩
    rw [← sq,abs_of_nonneg (sq_nonneg _)] at b
    linarith
  intro he
  obtain ⟨r,h,a,b⟩ := estimate x hx
  let u := signed x/2
  have bound (z : ℝ) (hz : |z-r| ≤ |u|) : |signed x*z-2*u*r| ≤ ε := by
    rw [show signed x*z-2*u*r = signed x*(z-r) by unfold u; ring,abs_mul]
    apply (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans
    unfold u
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),← mul_div_assoc,← sq,sq_abs]
    exact he
  have l := bound 1 a
  rw [mul_one] at l
  have m := bound _ b
  refine ⟨center r u,?_,?_⟩
  · simp [center,normSq_def',u]
    linarith
  intro i
  rw [readCenter]
  have f : leftRead (rotor x x) = (signed x,signed x) := splitRead x x
  unfold obs
  rw [NativePrimeSignedOrder.forward,backward,f,reverseRead,(cross x x).1,(cross x x).2]
  fin_cases i
  · change |0-2*u^2| ≤ ε ∧ |signed x*signed x-2*u^2| ≤ ε
    unfold u
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith [sq_nonneg (signed x)]
  · exact ⟨l,m⟩
  · exact ⟨l,m⟩
  · exact ⟨m,l⟩
  · exact ⟨m,l⟩

theorem forced (p : Q) (r u : ℝ) (hu : u ≠ 0) (hr : r ≠ 0)
    (h : obs p = obs (center r u)) : normSq p = r^2+2*u^2 := by
  rw [readCenter] at h
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  have d := congrFun h 3
  simp [obs,tag,leftRead,rightRead,H,axis] at a b c d
  have ri : p.re*p.imI = u*r := by linarith
  have jk : p.imJ*p.imK = 0 := by linarith
  have nr : p.re ≠ 0 := left_ne_zero_of_mul (ri.symm ▸ mul_ne_zero hu hr : p.re*p.imI ≠ 0)
  have k : p.imK = 0 := by
    rcases mul_eq_zero.mp jk with j|z
    · rw [j] at a c
      have l : p.re*p.imK = -u^2 := by linarith
      have m : p.imI*p.imK = u*r := by linarith
      have eq : p.imI*(p.re*p.imK) = p.re*(p.imI*p.imK) := by ring
      rw [l,m,← ri] at eq
      have z := mul_left_cancel₀ (right_ne_zero_of_mul (ri.symm ▸ mul_ne_zero hu hr : p.re*p.imI ≠ 0))
        (show p.imI * (-u^2) = p.imI * p.re^2 by linarith)
      nlinarith [sq_pos_of_ne_zero hu]
    · exact z
  rw [k] at a c
  have j : p.imJ = p.imI := mul_left_cancel₀ nr (by linarith)
  rw [j] at a
  have i : p.imI^2 = u^2 := by linarith
  have r2 : p.re^2 = r^2 := by
    have t := congrArg (fun z : ℝ => z^2) ri
    simp only [mul_pow,i] at t
    exact mul_left_cancel₀ (pow_ne_zero 2 hu) (by linarith)
  rw [normSq_def',k,j]
  linarith

open NativeWords NativeGainRH Filter

theorem imageRH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      feasible (squareError n) ((C*windowRate n)^2/2)) ↔ RiemannHypothesis := by
  have t : ∀ᶠ n in atTop, ∀ ε, feasible (squareError n) ε ↔
      overlap (squareError n) (squareError n) ε := by
    filter_upwards [vanishes.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/4))] with n h
    have b : |squareError n| ≤ 1/4 := le_of_lt h
    intro ε
    rw [image _ _ b,sharp _ _ _ (by linarith) (by linarith),← sq,abs_of_nonneg (sq_nonneg _)]
    constructor <;> intro z <;> linarith
  rw [← overlapRH]
  constructor <;> rintro ⟨C,hC,h⟩ <;> refine ⟨C,hC,?_⟩
  · filter_upwards [t,h] with n a b
    exact (a _).mp b
  · filter_upwards [t,h] with n a b
    exact (a _).mpr b

theorem offImage (x : ℝ) (hx : |x| ≤ 1/4) (hn : x ≠ 0) (p : Q)
    (h : ∀ i, obs p i = (obs (rotor x x) i + obs (rev x x) i)/2) :
    normSq p < 1 := by
  have nz := mt (NativePrimeSignedOrder.zero x (by linarith)).mp hn
  rw [formula,sin_two_mul] at nz
  have s : sin x ≠ 0 := by intro z; simp [z] at nz
  have c : cos x ≠ 0 := by intro z; simp [z] at nz
  have eq : obs p = obs (center (cos x^2) (sin x*cos x)) := by
    rw [readCenter]
    have f : leftRead (rotor x x) = (signed x,signed x) := splitRead x x
    funext i
    rw [h]
    unfold obs
    rw [NativePrimeSignedOrder.forward,backward,f,reverseRead,(cross x x).1,(cross x x).2]
    fin_cases i <;> simp [formula,sin_two_mul,cos_two_mul] <;> ring
  rw [forced p _ _ (mul_ne_zero s c) (pow_ne_zero 2 c) eq]
  have t := congrArg (fun z : ℝ => z^2) (sin_sq_add_cos_sq x)
  linarith [sq_pos_of_ne_zero (pow_ne_zero 2 s)]

#print axioms offImage
#print axioms imageRH
#print axioms image
end
end NativePrimeOrderImage

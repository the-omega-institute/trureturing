import NativeSlotSpeed
namespace NativeSlotChord
open Real Finset NativeSlotFirst NativeSlotSpeed
noncomputable section

def mass (x : ℝ) := 144*(sin x^2 + sin (2*x)^2/4 + sin (3*x)^2/9 +
  sin (4*x)^2/16 + sin (5*x)^2/25) + sin (6*x)^2

theorem gap (x : ℝ) : 21*sin (6*x)^2 ≤ mass x := by
  have h2 : sin (2*x) = 2*cos x*sin (1*x)-sin (0*x) := by
    rw [show (2:ℝ)*x = 1*x+x by ring, show (0:ℝ)*x = 1*x-x by ring,
      sin_add, sin_sub]
    ring
  have h3 : sin (3*x) = 2*cos x*sin (2*x)-sin (1*x) := by
    rw [show (3:ℝ)*x = 2*x+x by ring, show (1:ℝ)*x = 2*x-x by ring,
      sin_add, sin_sub]
    ring
  have h4 : sin (4*x) = 2*cos x*sin (3*x)-sin (2*x) := by
    rw [show (4:ℝ)*x = 3*x+x by ring, show (2:ℝ)*x = 3*x-x by ring,
      sin_add, sin_sub]
    ring
  have h5 : sin (5*x) = 2*cos x*sin (4*x)-sin (3*x) := by
    rw [show (5:ℝ)*x = 4*x+x by ring, show (3:ℝ)*x = 4*x-x by ring,
      sin_add, sin_sub]
    ring
  have h6 : sin (6*x) = 2*cos x*sin (5*x)-sin (4*x) := by
    rw [show (6:ℝ)*x = 5*x+x by ring, show (4:ℝ)*x = 5*x-x by ring,
      sin_add, sin_sub]
    ring
  let y := cos x ^ 2
  let z := 1-y
  have yp : 0 ≤ y := sq_nonneg _
  have zp : 0 ≤ z := by unfold z y; nlinarith [sin_sq_add_cos_sq x,sq_nonneg (sin x)]
  have e : 25*(mass x-21*sin (6*x)^2) =
      sin x^2 * (4144*z^5+3264*y*z^4+y^2*z*
        (90080*(y-z)^2 + 90880*z^2 + 59920*y^2)) := by
    unfold mass z y
    rw [h6,h5,h4,h3,h2,one_mul,zero_mul,sin_zero]
    ring
  have p : 0 ≤ 25*(mass x-21*sin (6*x)^2) := by rw [e]; positivity
  linarith

theorem distance (a h : ℝ) :
    ∑ k ∈ range 18, (signal (θ k+a+h)-signal (θ k+a-h))^2 = mass h := by
  have expansion (x : ℝ) : (signal (x+h)-signal (x-h))^2 =
      (1*(-4*sin h)*(-4*sin h))*(cos (1*x)*cos (1*x)) +
      (2*(-4*sin h)*(2*sin (2*h)))*(cos (1*x)*cos (2*x)) +
      (2*(-4*sin h)*(-4*sin (3*h)/3))*(cos (1*x)*cos (3*x)) +
      (2*(-4*sin h)*(sin (4*h)))*(cos (1*x)*cos (4*x)) +
      (2*(-4*sin h)*(-4*sin (5*h)/5))*(cos (1*x)*cos (5*x)) +
      (2*(-4*sin h)*(sin (6*h)/3))*(cos (1*x)*cos (6*x)) +
      (1*(2*sin (2*h))*(2*sin (2*h)))*(cos (2*x)*cos (2*x)) +
      (2*(2*sin (2*h))*(-4*sin (3*h)/3))*(cos (2*x)*cos (3*x)) +
      (2*(2*sin (2*h))*(sin (4*h)))*(cos (2*x)*cos (4*x)) +
      (2*(2*sin (2*h))*(-4*sin (5*h)/5))*(cos (2*x)*cos (5*x)) +
      (2*(2*sin (2*h))*(sin (6*h)/3))*(cos (2*x)*cos (6*x)) +
      (1*(-4*sin (3*h)/3)*(-4*sin (3*h)/3))*(cos (3*x)*cos (3*x)) +
      (2*(-4*sin (3*h)/3)*(sin (4*h)))*(cos (3*x)*cos (4*x)) +
      (2*(-4*sin (3*h)/3)*(-4*sin (5*h)/5))*(cos (3*x)*cos (5*x)) +
      (2*(-4*sin (3*h)/3)*(sin (6*h)/3))*(cos (3*x)*cos (6*x)) +
      (1*(sin (4*h))*(sin (4*h)))*(cos (4*x)*cos (4*x)) +
      (2*(sin (4*h))*(-4*sin (5*h)/5))*(cos (4*x)*cos (5*x)) +
      (2*(sin (4*h))*(sin (6*h)/3))*(cos (4*x)*cos (6*x)) +
      (1*(-4*sin (5*h)/5)*(-4*sin (5*h)/5))*(cos (5*x)*cos (5*x)) +
      (2*(-4*sin (5*h)/5)*(sin (6*h)/3))*(cos (5*x)*cos (6*x)) +
      (1*(sin (6*h)/3)*(sin (6*h)/3))*(cos (6*x)*cos (6*x)) := by
    unfold signal
    simp only [one_mul,mul_add,mul_sub,sin_add,sin_sub]
    ring
  have h11 := pair a 1 1 (by decide) (by decide) (by decide)
  have h12 := pair a 1 2 (by decide) (by decide) (by decide)
  have h13 := pair a 1 3 (by decide) (by decide) (by decide)
  have h14 := pair a 1 4 (by decide) (by decide) (by decide)
  have h15 := pair a 1 5 (by decide) (by decide) (by decide)
  have h16 := pair a 1 6 (by decide) (by decide) (by decide)
  have h22 := pair a 2 2 (by decide) (by decide) (by decide)
  have h23 := pair a 2 3 (by decide) (by decide) (by decide)
  have h24 := pair a 2 4 (by decide) (by decide) (by decide)
  have h25 := pair a 2 5 (by decide) (by decide) (by decide)
  have h26 := pair a 2 6 (by decide) (by decide) (by decide)
  have h33 := pair a 3 3 (by decide) (by decide) (by decide)
  have h34 := pair a 3 4 (by decide) (by decide) (by decide)
  have h35 := pair a 3 5 (by decide) (by decide) (by decide)
  have h36 := pair a 3 6 (by decide) (by decide) (by decide)
  have h44 := pair a 4 4 (by decide) (by decide) (by decide)
  have h45 := pair a 4 5 (by decide) (by decide) (by decide)
  have h46 := pair a 4 6 (by decide) (by decide) (by decide)
  have h55 := pair a 5 5 (by decide) (by decide) (by decide)
  have h56 := pair a 5 6 (by decide) (by decide) (by decide)
  have h66 := pair a 6 6 (by decide) (by decide) (by decide)
  norm_num at h11 h12 h13 h14 h15 h16 h22 h23 h24 h25 h26 h33 h34 h35 h36 h44 h45 h46 h55 h56 h66
  simp only [expansion,one_mul,sum_add_distrib,← mul_sum]
  rw [h11,h12,h13,h14,h15,h16,h22,h23,h24,h25,h26,h33,h34,h35,h36,h44,h45,h46,h55,h56,h66]
  unfold mass
  ring

def Admissible (K : ℝ) := ∀ x y : ℝ,
    (sin (6*x)-sin (6*y))^2 + (cos (6*x)-cos (6*y))^2 ≤
      K * ∑ k ∈ range 18, (signal (x+θ k)-signal (y+θ k))^2

theorem sharp : IsLeast {K : ℝ | Admissible K} (4/21) := by
  constructor
  · intro x y
    let a := (x+y)/2
    let h := (x-y)/2
    have e (k : ℕ) : x+θ k = θ k+a+h := by unfold a h; ring
    have f (k : ℕ) : y+θ k = θ k+a-h := by unfold a h; ring
    simp_rw [e,f]
    rw [distance,show 6*x = 6*a+6*h by unfold a h; ring,
      show 6*y = 6*a-6*h by unfold a h; ring,sin_add,sin_sub,cos_add,cos_sub]
    nlinarith only [gap h,congrArg (fun r : ℝ => r*sin (6*h)^2) (sin_sq_add_cos_sq (6*a))]
  · intro K hk
    have b := necessary (fun i : Fin 18 => θ i.val) K (by
      intro x y
      have u := hk x y
      rw [← Fin.sum_univ_eq_sum_range (fun k => (signal (x+θ k)-signal (y+θ k))^2) 18] at u
      exact u)
    norm_num at b
    linarith

#print axioms sharp
#print axioms distance
#print axioms gap
end
end NativeSlotChord

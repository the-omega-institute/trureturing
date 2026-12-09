/- GID: D5/S3/Quantum/FourierCircuit/JointKernelHexagon
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/JointKernelHexagon
   mirror-E: none(waiver:finite-orthogonal-sector-kernel-certificate)
   anchors: []
   utility: none
   digest: A sharp edge hexagon yields a joint dual screen for physical sector kernels; three individually admissible dense kernels fail this joint screen. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.FourierCircuit.JointKernelHexagon

def spread (x y z : ℝ) : ℝ := max x (max y z) - min x (min y z)

private theorem ordered (x y z a b c R : ℝ) (xy : x≤y) (yz : y≤z)
    (ha : -R≤a) (hc : c≤R) (hs : a+b+c=0) :
    x*a+y*b+z*c≤R*(z-x) := by
  have h1 := mul_nonneg (show 0≤y-x by linarith) (show 0≤a+R by linarith)
  have h2 := mul_nonneg (show 0≤z-y by linarith) (show 0≤R-c by linarith)
  have h3 : y*(a+b+c)=0 := by rw [hs,mul_zero]
  nlinarith only [h1,h2,h3]

theorem edge_hexagon_support (x y z a b c R : ℝ)
    (ha : |a|≤R) (hb : |b|≤R) (hc : |c|≤R) (hs : a+b+c=0) :
    x*a+y*b+z*c≤R*spread x y z := by
  obtain ⟨al,au⟩ := abs_le.mp ha
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  obtain ⟨cl,cu⟩ := abs_le.mp hc
  unfold spread
  rcases le_total x y with xy|yx
  · rcases le_total y z with yz|zy
    · rw [max_eq_right yz,max_eq_right (le_trans xy yz),min_eq_left yz,min_eq_left xy]
      exact ordered x y z a b c R xy yz al cu hs
    · rcases le_total x z with xz|zx
      · rw [max_eq_left zy,max_eq_right xy,min_eq_right zy,min_eq_left xz]
        have h := ordered x z y a c b R xz zy al bu (by linarith only [hs])
        linarith only [h]
      · rw [max_eq_left zy,max_eq_right xy,min_eq_right zy,min_eq_right zx]
        have h := ordered z x y c a b R zx xy cl bu (by linarith only [hs])
        linarith only [h]
  · rcases le_total x z with xz|zx
    · rw [max_eq_right (le_trans yx xz),max_eq_right xz,min_eq_left (le_trans yx xz),min_eq_right yx]
      have h := ordered y x z b a c R yx xz bl cu (by linarith only [hs])
      linarith only [h]
    · rcases le_total y z with yz|zy
      · rw [max_eq_right yz,max_eq_left zx,min_eq_left yz,min_eq_right yx]
        have h := ordered y z x b c a R yz zx bl au (by linarith only [hs])
        linarith only [h]
      · rw [max_eq_left zy,max_eq_left yx,min_eq_right zy,min_eq_right zx]
        have h := ordered z y x c b a R zy yx cl au (by linarith only [hs])
        linarith only [h]

/-- The three site correlations at the ordered edge (one for each sector). -/
def Edge (R a b c : ℝ) : Prop := |a|≤R ∧ |b|≤R ∧ |c|≤R ∧ a+b+c=0

/-- Six raw off-diagonal entries of one unit-diagonal symmetric Gram
and its literal kernel equations in the original site coordinates. -/
def Kills (a b c d e f x y z w : ℝ) : Prop :=
  x+a*y+b*z+c*w=0 ∧ a*x+y+d*z+e*w=0 ∧
  b*x+d*y+z+f*w=0 ∧ c*x+e*y+f*z+w=0

theorem weighted_kernel_equation (a b c d e f x y z w s t u v : ℝ)
    (h : Kills a b c d e f x y z w) :
    (s*y+t*x)*a+(s*z+u*x)*b+(s*w+v*x)*c+
    (t*z+u*y)*d+(t*w+v*y)*e+(u*w+v*z)*f =
    -(s*x+t*y+u*z+v*w) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  linear_combination s*h0+t*h1+u*h2+v*h3

open scoped BigOperators

/-- Strong dual certificate for six raw edges. The coefficient vectors
are obtained by contracting the three literal kernel equations separately. -/
theorem joint_dual_bound (a b c x y z : Fin 6 → ℝ) (R : ℝ)
    (h : ∀ i, Edge R (a i) (b i) (c i)) :
    (∑ i, (x i*a i+y i*b i+z i*c i)) ≤ R*(∑ i, spread (x i) (y i) (z i)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨ha,hb,hc,hs⟩ := h i
  exact edge_hexagon_support _ _ _ _ _ _ _ ha hb hc hs

/-- At the exact sharp Heron radius, the original nonlinear edge region
attains the hexagon vertex and hence all six of its permutations. -/
theorem opposite_zero_vertex (R : ℝ) (h : (R^2+3)^2=12) :
    12-12*(R^2+(-R)^2+0^2)-(R^2+(-R)^2+0^2)^2=0 := by
  nlinarith only [h]

def KillsFamily (a : Fin 6 → ℝ) (x y z w : ℝ) : Prop :=
  Kills (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) x y z w

/-- These are the first three columns of one rational orthogonal matrix,
in the common normalization 171. They are dense (full support), and they
cannot be simultaneous raw kernels even in the convex hexagon relaxation. -/
theorem dense_orthogonal_kernel_gap (a b c : Fin 6 → ℝ)
    (ka : KillsFamily a 95 38 (-76) (-114))
    (kb : KillsFamily b 94 106 40 87)
    (kc : KillsFamily c 92 (-100) 101 (-24))
    (h : ∀ i, Edge (11/16) (a i) (b i) (c i)) : False := by
  have k0 := weighted_kernel_equation _ _ _ _ _ _ _ _ _ _ (-3) 2 (-29) 64 ka
  have k1 := weighted_kernel_equation _ _ _ _ _ _ _ _ _ _ (-17) 20 (-20) 4 kb
  have k2 := weighted_kernel_equation _ _ _ _ _ _ _ _ _ _ (-19) (-19) (-7) (-17) kc
  have e (i : Fin 6) (x y z : ℝ) :=
    edge_hexagon_support x y z (a i) (b i) (c i) (11/16)
      (h i).1 (h i).2.1 (h i).2.2.1 (h i).2.2.2
  have e0 := e 0 76 78 152
  have e1 := e 1 (-2527) (-2560) (-2563)
  have e2 := e 2 6422 (-1103) (-1108)
  have e3 := e 3 (-1254) (-1320) (-1219)
  have e4 := e 4 2204 2164 2156
  have e5 := e 5 (-1558) (-1580) (-1549)
  norm_num [spread,max_def,min_def] at e0 e1 e2 e3 e4 e5
  norm_num at k0 k1 k2
  linarith only [k0,k1,k2,e0,e1,e2,e3,e4,e5]

theorem kernel_columns_orthogonal :
    (95:ℤ)*94+38*106+(-76)*40+(-114)*87=0 ∧
    (95:ℤ)*92+38*(-100)+(-76)*101+(-114)*(-24)=0 ∧
    (94:ℤ)*92+106*(-100)+40*101+87*(-24)=0 := by norm_num

end D5.S3.Quantum.FourierCircuit.JointKernelHexagon

#print axioms D5.S3.Quantum.FourierCircuit.JointKernelHexagon.edge_hexagon_support
#print axioms D5.S3.Quantum.FourierCircuit.JointKernelHexagon.weighted_kernel_equation
#print axioms D5.S3.Quantum.FourierCircuit.JointKernelHexagon.joint_dual_bound
#print axioms D5.S3.Quantum.FourierCircuit.JointKernelHexagon.opposite_zero_vertex
#print axioms D5.S3.Quantum.FourierCircuit.JointKernelHexagon.dense_orthogonal_kernel_gap
#print axioms D5.S3.Quantum.FourierCircuit.JointKernelHexagon.kernel_columns_orthogonal

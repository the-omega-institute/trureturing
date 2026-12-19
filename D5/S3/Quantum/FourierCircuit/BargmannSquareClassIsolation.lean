/- GID: D5/S3/Quantum/FourierCircuit/BargmannSquareClassIsolation
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/BargmannSquareClassIsolation
   mirror-E: none(waiver:exact-cyclic-transport-algebra)
   anchors: []
   utility: none
   digest: Conjugate flip transport constrains the cyclic real parts and positive normalized Born profiles. -/
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option linter.unusedSectionVars false
namespace D5.S3.Quantum.FourierCircuit.BargmannSquareClassIsolation
variable {K : Type*} [Field K] [CharZero K]
def edge (i h k : K) : K := h + i * k

theorem singleFlipImpossible (i h k a b T : K)
    (hi : i ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : edge i h k * a * b = T) (e' : edge i h (-k) * a * b = T) : False := by
  unfold edge at e e'
  have z : (2 : K) * i * k * a * b = 0 := by linear_combination e - e'
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hi) hk) ha) hb) z

theorem doubleFlipForcesPair (i h j k l a T : K) (hi : i ≠ 0) (ha : a ≠ 0)
    (e : edge i h k * edge i j l * a = T)
    (e' : edge i h (-k) * edge i j (-l) * a = T) :
    h*l + j*k = 0 := by
  unfold edge at e e'
  have z : ((2 : K) * i * a) * (h*l + j*k) = 0 := by linear_combination e - e'
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hi) ha)

theorem doubleFlipSquared (h j k l X Y : K) (p : h*l + j*k = 0)
    (hx : k^2 = X) (hy : l^2 = Y) : h^2*Y = j^2*X := by
  have q : h*l = -(j*k) := by linear_combination p
  rw [← hx, ← hy]
  calc
    h^2*l^2 = (h*l)^2 := by ring
    _ = (-(j*k))^2 := by rw [q]
    _ = j^2*k^2 := by ring

theorem evenFlipsForcePure (h j l a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (p : h*b+j*a = 0) (q : h*c+l*a = 0) (r : j*c+l*b = 0) :
    h = 0 ∧ j = 0 ∧ l = 0 := by
  have z : ((2 : K)*b*c)*h = 0 := by linear_combination c*p+b*q-a*r
  have hz := (mul_eq_zero.mp z).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hb) hc)
  rw [hz, zero_mul, zero_add] at p q
  exact ⟨hz,(mul_eq_zero.mp p).resolve_right ha,(mul_eq_zero.mp q).resolve_right ha⟩

theorem heronCoordinate (u v r s X Y Z : K)
    (hx : u^2+r^2=X) (hy : v^2+s^2=Y) (hz : (u+v)^2+(r+s)^2=Z) :
    2*(u*v+r*s)=Z-X-Y ∧ (u*v+r*s)^2+(r*v-u*s)^2=X*Y := by
  constructor
  · linear_combination hz-hx-hy
  · rw [← hx,← hy]
    ring

theorem sectorTransport (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : K) :
    (a₀*b₀^2*c₀)*(a₁*b₁^2*c₁)*(a₂*b₂^2*c₂) =
      (a₀*a₁*a₂)*(b₀*b₁*b₂)^2*(c₀*c₁*c₂) := by ring

theorem cyclicImaginary (u v r s : K) :
    r*v-u*s = s*(-u-v)-v*(-r-s) ∧
    r*v-u*s = (-r-s)*u-(-u-v)*r := by constructor <;> ring

def H (x y z : K) : K := (x*z-x*y-y*z)/2

theorem cyclicSum (x y z : K) : H x y z + H y z x + H z x y = -(x*y+y*z+z*x)/2 := by
  unfold H
  ring

/-- The three cyclic Heron real parts have an explicit inverse linear transform. -/
theorem cyclicWeightRecovery (x y z : K) :
    -(H x y z + H y z x) = y*z ∧
    -(H y z x + H z x y) = z*x ∧
    -(H z x y + H x y z) = x*y := by
  unfold H
  refine ⟨?_,?_,?_⟩ <;> ring

theorem proportionalNormalizedBorn (x y z X Y Z a b : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hb : b ≠ 0)
    (sum : x+y+z = X+Y+Z) (hsum : X+Y+Z ≠ 0)
    (p : x*y*b = X*Y*a) (q : y*z*b = Y*Z*a) (r : z*x*b = Z*X*a) :
    x=X ∧ y=Y ∧ z=Z := by
  have hxz : x*Z = X*z := by
    have e : (y*b)*(x*Z-X*z) = 0 := by linear_combination Z*p-X*q
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero hy hb))
  have hxy : x*Y = X*y := by
    have e : (z*b)*(x*Y-X*y) = 0 := by linear_combination Y*r-X*q
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero hz hb))
  have hYZ : y*Z = Y*z := by
    have e : (x*b)*(y*Z-Y*z) = 0 := by linear_combination Z*p-Y*r
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero hx hb))
  have ea : (X+Y+Z)*(x-X) = 0 := by
    linear_combination hxy+hxz+X*sum
  have ex := sub_eq_zero.mp ((mul_eq_zero.mp ea).resolve_left hsum)
  have eb : (X+Y+Z)*(y-Y) = 0 := by
    linear_combination -hxy+hYZ+Y*sum
  have ey := sub_eq_zero.mp ((mul_eq_zero.mp eb).resolve_left hsum)
  exact ⟨ex,ey,by linear_combination sum-ex-ey⟩

theorem cyclicPairEqualBorn (x y z X Y Z a b : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hb : b ≠ 0)
    (sum : x+y+z = X+Y+Z) (hsum : X+Y+Z ≠ 0)
    (p : H x y z*b + H X Y Z*a = 0)
    (q : H y z x*b + H Y Z X*a = 0)
    (r : H z x y*b + H Z X Y*a = 0) :
    x=X ∧ y=Y ∧ z=Z := by
  apply proportionalNormalizedBorn x y z X Y Z (-a) b hx hy hz hb sum hsum
  · unfold H at p q r
    linear_combination -r-p
  · unfold H at p q r
    linear_combination -p-q
  · unfold H at p q r
    linear_combination -q-r

/-- Equal three Fourier intensities force zero overlap autocorrelation and set the Born sum. -/
theorem fourierFlatClosure (w A C D T : K)
    (hw : w^2+w+1=0) (hn : w ≠ 0) (ho : w ≠ 1)
    (e₀ : A+C+D=T) (e₁ : A+w*C+w^2*D=T) (e₂ : A+w^2*C+w*D=T) :
    C=0 ∧ D=0 ∧ A=T := by
  have z : (3 : K)*(C+D)=0 := by
    linear_combination 2*e₀-e₁-e₂+(C+D)*hw
  have zd := (mul_eq_zero.mp z).resolve_left (by norm_num)
  have t : (w*(1-w))*(C-D)=0 := by linear_combination e₁-e₂
  have nz : w * (1-w) ≠ 0 := mul_ne_zero hn (sub_ne_zero.mpr (Ne.symm ho))
  have td := (mul_eq_zero.mp t).resolve_left nz
  have c : C=0 := by linear_combination (1/2:K)*zd+(1/2:K)*td
  have d : D=0 := by linear_combination zd-c
  have a : A=T := by linear_combination e₀-c-d
  exact ⟨c,d,a⟩

#print axioms singleFlipImpossible
#print axioms doubleFlipForcesPair
#print axioms doubleFlipSquared
#print axioms evenFlipsForcePure
#print axioms heronCoordinate
#print axioms sectorTransport
#print axioms cyclicImaginary
#print axioms cyclicSum
#print axioms cyclicWeightRecovery
#print axioms proportionalNormalizedBorn
#print axioms cyclicPairEqualBorn
#print axioms fourierFlatClosure
end D5.S3.Quantum.FourierCircuit.BargmannSquareClassIsolation

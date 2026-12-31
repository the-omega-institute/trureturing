/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Fin, mathlib/module/Mathlib.Tactic.NoncommRing]
   utility: none
   digest: Exact omitted-outcome cubic reduction and selected triple compression in an actual noncommutative rational algebra. -/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
noncomputable section
namespace D5.S3.Quantum.Measurement.HigherUnbiased.FourSelectedCubic

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- The actual three-outcome, four-selected-projector cubic. -/
def fourCubic (a : R) : R :=
  a^3 - 4*a^2 + 4*a - (8/9:ℚ) • (1:R)

/-- The actual three-outcome, three-selected-projector cubic. -/
def threeCubic (a : R) : R :=
  a^3 - 3*a^2 + 2*a - (2/9:ℚ) • (1:R)

/-- The omitted outcome compression of a selected triple is a projection
when each of its three pairwise unbiased compressions is one third. -/
theorem selectedTriple_compression (x a b c : R)
    (ha : x*a*x = (1/3:ℚ) • x)
    (hb : x*b*x = (1/3:ℚ) • x)
    (hc : x*c*x = (1/3:ℚ) • x) :
    x*(a+b+c)*x=x := by
  rw [mul_add,mul_add,add_mul,add_mul,ha,hb,hc]
  module

omit [Algebra ℚ R] in
theorem omitted_square_sum (a : R) (x : Fin 3 → R)
    (hSum : ∑ b, x b = 1)
    (hIdem : ∀ b, x b*x b=x b) :
    ∑ b, (a+x b)^2 = 3*a^2+2*a+1 := by
  calc
    ∑ b, (a+x b)^2 = ∑ b, (a^2+a*x b+x b*a+x b) := by
      apply Finset.sum_congr rfl
      intro b _
      noncomm_ring [hIdem b]
    _ = 3*a^2+2*a+1 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, hSum]
      noncomm_ring

omit [Algebra ℚ R] in
theorem omitted_cube_sum (a : R) (x : Fin 3 → R)
    (hSum : ∑ b, x b = 1)
    (hIdem : ∀ b, x b*x b=x b)
    (hComp : ∀ b, x b*a*x b=x b) :
    ∑ b, (a+x b)^3 = 3*a^3+3*a^2+2*a+2 := by
  calc
    ∑ b, (a+x b)^3 = ∑ b,
      (a^3 + (a*a)*x b + a*x b*a + x b*(a*a) +
        a*x b + x b*a + 2*x b) := by
      apply Finset.sum_congr rfl
      intro b _
      have h1 : a*x b*x b=a*x b := by rw [mul_assoc,hIdem b]
      have h2 : x b*x b*a=x b*a := by rw [hIdem b]
      have h3 : x b*x b*x b=x b := by rw [hIdem b,hIdem b]
      noncomm_ring [←mul_assoc,hIdem b,hComp b,h1,h2,h3]
    _ = 3*a^3+3*a^2+2*a+2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, hSum]
      noncomm_ring
      norm_num

/-- Exact omitted-setting transition between the two spectral cubics. -/
theorem omitted_fourCubic_sum (a : R) (x : Fin 3 → R)
    (hSum : ∑ b, x b = 1)
    (hIdem : ∀ b, x b*x b=x b)
    (hComp : ∀ b, x b*a*x b=x b) :
    ∑ b, fourCubic (a+x b) = 3 • threeCubic a := by
  unfold fourCubic threeCubic
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [omitted_cube_sum a x hSum hIdem hComp, omitted_square_sum a x hSum hIdem, hSum]
  noncomm_ring
  have htwo : (2:R)=(2:ℚ) • (1:R) := by rw [Algebra.smul_def,mul_one]; exact (map_natCast (algebraMap ℚ R) 2).symm
  rw [htwo]
  module

/-- Exact compression of the three-selected-projector cubic; all six
two-sided MUM constraints are actual noncommutative algebra identities. -/
theorem threeCubic_anchor (x y z : R)
    (hx : x*x=x) (hy : y*y=y) (hz : z*z=z)
    (hxy : x*y*x=(1/3:ℚ) • x) (hxz : x*z*x=(1/3:ℚ) • x)
    (hyx : y*x*y=(1/3:ℚ) • y) (hyz : y*z*y=(1/3:ℚ) • y)
    (hzx : z*x*z=(1/3:ℚ) • z) (hzy : z*y*z=(1/3:ℚ) • z) :
    x*threeCubic (x+y+z)*x = x*(y*z+z*y)*x-(2/9:ℚ) • x := by
  unfold threeCubic
  have hxx (a : R) : a*x*x=a*x := by rw [mul_assoc,hx]
  have hyy (a : R) : a*y*y=a*y := by rw [mul_assoc,hy]
  have hzz (a : R) : a*z*z=a*z := by rw [mul_assoc,hz]
  noncomm_ring [←mul_assoc,hx,hy,hz,hxy,hxz,hyx,hyz,hzx,hzy]
  simp only [hxx,hyy,hzz,hxy,hxz]
  module

/-- The actual triple anticommutator compression follows from the cubic. -/
theorem threeCubic_zero_anchor (x y z : R)
    (hx : x*x=x) (hy : y*y=y) (hz : z*z=z)
    (hxy : x*y*x=(1/3:ℚ) • x) (hxz : x*z*x=(1/3:ℚ) • x)
    (hyx : y*x*y=(1/3:ℚ) • y) (hyz : y*z*y=(1/3:ℚ) • y)
    (hzx : z*x*z=(1/3:ℚ) • z) (hzy : z*y*z=(1/3:ℚ) • z)
    (hc : threeCubic (x+y+z)=0) :
    x*(y*z+z*y)*x=(2/9:ℚ) • x := by
  have h := threeCubic_anchor x y z hx hy hz hxy hxz hyx hyz hzx hzy
  rw [hc,mul_zero,zero_mul] at h
  exact sub_eq_zero.mp h.symm

end D5.S3.Quantum.Measurement.HigherUnbiased.FourSelectedCubic

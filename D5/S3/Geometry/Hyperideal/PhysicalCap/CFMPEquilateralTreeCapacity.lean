/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEquilateralTreeCapacity
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPEquilateralTreeCapacity
   mirror-E: none(waiver:actual-equilateral-tree-capacity)
   anchors: []
   utility: none
   digest: Actual equilateral angle derivative and literal owner-star endpoint capacity. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPPhysicalAngleDifferential
import D5.S3.Geometry.Hyperideal.CFMPConnectedMixedCapObstruction
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact derivative of the physical Gram/cofactor angle at the regular raw length three. -/

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPEquilateralTreeCapacity
open CFMPPhysicalCorner CFMPPhysicalAngleDifferential Real
noncomputable section

private theorem sqrt6400 : Real.sqrt (6400:ℝ)=80 := by
  rw [show (6400:ℝ)=(80:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤80)]

private theorem sqrtAngleSine : Real.sqrt (1-(3/5:ℝ)^2)=4/5 := by
  rw [show 1-(3/5:ℝ)^2=(4/5:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤4/5)]

private theorem affine_deriv (x v : ℝ) :
    HasDerivAt (fun t : ℝ=>x+t*v) v 0 := by
  convert ((hasDerivAt_id (0:ℝ)).mul_const v).const_add x using 1 <;> simp

private theorem regular_face_deriv (x a b : ℝ→ℝ) (dx da db : ℝ)
    (hx : HasDerivAt x dx 0) (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (hx0 : x 0=3) (ha0 : a 0=3) (hb0 : b 0=3) :
    HasDerivAt (fun t=>linkQ (x t) (a t) (b t)) (24*(dx+da+db)) 0 := by
  have h := (((hx.pow 2).add (ha.pow 2)).add (hb.pow 2)).add
    (((hx.mul ha).mul hb).const_mul 2)
  convert h.sub_const 1 using 1
  · ext t
    simp [linkQ,Pi.pow_apply,Pi.add_apply,Pi.mul_apply] <;> ring
  · norm_num [Pi.mul_apply,hx0,ha0,hb0] <;> ring

private theorem regular_numerator_deriv (x o a b d e : ℝ→ℝ)
    (dx do' da db dd de : ℝ)
    (hx : HasDerivAt x dx 0) (ho : HasDerivAt o do' 0)
    (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (hd : HasDerivAt d dd 0) (he : HasDerivAt e de 0)
    (hx0 : x 0=3) (ho0 : o 0=3) (ha0 : a 0=3) (hb0 : b 0=3)
    (hd0 : d 0=3) (he0 : e 0=3) :
    HasDerivAt (fun t=>linP (x t) (o t) (a t) (b t) (d t) (e t))
      (-8*do'+12*(da+db+dd+de)) 0 := by
  have h := (((ha.mul hd).add (hb.mul he)).add
      (hx.mul ((ha.mul he).add (hb.mul hd)))).sub
      (((hx.pow 2).sub_const 1).mul ho)
  convert h using 1
  · rfl
  · norm_num [Pi.mul_apply,Pi.add_apply,Pi.pow_apply,hx0,ho0,ha0,hb0,hd0,he0] <;> ring

/-- The actual selected physical angle, along six differentiable raw
cosh-length coordinates at the genuine equilateral point. This is an
analytic derivative, not merely a normalized numerator identity. -/
theorem actual_regular_angle_derivative (x o a b d e : ℝ→ℝ)
    (dx do' da db dd de : ℝ)
    (hx : HasDerivAt x dx 0) (ho : HasDerivAt o do' 0)
    (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (hd : HasDerivAt d dd 0) (he : HasDerivAt e de 0)
    (hx0 : x 0=3) (ho0 : o 0=3) (ha0 : a 0=3) (hb0 : b 0=3)
    (hd0 : d 0=3) (he0 : e 0=3) :
    HasDerivAt (fun t=>Real.arccos
      (linP (x t) (o t) (a t) (b t) (d t) (e t) /
        Real.sqrt (linkQ (x t) (a t) (b t)*linkQ (x t) (d t) (e t))))
      ((9/40)*dx+(1/8)*do'-(3/40)*(da+db+dd+de)) 0 := by
  have hq1 := regular_face_deriv x a b dx da db hx ha hb hx0 ha0 hb0
  have hq2 := regular_face_deriv x d e dx dd de hx hd he hx0 hd0 he0
  have hprod : HasDerivAt (fun t=>linkQ (x t) (a t) (b t)*linkQ (x t) (d t) (e t))
      (1920*(2*dx+da+db+dd+de)) 0 := by
    convert hq1.mul hq2 using 1
    norm_num [hx0,ha0,hb0,hd0,he0,linkQ] <;> ring
  have hnon : linkQ (x 0) (a 0) (b 0)*linkQ (x 0) (d 0) (e 0)≠0 := by
    norm_num [hx0,ha0,hb0,hd0,he0,linkQ]
  have hden : HasDerivAt (fun t=>Real.sqrt
      (linkQ (x t) (a t) (b t)*linkQ (x t) (d t) (e t)))
      (12*(2*dx+da+db+dd+de)) 0 := by
    convert hprod.sqrt hnon using 1 <;> (first | rfl | norm_num [hx0,ha0,hb0,hd0,he0,linkQ,sqrt6400] <;> ring)
  have hn := regular_numerator_deriv x o a b d e dx do' da db dd de
    hx ho ha hb hd he hx0 ho0 ha0 hb0 hd0 he0
  let f (t : ℝ) := linP (x t) (o t) (a t) (b t) (d t) (e t) /
    Real.sqrt (linkQ (x t) (a t) (b t)*linkQ (x t) (d t) (e t))
  have hden0 : Real.sqrt (linkQ (x 0) (a 0) (b 0)*linkQ (x 0) (d 0) (e 0))≠0 := by
    norm_num [hx0,ha0,hb0,hd0,he0,linkQ,sqrt6400]
  have hc : HasDerivAt f (-(9/50)*dx-(1/10)*do'+(3/50)*(da+db+dd+de)) 0 := by
    convert hn.div hden hden0 using 1
    norm_num [hx0,ho0,ha0,hb0,hd0,he0,linkQ,linP,sqrt6400] <;> ring
  have hf0 : f 0=3/5 := by
    norm_num [f,hx0,ho0,ha0,hb0,hd0,he0,linkQ,linP,sqrt6400]
  have h := (Real.hasDerivAt_arccos (x:=f 0)
    (by rw [hf0]; norm_num) (by rw [hf0]; norm_num)).comp 0 hc
  convert h using 1
  · rfl
  · rw [hf0,sqrtAngleSine]
    ring

/-- The actual positive Gram and angle-sine denominator at raw three.
The latter consumes the existing physical cancellation theorem. -/
theorem actual_regular_gram_certificate :
    gramMinus 3 3 3 3 3 3=512 ∧
    Real.sqrt (linkQ 3 3 3*linkQ 3 3 3-(linP 3 3 3 3 3 3)^2)=64 ∧
    linP 3 3 3 3 3 3/Real.sqrt (linkQ 3 3 3*linkQ 3 3 3)=3/5 := by
  have hg : gramMinus 3 3 3 3 3 3=512 := by norm_num [gramMinus]
  have hG : 0≤gramMinus 3 3 3 3 3 3 := by rw [hg]; norm_num
  have hs : 0≤Real.sqrt (8:ℝ) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (8:ℝ))^2=(3:ℝ)^2-1 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤8)]
    norm_num
  have h := sinh_gram_cancellation 3 3 3 3 3 3 (Real.sqrt 8) hs hsq hG
  rw [hg,←Real.sqrt_mul (by norm_num : (0:ℝ)≤8)] at h
  have hh : Real.sqrt (8*512:ℝ)=64 := by
    rw [show (8*512:ℝ)=(64:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤64)]
  exact ⟨hg,h.trans hh,by norm_num [linkQ,linP,sqrt6400]⟩

/-- The true local angle on a raw affine perturbation from the regular
length vector. Physical lengths are arcosh of these raw entries. -/
def regularRay (x o a b d e : ℝ) (t : ℝ) : ℝ :=
  Real.arccos (linP (3+t*x) (3+t*o) (3+t*a) (3+t*b) (3+t*d) (3+t*e) /
    Real.sqrt (linkQ (3+t*x) (3+t*a) (3+t*b)*linkQ (3+t*x) (3+t*d) (3+t*e)))

private theorem regularRay_deriv (x o a b d e : ℝ) :
    HasDerivAt (regularRay x o a b d e)
      ((9/40)*x+(1/8)*o-(3/40)*(a+b+d+e)) 0 := by
  exact actual_regular_angle_derivative _ _ _ _ _ _ x o a b d e
    (affine_deriv 3 x) (affine_deriv 3 o) (affine_deriv 3 a)
    (affine_deriv 3 b) (affine_deriv 3 d) (affine_deriv 3 e)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Actual physical row comparison fails: the selected angle decreases
to first order when its own raw coordinate and all adjacent coordinates
increase, with its opposite coordinate decreasing. -/
theorem actual_regular_maximum_direction :
    HasDerivAt (regularRay 1 (-1) 1 1 1 1) (-1/5) 0 ∧ (-1/5:ℝ)<0 := by
  refine ⟨?_,by norm_num⟩
  convert regularRay_deriv 1 (-1) 1 1 1 1 using 1 <;> norm_num

/-- The selected angle star consists of one already fixed parent cell
and n fresh cells. In each fresh cell vary the opposite raw slot by
v and all four adjacent slots by -v, keeping the selected owner fixed. -/
def ownerStarRay (n : ℕ) (x o a b d e v : ℝ) (t : ℝ) : ℝ :=
  regularRay x o a b d e t + (n:ℝ)*regularRay x v (-v) (-v) (-v) (-v) t

def starSlope (n : ℕ) (x o a b d e v : ℝ) : ℝ :=
  ((n:ℝ)+1)*(9/40)*x+(1/8)*o-(3/40)*(a+b+d+e)+(n:ℝ)*(17/40)*v

private theorem ownerStarRay_deriv (n : ℕ) (x o a b d e v : ℝ) :
    HasDerivAt (ownerStarRay n x o a b d e v) (starSlope n x o a b d e v) 0 := by
  have h := (regularRay_deriv x o a b d e).add
    ((regularRay_deriv x v (-v) (-v) (-v) (-v)).const_mul (n:ℝ))
  convert h using 1
  · rfl
  · unfold starSlope
    ring

/-- Actual carrier degrees give strict outgoing derivative capacity for
every possible bounded incoming raw direction. Under an explicit
finite Taylor-error bound, opposite fresh directions straddle the
true owner's target exactly. The infinite tree recursion and uniform
geometric Taylor estimate remain written mathematics. -/
theorem literal_owner_star_endpoint_capacity (i j : ℕ) (r : List ℕ)
    (hm : (i,j,r)∈CFMPMixedSplice.orbitRows)
    (x o a b d e : ℝ) (hx : |x|≤1) (ho : |o|≤1)
    (ha : |a|≤1) (hb : |b|≤1) (hd : |d|≤1) (he : |e|≤1) :
    let n := 2*r.length-1
    HasDerivAt (ownerStarRay n x o a b d e 1) (starSlope n x o a b d e 1) 0 ∧
    HasDerivAt (ownerStarRay n x o a b d e (-1)) (starSlope n x o a b d e (-1)) 0 ∧
    (7/20:ℝ)≤starSlope n x o a b d e 1 ∧
    starSlope n x o a b d e (-1)≤ -7/20 ∧
    ∀ t : ℝ, 0<t →
      |ownerStarRay n x o a b d e 1 t-ownerStarRay n x o a b d e 1 0-
        t*starSlope n x o a b d e 1|≤(7/40)*t →
      |ownerStarRay n x o a b d e (-1) t-ownerStarRay n x o a b d e (-1) 0-
        t*starSlope n x o a b d e (-1)|≤(7/40)*t →
      ownerStarRay n x o a b d e (-1) t < ((n:ℝ)+1)*Real.arccos (3/5) ∧
      ((n:ℝ)+1)*Real.arccos (3/5) < ownerStarRay n x o a b d e 1 t := by
  dsimp only
  let n := 2*r.length-1
  have hn : 5≤n := by
    have h : 6≤2*r.length := of_decide_eq_true (List.all_eq_true.mp
      CFMPMixedSplice.literalAllOwnersDegreeAtLeastSix (i,j,r) hm)
    dsimp [n]
    omega
  have hnR : (5:ℝ)≤n := by exact_mod_cast hn
  have hnx : 0≤((n:ℝ)+1)*(9/40) := by positivity
  have hx' := abs_le.mp hx
  have ho' := abs_le.mp ho
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hd' := abs_le.mp hd
  have he' := abs_le.mp he
  have hxl := mul_le_mul_of_nonneg_left hx'.1 hnx
  have hxu := mul_le_mul_of_nonneg_left hx'.2 hnx
  have hp : (7/20:ℝ)≤starSlope n x o a b d e 1 := by
    unfold starSlope
    nlinarith only [hnR,hxl,ho'.1,ha'.2,hb'.2,hd'.2,he'.2]
  have hm' : starSlope n x o a b d e (-1)≤ -7/20 := by
    unfold starSlope
    nlinarith only [hnR,hxu,ho'.2,ha'.1,hb'.1,hd'.1,he'.1]
  refine ⟨ownerStarRay_deriv n x o a b d e 1,
    ownerStarRay_deriv n x o a b d e (-1),hp,hm',?_⟩
  intro t ht hpErr hmErr
  have hl := mul_le_mul_of_nonneg_left hp ht.le
  have hu := mul_le_mul_of_nonneg_left hm' ht.le
  have hzero (v : ℝ) : ownerStarRay n x o a b d e v 0 =
      ((n:ℝ)+1)*Real.arccos (3/5) := by
    simp only [ownerStarRay,regularRay,zero_mul,add_zero,
      actual_regular_gram_certificate.2.2]
    ring
  rw [hzero 1] at hpErr
  rw [hzero (-1)] at hmErr
  constructor
  · have hh := (abs_le.mp hmErr).2
    nlinarith only [hh,hu,ht]
  · have hh := (abs_le.mp hpErr).1
    nlinarith only [hh,hl,ht]

#print axioms actual_regular_angle_derivative
#print axioms actual_regular_gram_certificate
#print axioms actual_regular_maximum_direction
#print axioms literal_owner_star_endpoint_capacity
end
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPEquilateralTreeCapacity

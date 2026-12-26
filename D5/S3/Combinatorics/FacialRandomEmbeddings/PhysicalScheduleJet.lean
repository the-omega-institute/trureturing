/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalScheduleJet
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/PhysicalScheduleJet
   mirror-E: none(waiver:literal-physical-log-jet-four-slot)
   anchors: []
   utility: none
   digest: Exact physical logarithmic jet recovers four padded excess slots. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalSchedulePolynomial
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalScheduleJet
open Polynomial ActualDiamondDecoder
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationCoefficient
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
open D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalSchedulePolynomial
noncomputable section

private def raw (j : ℕ) : ℚ := ((noncapPoly false).coeff j:ℚ)/14
private def q2 : ℚ := (raw 2-(raw 1)^2/2)/(raw 1)^2
private def q3 : ℚ := (raw 3-raw 1*raw 2+(raw 1)^3/3)/(raw 1)^3
private def q4 : ℚ := (raw 4-raw 1*raw 3-(raw 2)^2/2+
  (raw 1)^2*raw 2-(raw 1)^4/4)/(raw 1)^4

private theorem literal_log_weights : q2=3 ∧ q3= -19/6 ∧ q4= -23/8 := by
  have h1 : (noncapPoly false).coeff 1=8 := by norm_num [noncapPoly,coeff_add,coeff_natCast_mul,coeff_X_pow,coeff_one,coeff_X]
  have h2 : (noncapPoly false).coeff 2=16 := by norm_num [noncapPoly,coeff_add,coeff_natCast_mul,coeff_X_pow,coeff_one,coeff_X]
  have h3 : (noncapPoly false).coeff 3=0 := by norm_num [noncapPoly,coeff_add,coeff_natCast_mul,coeff_X_pow,coeff_one,coeff_X]
  have h4 : (noncapPoly false).coeff 4=0 := by norm_num [noncapPoly,coeff_add,coeff_natCast_mul,coeff_X_pow,coeff_one,coeff_X]
  norm_num [q2,q3,q4,raw,h1,h2,h3,h4]

/-- Cubic unit-normalized power-series jet. Constant coefficient
one is implicit. Multiplication discards terms of degree four
and above, not numerical precision. -/
structure CubicJet where
  a : ℚ
  b : ℚ
  c : ℚ

def jetMul (x y : CubicJet) : CubicJet :=
  ⟨x.a+y.a,x.b+y.b+x.a*y.a,x.c+y.c+x.a*y.b+x.b*y.a⟩

private def log1 (x : CubicJet) : ℚ := x.a
private def log2 (x : CubicJet) : ℚ := x.b-x.a^2/2
private def log3 (x : CubicJet) : ℚ := x.c-x.a*x.b+x.a^3/3

private theorem log1_mul (x y : CubicJet) :
    log1 (jetMul x y)=log1 x+log1 y := rfl
private theorem log2_mul (x y : CubicJet) :
    log2 (jetMul x y)=log2 x+log2 y := by
  simp [log2,jetMul] <;> ring
private theorem log3_mul (x y : CubicJet) :
    log3 (jetMul x y)=log3 x+log3 y := by
  simp [log3,jetMul] <;> ring

private def fall (x : ℚ) (n : ℕ) : ℚ :=
  ∏ i∈Finset.range n,(x-(i:ℚ))

/-- Physical leading jet expression from the first four formal
log coefficients of the actual normalized literal site polynomial.
The attachment of this expression to all leading coefficients of
the size-normalizer polynomials is the separate written argument. -/
def physicalLeadingJet (x : ℚ) : CubicJet :=
  ⟨q2*fall x 2,
    q3*fall x 3+q2^2*fall x 4/2,
    q4*fall x 4+q2*q3*fall x 5+q2^3*fall x 6/6⟩

private theorem physical_log1 (x : ℚ) :
    log1 (physicalLeadingJet x)=3*x^2-3*x := by
  norm_num [log1,physicalLeadingJet,literal_log_weights.1,fall,Finset.prod_range_succ] <;> ring

private theorem physical_log2 (x : ℚ) :
    log2 (physicalLeadingJet x)=(-127*x^3+327*x^2-200*x)/6 := by
  norm_num [log2,physicalLeadingJet,literal_log_weights.1,literal_log_weights.2.1,fall,Finset.prod_range_succ] <;> ring

private theorem physical_log3 (x : ℚ) :
    log3 (physicalLeadingJet x)=
      (5619*x^4-25434*x^3+37833*x^2-18018*x)/24 := by
  norm_num [log3,physicalLeadingJet,literal_log_weights.1,literal_log_weights.2.1,literal_log_weights.2.2,fall,Finset.prod_range_succ] <;> ring

/-- Four slots may be padded by zero. The jet of zero is the
identity, so this covers every positive schedule of length at
most four without recording the order of its slots. -/
def scheduleJet (x₁ x₂ x₃ x₄ : ℚ) : CubicJet :=
  jetMul (jetMul (jetMul (physicalLeadingJet x₁) (physicalLeadingJet x₂))
    (physicalLeadingJet x₃)) (physicalLeadingJet x₄)

private def p (k : ℕ) (x₁ x₂ x₃ x₄ : ℚ) : ℚ :=
  x₁^k+x₂^k+x₃^k+x₄^k
private def e2 (a b c d : ℚ) : ℚ := a*b+a*c+a*d+b*c+b*d+c*d
private def e3 (a b c d : ℚ) : ℚ := a*b*c+a*b*d+a*c*d+b*c*d
private def e4 (a b c d : ℚ) : ℚ := a*b*c*d

private theorem e2_power (a b c d : ℚ) :
    e2 a b c d=((p 1 a b c d)^2-p 2 a b c d)/2 := by unfold e2 p; ring
private theorem e3_power (a b c d : ℚ) :
    e3 a b c d=((p 1 a b c d)^3-3*p 1 a b c d*p 2 a b c d+2*p 3 a b c d)/6 := by
  unfold e3 p
  ring
private theorem e4_power (a b c d : ℚ) :
    e4 a b c d=((p 1 a b c d)^4-6*(p 1 a b c d)^2*p 2 a b c d+
      3*(p 2 a b c d)^2+8*p 1 a b c d*p 3 a b c d-6*p 4 a b c d)/24 := by
  unfold e4 p
  ring

private def rootPoly (a b c d : ℚ) : ℚ[X] :=
  (X-C a)*(X-C b)*(X-C c)*(X-C d)

private theorem rootPoly_expansion (a b c d : ℚ) :
    rootPoly a b c d=X^4-C (p 1 a b c d)*X^3+
      C (e2 a b c d)*X^2-C (e3 a b c d)*X+C (e4 a b c d) := by
  unfold rootPoly p e2 e3 e4
  simp only [pow_one,map_add,map_mul]
  ring

/-- The exact physical-derived cubic leading-jet expression together
with total excess determines all four padded excess slots as a
multiset. This consumes the literal noncap coefficient log weights
and the multiplicative jet identity. It is the algebraic recovery
step, not an assertion that the full physical leading-coefficient
attachment has already been formalized. -/
theorem four_slot_physical_jet_identification
    (a b c d A B C0 D : ℚ)
    (hD : a+b+c+d=A+B+C0+D)
    (hJ : scheduleJet a b c d=scheduleJet A B C0 D) :
    ((([a,b,c,d] : List ℚ) : Multiset ℚ))=((([A,B,C0,D] : List ℚ) : Multiset ℚ)) := by
  have h1:=congrArg log1 hJ
  have h2:=congrArg log2 hJ
  have h3:=congrArg log3 hJ
  simp only [scheduleJet,log1_mul,physical_log1] at h1
  simp only [scheduleJet,log2_mul,physical_log2] at h2
  simp only [scheduleJet,log3_mul,physical_log3] at h3
  have hp1 : p 1 a b c d=p 1 A B C0 D := by simpa [p] using hD
  have hp2 : p 2 a b c d=p 2 A B C0 D := by unfold p; linarith only [hD,h1]
  have hp3 : p 3 a b c d=p 3 A B C0 D := by unfold p at hp2 ⊢; linarith only [hD,hp2,h2]
  have hp4 : p 4 a b c d=p 4 A B C0 D := by unfold p at hp2 hp3 ⊢; linarith only [hD,hp2,hp3,h3]
  have hpoly : rootPoly a b c d=rootPoly A B C0 D := by
    rw [rootPoly_expansion,rootPoly_expansion,e2_power,e2_power,e3_power,e3_power,
      e4_power,e4_power,hp1,hp2,hp3,hp4]
  have hr (w x y z : ℚ) : (rootPoly w x y z).roots=((([w,x,y,z] : List ℚ) : Multiset ℚ)) := by
    have h:=roots_multiset_prod_X_sub_C (((([w,x,y,z] : List ℚ) : Multiset ℚ)))
    simpa [rootPoly,mul_assoc] using h
  rw [←hr a b c d,←hr A B C0 D,hpoly]


/-! The actual top-three attachment, using the exact literal near-diagonal
coefficients and a reflected falling-factorial basis. -/

private def lowFactor : ℕ[X] := 1+2*X+X^4

private theorem lowFactor_coeff (j r : ℕ) (hr : r≤3) :
    (lowFactor^j).coeff r=2^r*j.choose r := by
  induction j generalizing r with
  | zero =>
    cases r <;> simp [coeff_one]
  | succ j ih =>
    rw [pow_succ]
    unfold lowFactor at *
    rw [mul_add,mul_add,mul_one,coeff_add,coeff_add,
      show (1+2*X+X^4 : ℕ[X])^j*(2*X)=
        2*((1+2*X+X^4)^j*X) by ring,
      coeff_ofNat_mul]
    rw [coeff_mul_X_pow',if_neg (by omega : ¬4≤r)]
    cases r with
    | zero =>
      simp [coeff_mul_X_zero,ih 0 (by omega)]
    | succ r =>
      rw [coeff_mul_X,ih (r+1) hr,ih r (by omega),Nat.choose_succ_succ]
      ring

private theorem near_diagonal_raw (j r : ℕ) (hr : r≤3) :
    positiveCoeff j (j+r)=8^j*2^r*j.choose r := by
  unfold positiveCoeff
  rw [show positivePoly=(8*lowFactor)*X by unfold positivePoly lowFactor; ring,
    mul_pow,mul_pow,show j+r=r+j by omega,coeff_mul_X_pow,
    show (8:ℕ[X])^j=((8^j:ℕ):ℕ[X]) by simp,coeff_natCast_mul,lowFactor_coeff j r hr]
  norm_cast
  ring

/-- Exact monic normalization of the literal physical size polynomial. -/
def monicSize (n : ℕ) : ℚ[X] :=
  C ((14/8:ℚ)^n*(n.factorial:ℚ))*actualSizePoly n

theorem monicSize_degree (n : ℕ) :
    (monicSize n).natDegree=n ∧ (monicSize n).Monic := by
  have h := (actual_size_polynomial n).2
  have hscale : ((14/8:ℚ)^n*(n.factorial:ℚ))≠0 := by positivity
  constructor
  · unfold monicSize
    rw [natDegree_C_mul hscale,h.1]
  · unfold monicSize Monic
    rw [leadingCoeff_mul,leadingCoeff_C,h.2,div_pow]
    have h8 : (8:ℚ)^n≠0 := by positivity
    have h14 : (14:ℚ)^n≠0 := by positivity
    have hn : (n.factorial:ℚ)≠0 := by positivity
    field_simp

private def weight (n j : ℕ) : ℚ :=
  (14/8:ℚ)^n*(n.factorial:ℚ)*
    ((positiveCoeff j n:ℚ)/((14:ℚ)^j*(j.factorial:ℚ)))

private def offsetWeight (n r : ℕ) : ℚ :=
  (7/2:ℚ)^r*(n.descFactorial (2*r):ℚ)/(r.factorial:ℚ)

private theorem weight_near_diagonal (n r : ℕ) (hr : r≤3) (hrn : r≤n) :
    weight n (n-r)=offsetWeight n r := by
  have hn : n-r+r=n := Nat.sub_add_cancel hrn
  have hc := near_diagonal_raw (n-r) r hr
  rw [hn] at hc
  have hf := Nat.factorial_mul_descFactorial hrn
  have hg := Nat.descFactorial_eq_factorial_mul_choose (n-r) r
  have hh := Nat.descFactorial_mul_descFactorial (n:=n) (k:=r) (m:=2*r) (by omega : r≤2*r)
  have hh' : 2*r-r=r := by omega
  rw [hh'] at hh
  unfold weight offsetWeight
  rw [hc,div_pow]
  push_cast
  have h8 : (8:ℚ)^n=8^(n-r)*8^r := by rw [←pow_add,hn]
  have h14 : (14:ℚ)^n=14^(n-r)*14^r := by rw [←pow_add,hn]
  rw [h8,h14]
  have hfQ : ((n-r).factorial:ℚ)*(n.descFactorial r:ℚ)=n.factorial := by exact_mod_cast hf
  have hgQ : ((n-r).descFactorial r:ℚ)=(r.factorial:ℚ)*((n-r).choose r:ℚ) := by exact_mod_cast hg
  have hhQ : ((n-r).descFactorial r:ℚ)*(n.descFactorial r:ℚ)=n.descFactorial (2*r) := by exact_mod_cast hh
  rw [←hfQ,←hhQ,hgQ]
  have hpow : (7/2:ℚ)^r=14^r*2^r/8^r := by
    rw [←mul_pow,←div_pow]
    norm_num
  rw [hpow]
  field_simp <;> ring

private def revFall (n : ℕ) : ℚ[X] :=
  reflect n (descPochhammer ℚ n)

private theorem revFall_step (n : ℕ) :
    revFall (n+1)=revFall n*(1-C (n:ℚ)*X) := by
  unfold revFall
  rw [descPochhammer_succ_right,show (n:ℚ[X])=C (n:ℚ) by simp]
  rw [reflect_mul _ _ (F:=n) (G:=1) (by simp) (by
    apply (natDegree_sub_le _ _).trans
    simp)]
  rw [reflect_sub,reflect_one_X,reflect_C]
  simp

private theorem revFall_const_step (n : ℕ) :
    (revFall (n+1)).coeff 0=(revFall n).coeff 0 := by
  rw [revFall_step,mul_sub,mul_one,coeff_sub,
    show revFall n*(C (n:ℚ)*X)=C (n:ℚ)*(revFall n*X) by ring,
    coeff_C_mul,coeff_mul_X_zero,mul_zero,sub_zero]

private theorem revFall_coeff_step (n k : ℕ) :
    (revFall (n+1)).coeff (k+1)=(revFall n).coeff (k+1)-(n:ℚ)*(revFall n).coeff k := by
  rw [revFall_step,mul_sub,mul_one,coeff_sub,
    show revFall n*(C (n:ℚ)*X)=C (n:ℚ)*(revFall n*X) by ring,
    coeff_C_mul,coeff_mul_X]

private theorem revFall_top3 (n : ℕ) :
    (revFall n).coeff 0=1 ∧
    (revFall n).coeff 1= -(n:ℚ)*((n:ℚ)-1)/2 ∧
    (revFall n).coeff 2=(n:ℚ)*((n:ℚ)-1)*((n:ℚ)-2)*(3*(n:ℚ)-1)/24 ∧
    (revFall n).coeff 3= -((n:ℚ)^2)*((n:ℚ)-1)^2*((n:ℚ)-2)*((n:ℚ)-3)/48 := by
  induction n with
  | zero => norm_num [revFall,descPochhammer_zero,coeff_one]
  | succ n ih =>
    rcases ih with ⟨h0,h1,h2,h3⟩
    refine ⟨?_,?_,?_,?_⟩
    · rw [revFall_const_step,h0]
    · rw [revFall_coeff_step n 0,h1,h0,Nat.cast_succ]
      ring
    · rw [revFall_coeff_step n 1,h2,h1,Nat.cast_succ]
      ring
    · rw [revFall_coeff_step n 2,h3,h2,Nat.cast_succ]
      ring

private theorem reflect_falling_shift (n j : ℕ) (hj : j≤n) :
    reflect n (descPochhammer ℚ j)=X^(n-j)*revFall j := by
  have h := reflect_mul (1:ℚ[X]) (descPochhammer ℚ j)
    (F:=n-j) (G:=j) (by simp) (by simp)
  simpa [Nat.sub_add_cancel hj,revFall] using h

private theorem monicSize_sum (n : ℕ) :
    monicSize n=∑ j∈Finset.range (n+1),C (weight n j)*descPochhammer ℚ j := by
  unfold monicSize actualSizePoly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [weight,map_mul]
  ring

private theorem reflect_monicSize_sum (n : ℕ) :
    reflect n (monicSize n)=
      ∑ j∈Finset.range (n+1),C (weight n j)*X^(n-j)*revFall j := by
  rw [monicSize_sum]
  ext k
  simp only [coeff_reflect,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j≤n := by have h:=Finset.mem_range.mp hj; omega
  have h:=congrArg (fun P : ℚ[X]=>P.coeff k)
    (reflect_falling_shift n j hjn)
  simp only [coeff_reflect] at h
  rw [coeff_C_mul,h,show C (weight n j)*X^(n-j)*revFall j=
    C (weight n j)*(X^(n-j)*revFall j) by ring,coeff_C_mul]

private theorem reflected_coeff_sum (n k : ℕ) (hk : k≤3) :
    (reflect n (monicSize n)).coeff k=
      ∑ r∈Finset.range (k+1),offsetWeight n r*(revFall (n-r)).coeff (k-r) := by
  rw [reflect_monicSize_sum,finsetSum_coeff]
  let f (r : ℕ) : ℚ := if r≤k then weight n (n-r)*(revFall (n-r)).coeff (k-r) else 0
  have hrev : (∑ j∈Finset.range (n+1),
      (C (weight n j)*X^(n-j)*revFall j).coeff k)=
      ∑ r∈Finset.range (n+1),f r := by
    apply Finset.sum_bij (fun j _=>n-j)
    · intro j hj
      exact Finset.mem_range.mpr (by omega)
    · intro j hj l hl h
      have hj' := Finset.mem_range.mp hj
      have hl' := Finset.mem_range.mp hl
      omega
    · intro r hr
      have h := Finset.mem_range.mp hr
      exact ⟨n-r,Finset.mem_range.mpr (by omega),by omega⟩
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show C (weight n j)*X^(n-j)*revFall j=
        C (weight n j)*(X^(n-j)*revFall j) by ring,coeff_C_mul,coeff_X_pow_mul']
      unfold f
      have he : n-(n-j)=j := by omega
      rw [he]
      split <;> simp_all
  rw [hrev]
  let g (r : ℕ) : ℚ := offsetWeight n r*(revFall (n-r)).coeff (k-r)
  have hterm (r : ℕ) (hr : r≤k) (hn : r≤n) : f r=g r := by
    simp only [f,g,if_pos hr,weight_near_diagonal n r (hr.trans hk) hn]
  change (∑ r∈Finset.range (n+1),f r)=∑ r∈Finset.range (k+1),g r
  by_cases hkn : k≤n
  · rw [←Finset.sum_subset (Finset.range_subset_range.mpr (by omega : k+1≤n+1))
      (fun r hr hn=>show f r=0 by
        unfold f
        rw [if_neg (by simp only [Finset.mem_range] at hn; omega)])]
    exact Finset.sum_congr rfl (fun r hr=>hterm r (by have h:=Finset.mem_range.mp hr; omega) (by have h:=Finset.mem_range.mp hr; omega))
  · rw [←Finset.sum_subset (Finset.range_subset_range.mpr (by omega : n+1≤k+1))
      (fun r hr hn=>show g r=0 by
        have hlt : n<r := by simp only [Finset.mem_range] at hn; omega
        have hz : n.descFactorial (2*r)=0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [g,offsetWeight,hz])]
    exact Finset.sum_congr rfl (fun r hr=>hterm r (by have h:=Finset.mem_range.mp hr; omega) (by have h:=Finset.mem_range.mp hr; omega))

private theorem cast_descFactorial_fall (n r : ℕ) :
    (n.descFactorial r:ℚ)=fall (n:ℚ) r := by
  rw [←descPochhammer_eval_eq_descFactorial ℚ n r,
    descPochhammer_eval_eq_prod_range]
  rfl

private theorem revFall_c0 (n : ℕ) : (revFall n).coeff 0=1 := (revFall_top3 n).1
private theorem revFall_c1 (n : ℕ) :
    (revFall n).coeff 1= -(n:ℚ)*((n:ℚ)-1)/2 := (revFall_top3 n).2.1
private theorem revFall_c2 (n : ℕ) :
    (revFall n).coeff 2=(n:ℚ)*((n:ℚ)-1)*((n:ℚ)-2)*(3*(n:ℚ)-1)/24 :=
  (revFall_top3 n).2.2.1
private theorem revFall_c3 (n : ℕ) :
    (revFall n).coeff 3= -((n:ℚ)^2)*((n:ℚ)-1)^2*((n:ℚ)-2)*((n:ℚ)-3)/48 :=
  (revFall_top3 n).2.2.2

def polyJet (P : ℚ[X]) : CubicJet :=
  ⟨P.coeff 1,P.coeff 2,P.coeff 3⟩

private theorem reflect_monic_c1 (n : ℕ) :
    (reflect n (monicSize n)).coeff 1=(physicalLeadingJet (n:ℚ)).a := by
  rw [reflected_coeff_sum n 1 (by omega)]
  by_cases hn : 3≤n
  · have hn1 : 1≤n := by omega
    norm_num [Finset.sum_range_succ,Finset.prod_range_succ,offsetWeight,cast_descFactorial_fall,revFall_c0,revFall_c1,
      Nat.cast_sub hn1,physicalLeadingJet,literal_log_weights.1,fall] <;> ring
  · interval_cases n <;>
      norm_num [Finset.sum_range_succ,Finset.prod_range_succ,offsetWeight,cast_descFactorial_fall,revFall_c0,revFall_c1,
        physicalLeadingJet,literal_log_weights.1,fall]

private theorem reflect_monic_c2 (n : ℕ) :
    (reflect n (monicSize n)).coeff 2=(physicalLeadingJet (n:ℚ)).b := by
  rw [reflected_coeff_sum n 2 (by omega)]
  by_cases hn : 3≤n
  · have hn1 : 1≤n := by omega
    have hn2 : 2≤n := by omega
    norm_num [Finset.sum_range_succ,Finset.prod_range_succ,offsetWeight,cast_descFactorial_fall,
      revFall_c0,revFall_c1,revFall_c2,Nat.cast_sub hn1,Nat.cast_sub hn2,
      physicalLeadingJet,literal_log_weights.1,literal_log_weights.2.1,fall] <;> ring
  · interval_cases n <;>
      norm_num [Finset.sum_range_succ,Finset.prod_range_succ,offsetWeight,cast_descFactorial_fall,
        revFall_c0,revFall_c1,revFall_c2,
        physicalLeadingJet,literal_log_weights.1,literal_log_weights.2.1,fall]

private theorem reflect_monic_c3 (n : ℕ) :
    (reflect n (monicSize n)).coeff 3=(physicalLeadingJet (n:ℚ)).c := by
  rw [reflected_coeff_sum n 3 (by omega)]
  by_cases hn : 3≤n
  · have hn1 : 1≤n := by omega
    have hn2 : 2≤n := by omega
    norm_num [Finset.sum_range_succ,Finset.prod_range_succ,offsetWeight,cast_descFactorial_fall,
      revFall_c0,revFall_c1,revFall_c2,revFall_c3,
      Nat.cast_sub hn1,Nat.cast_sub hn2,Nat.cast_sub hn,
      physicalLeadingJet,literal_log_weights.1,literal_log_weights.2.1,literal_log_weights.2.2,
      fall] <;> ring
  · interval_cases n <;>
      norm_num [Finset.sum_range_succ,Finset.prod_range_succ,offsetWeight,cast_descFactorial_fall,
        revFall_c0,revFall_c1,revFall_c2,revFall_c3,
        physicalLeadingJet,literal_log_weights.1,literal_log_weights.2.1,literal_log_weights.2.2,
        fall]

/-- Exact attachment of all three physical leading-jet terms to the
actual monic normalized size polynomial, at every nonnegative excess.
The literal X^5 coefficient contributes only beyond these top three
terms; the near-diagonal raw coefficients and reflected falling
factorials prove the equality without approximating a series. -/
theorem actual_monic_reverse_jet (n : ℕ) :
    polyJet (monicSize n).reverse=physicalLeadingJet (n:ℚ) := by
  unfold polyJet reverse
  rw [(monicSize_degree n).1,reflect_monic_c1 n,reflect_monic_c2 n,reflect_monic_c3 n]

private theorem polyJet_mul (P Q : ℚ[X]) (hP : P.coeff 0=1) (hQ : Q.coeff 0=1) :
    polyJet (P*Q)=jetMul (polyJet P) (polyJet Q) := by
  have hA : Finset.antidiagonal (1:ℕ)={(0,1),(1,0)} := by decide
  have hB : Finset.antidiagonal (2:ℕ)={(0,2),(1,1),(2,0)} := by decide
  have hC : Finset.antidiagonal (3:ℕ)={(0,3),(1,2),(2,1),(3,0)} := by decide
  unfold polyJet jetMul
  congr 1 <;> rw [coeff_mul] <;> simp [hA,hB,hC,hP,hQ] <;> ring

private theorem reverse_monic_const (n : ℕ) :
    (monicSize n).reverse.coeff 0=1 := by
  rw [coeff_zero_reverse]
  exact (monicSize_degree n).2.leadingCoeff

def actualFour (a b c d : ℕ) : ℚ[X] :=
  monicSize a*monicSize b*monicSize c*monicSize d

private theorem actualFour_jet (a b c d : ℕ) :
    polyJet (actualFour a b c d).reverse=scheduleJet (a:ℚ) (b:ℚ) (c:ℚ) (d:ℚ) := by
  unfold actualFour scheduleJet
  simp only [reverse_mul_of_domain]
  rw [polyJet_mul,polyJet_mul,polyJet_mul] <;>
    simp [actual_monic_reverse_jet,reverse_monic_const,mul_coeff_zero,
      (monicSize_degree a).2.leadingCoeff,(monicSize_degree b).2.leadingCoeff,
      (monicSize_degree c).2.leadingCoeff,(monicSize_degree d).2.leadingCoeff]

/-- Actual polynomial factor identification for at most four positive
draws, padded with zero excess. Equal monic literal normalizer
products and equal total excess force equality of padded multisets.
This consumes the full actual leading-jet attachment above. -/
theorem actual_four_slot_polynomial_identification (a b c d A B C0 D : ℕ)
    (hD : a+b+c+d=A+B+C0+D)
    (hP : actualFour a b c d=actualFour A B C0 D) :
    ((([a,b,c,d] : List ℕ):Multiset ℕ))=(([A,B,C0,D] : List ℕ):Multiset ℕ) := by
  have hJ:=congrArg (fun P : ℚ[X]=>polyJet P.reverse) hP
  rw [actualFour_jet,actualFour_jet] at hJ
  have hDq : (a:ℚ)+b+c+d=(A:ℚ)+B+C0+D := by exact_mod_cast hD
  have hM:=four_slot_physical_jet_identification (a:ℚ) (b:ℚ) (c:ℚ) (d:ℚ)
    (A:ℚ) (B:ℚ) (C0:ℚ) (D:ℚ) hDq hJ
  apply Multiset.map_injective (f:=fun x : ℕ =>(x:ℚ)) (by
    intro x y h
    change (x:ℚ)=(y:ℚ) at h
    exact_mod_cast h)
  simpa using hM

#print axioms four_slot_physical_jet_identification
#print axioms actual_monic_reverse_jet
#print axioms actual_four_slot_polynomial_identification
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalScheduleJet

/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf
   mirror-E: none(waiver:fixed-original-four-source-chart)
   anchors: []
   utility: none
   digest: A two-spinor companion makes one half exactly feasible with rank-one calibrated slack in the original latitude chart. -/
import D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped ComplexConjugate BigOperators
namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf
open D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic
local notation "cc" => starRingEnd ℂ
local notation "I" => Complex.I
noncomputable section
private def A (a r : ℝ) (u k : ℂ) : F → ℂ := ![cc u, 0, -I*u*a, u*r*k]
private def D (a r : ℝ) (u k : ℂ) : F → ℂ := ![0,-I*cc u*k,-I*u*r,-u*a*k]
private def C (a r : ℝ) (u k : ℂ) : F → F → ℂ :=
 ![![1,0,-I*a*u^2,r*k*u^2],
   ![0,1,r*(cc k)*u^2,-I*a*u^2],
   ![I*a*(cc u)^2,r*k*(cc u)^2,1,0],
   ![r*(cc k)*(cc u)^2,I*a*(cc u)^2,0,1]]
private theorem comp_eq (a r : ℝ) (u k : ℂ)
    (hu : cc u*u=1) (hk : cc k*k=1) (ha : (a:ℂ)^2+(r:ℂ)^2=1) (i j : F) :
    comp (A a r u k) (D a r u k) i j=C a r u k i j := by
  have hii : I*I = -1 := Complex.I_mul_I
  fin_cases i <;> fin_cases j <;>
    simp [comp,A,D,C,map_mul,Complex.conj_I] <;>
    grind

private def src (s : ℝ) (G : ℂ) : F → F → ℂ :=
 ![![1,cc G,s,G], ![G,1,cc G,s], ![s,G,1,cc G], ![cc G,s,G,1]]
private def out (u : ℂ) : F → ℂ := ![u^2,-u^2,-(cc u)^2,(cc u)^2]
set_option maxHeartbeats 2000000 in
private theorem cal_eq (s a r : ℝ) (G u k : ℂ)
    (hu : cc u*u=1)
    (hlo : u^2-(cc u)^2=4*I*(s:ℂ)^2*a)
    (hhi : u^2+(cc u)^2=2*(1+(s:ℂ)^2)*r)
    (hh : 2*G^2*k=1+(s:ℂ)^2)
    (hH : 2*(cc G)^2*(cc k)=1+(s:ℂ)^2)
    (i j : F) :
    2*(src s G i j)^2*(C a r u k i j) - (if i=j then 1 else 0) - 1/2
      = out u i * cc (out u j)/2 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [src,C,out,map_mul,map_pow] <;>
    grind

private theorem two_sq_eq (s a r : ℝ) (ha : a^2+r^2=1)
    (h : a^2*(1+2*s^2-3*s^4)=s^2*(2+s^2)) :
    ((1+s^2)*r)^2 + (2*s^2*a)^2=1 := by
  linear_combination (1+s^2)^2 * ha - h

private theorem reals (s : ℝ) (hs2 : s^2≤1/2) :
    ∃ a r : ℝ, 0≤a ∧ 0≤r ∧ a^2+r^2=1 ∧
      ((1+s^2)*r)^2 + (2*s^2*a)^2=1 := by
  let Dn := (1-s^2)*(1+3*s^2)
  have hD : 0<Dn := by
    dsimp [Dn]
    exact mul_pos (by linarith) (by positivity)
  let A2 := s^2*(2+s^2)/Dn
  have hA : 0≤A2 := by positivity
  have hh : s^2*(2+s^2)≤Dn := by
    dsimp [Dn]
    have hz : 0 ≤ (1-2*s^2)*(1+2*s^2) := mul_nonneg (by linarith) (by positivity)
    nlinarith only [hz]
  have hA1 : A2≤1 := (div_le_one hD).2 hh
  let a := Real.sqrt A2
  let r := Real.sqrt (1-A2)
  have haa : a^2=A2 := Real.sq_sqrt hA
  have hrr : r^2=1-A2 := Real.sq_sqrt (sub_nonneg.mpr hA1)
  have hsums : a^2+r^2=1 := by rw [haa,hrr]; ring
  refine ⟨a,r,Real.sqrt_nonneg _,Real.sqrt_nonneg _,hsums,two_sq_eq s a r hsums ?_⟩
  rw [haa]
  unfold A2 Dn
  have hb : 1-s^2 ≠ 0 := by linarith
  have hc : 1+3*s^2 ≠ 0 := by positivity
  field_simp
  ring

private theorem halfPhase (c d : ℝ) (hc : 0≤c) (hd : 0≤d) (h : c^2+d^2=1) :
    ∃ u : ℂ, cc u*u=1 ∧ u^2-(cc u)^2=2*I*d ∧ u^2+(cc u)^2=2*c := by
  have hc1 : c≤1 := by nlinarith [sq_nonneg d,sq_nonneg (c-1)]
  let x := Real.sqrt ((1+c)/2)
  let y := Real.sqrt ((1-c)/2)
  have hx : x^2=(1+c)/2 := Real.sq_sqrt (by linarith)
  have hy : y^2=(1-c)/2 := Real.sq_sqrt (by linarith)
  have hxy0 : 0≤2*x*y := by positivity
  have hsq : (2*x*y)^2=d^2 := by
    rw [mul_pow,mul_pow,hx,hy]
    nlinarith only [h]
  have hxy : 2*x*y=d := by
    nlinarith only [hsq,hxy0,hd,sq_nonneg (2*x*y-d)]
  refine ⟨⟨x,y⟩, ?_, ?_, ?_⟩ <;>
    apply Complex.ext <;>
    simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    nlinarith only [hx,hy,hxy]

private def G (s : ℝ) : ℂ := (((1+s)/2:ℝ):ℂ)+I*(((1-s)/2:ℝ):ℂ)
private theorem transport (s : ℝ) :
    ∃ k : ℂ, cc k*k=1 ∧ 2*(G s)^2*k=1+(s:ℂ)^2 ∧
      2*(cc (G s))^2*(cc k)=1+(s:ℂ)^2 := by
  let g := G s
  have h2 : cc (2:ℂ)=2 := by exact map_ofNat (cc) 2
  have hprod : 2*g*(cc g)=1+(s:ℂ)^2 := by
    simp [g,G,map_add,map_mul,Complex.conj_I,h2]
    have hii : I^2 = -1 := Complex.I_sq
    linear_combination -((1-(s:ℂ))/2)^2*2*hii
  have h1 : (1:ℂ)+(s:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show (1:ℝ)+s^2≠0 by positivity)
  have hg : g≠0 := by
    intro h
    apply h1
    rw [←hprod,h,mul_zero,zero_mul]
  have hcg : cc g≠0 := (map_ne_zero (cc)).2 hg
  let k := cc g/g
  refine ⟨k, ?_, ?_, ?_⟩
  · simp [k]
    field_simp
  · change 2*g^2*(cc g/g)=_
    field_simp
    linear_combination hprod
  · have hz : 2*g^2*k=1+(s:ℂ)^2 := by
      unfold k
      field_simp
      linear_combination hprod
    have h := congrArg (cc) hz
    simpa [g,h2,map_mul,map_pow,map_add] using h

private theorem source_eq (s : ℝ) (i j : F) : source ((1-s)/2) i j = src s (G s) i j := by
  have h2 : cc (2:ℂ)=2 := by exact map_ofNat (cc) 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [source,phase,src,G,h2,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im] <;> ring

private theorem outer_positive (v : F → ℂ) : Positive (fun i j => v i * cc (v j)/2) := by
  intro z
  let p := ∑ i:F, cc (z i)*v i
  have h : test (fun i j => v i * cc (v j)/2) z=p*(cc p)/2 := by
    unfold test p
    simp only [map_sum,map_mul,Complex.conj_conj,div_eq_mul_inv]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h]
  norm_num [Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith only [sq_nonneg p.re,sq_nonneg p.im]

/-- The original rank-two companion has unit sites and rank-one calibrated slack at one half. -/
theorem rank_one_half_certificate (s : ℝ) (hs2 : s^2≤1/2) :
    ∃ A D z : F → ℂ, (∀ i, comp A D i i=1) ∧ (∀ i, cc (z i)*z i=1) ∧
      calibrated ((1-s)/2) (1/2) (comp A D) =
        (fun i j => z i*cc (z j)/2) := by
  obtain ⟨a,r,ha,hr,hu,h⟩ := reals s hs2
  obtain ⟨u,hu1,hu2,hu3⟩ := halfPhase ((1+s^2)*r) (2*s^2*a)
    (by positivity) (by positivity) h
  have hi : u^2-(cc u)^2=4*I*(s:ℂ)^2*a := by
    rw [hu2]; push_cast; ring
  have hj : u^2+(cc u)^2=2*(1+(s:ℂ)^2)*r := by
    rw [hu3]; push_cast; ring
  have ha' : (a:ℂ)^2+(r:ℂ)^2=1 := by exact_mod_cast hu
  obtain ⟨k,hk,hK,hk'⟩ := transport s
  refine ⟨A a r u k, D a r u k, out u, ?_, ?_, ?_⟩
  · intro i
    rw [comp_eq a r u k hu1 hk ha']
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> simp [out,map_pow] <;> grind
  · funext i j
    unfold calibrated
    rw [source_eq s i j, comp_eq a r u k hu1 hk ha']
    norm_num only [show (1-(1/2:ℝ))=1/2 by norm_num, Complex.ofReal_div,
      Complex.ofReal_ofNat,Complex.ofReal_one]
    exact cal_eq s a r (G s) u k hu1 hi hj hK hk' i j

/-- Exact half feasibility for the original four-source latitude. -/
theorem rank_two_exact_half (s : ℝ) (hs2 : s^2≤1/2) : physical ((1-s)/2) (1/2) := by
  obtain ⟨A,D,z,hdiag,_,hcal⟩ := rank_one_half_certificate s hs2
  exact ⟨A,D,hdiag,hcal.symm ▸ outer_positive z⟩

#print axioms rank_one_half_certificate
#print axioms rank_two_exact_half

private def wA0 : F → ℂ := ![⟨(18715/19373),(-4968/19373)⟩,⟨(959/18085),(-138/18085)⟩,⟨(3763/34325),(-22356/34325)⟩,⟨(1895/2866),(-1035/2866)⟩]
private def wA1 : F → ℂ := ![⟨(552/19373),(-276/19373)⟩,⟨(-2622/3617),(-2484/3617)⟩,⟨(4416/34325),(-25392/34325)⟩,⟨(-1725/2866),(759/2866)⟩]
private def LWeight0 : ℝ := (99/200)
private def LWeight1 : ℝ := (12148122025127493/540111543875626910)
private def LWeight2 : ℝ := (5788046296312675743736/572519428127664143789925)
private def LWeight3 : ℝ := (12924600079991014330062327463/8557696368697550544236660330880)
private def LDL0 : F → ℂ := ![⟨1,0⟩,⟨(-748120469/770793551),(86270710/770793551)⟩,⟨(-1922772121/2633313771),(183331344/292590419)⟩,⟨(210173274/305376599),(-652368125/916129797)⟩]
private def LDL1 : F → ℂ := ![⟨0,0⟩,⟨1,0⟩,⟨(-80779358978241002917/83396857702500239445),(-41389171650257618429/83396857702500239445)⟩,⟨(34794550281267599143/69633035448030789876),(5911759399714588273/23211011816010263292)⟩]
private def LDL2 : F → ℂ := ![⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨(-983249814109740648070661/4147135171308032170386844),(220055857846473931072639/1144037288636698529761888)⟩]
private def LDL3 : F → ℂ := ![⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩]

private def wouter (w : ℝ) (v : F → ℂ) (i j : F) : ℂ := (w:ℂ)*(v i*cc (v j)/2)
private def witnessLDL : F → F → ℂ := fun i j =>
  wouter (2*LWeight0) LDL0 i j + wouter (2*LWeight1) LDL1 i j +
    wouter (2*LWeight2) LDL2 i j + wouter (2*LWeight3) LDL3 i j

private theorem weighted_positive (w : ℝ) (hw : 0≤w) (v : F → ℂ) :
    Positive (wouter w v) := by
  intro x
  have hf : test (wouter w v) x = (w:ℂ)*test (fun i j => v i*cc (v j)/2) x := by
    unfold test
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    unfold wouter
    ring
  rw [hf]
  simpa [Complex.mul_re] using mul_nonneg hw (outer_positive v x)

private theorem positive_add' {p q : F → F → ℂ} (hp : Positive p) (hq : Positive q) :
    Positive (fun i j => p i j+q i j) := by
  intro x
  have h : test (fun i j => p i j+q i j) x = test p x+test q x := by
    simp [test, mul_add, add_mul, Finset.sum_add_distrib]
  rw [h, Complex.add_re]
  exact add_nonneg (hp x) (hq x)

set_option maxHeartbeats 3000000 in
private theorem witness_ldl_eq : calibrated (1/4) (99/200) (comp wA0 wA1) = witnessLDL := by
  funext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [calibrated,source,phase,comp,wA0,wA1,witnessLDL,wouter,LWeight0,LWeight1,
      LWeight2,LWeight3,LDL0,LDL1,LDL2,LDL3,Complex.mul_re,Complex.mul_im,Complex.conj_re,
      Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.div_re,Complex.div_im,Complex.normSq_apply,pow_two]

/-- The large latitude interval has a strictly sub-half feasible point. -/
theorem quarter_latitude_below_half : physical (1/4) (99/200) := by
  refine ⟨wA0,wA1, ?_, ?_⟩
  · intro i
    fin_cases i <;> apply Complex.ext <;>
      norm_num [comp,wA0,wA1,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
        Complex.add_re,Complex.add_im]
  · rw [witness_ldl_eq]
    exact positive_add' (positive_add' (positive_add'
      (weighted_positive _ (by norm_num [LWeight0]) LDL0)
      (weighted_positive _ (by norm_num [LWeight1]) LDL1))
      (weighted_positive _ (by norm_num [LWeight2]) LDL2))
      (weighted_positive _ (by norm_num [LWeight3]) LDL3)

#print axioms quarter_latitude_below_half

end
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf.LatitudeBudget

/-- Pullback of the Hadamard-pair cross entries preserves energy up to scale. -/
theorem cross_energy (s : ℝ) (m d : ℂ) :
    Complex.normSq ((2*(s:ℂ))*m-Complex.I*(1-(s:ℂ)^2)*d) +
    Complex.normSq ((2*(s:ℂ))*d-Complex.I*(1-(s:ℂ)^2)*m) =
      (1+s^2)^2*(Complex.normSq m+Complex.normSq d) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    pow_two]
  norm_num [show (2:ℂ) = (1:ℂ)+1 by norm_num, Complex.add_re, Complex.add_im]
  <;> ring

/-- Any competitive companion obeys the one-sided phase projection. -/
theorem competitive_phase (s r δ m d l : ℝ)
    (hs : s^2 ≤ 1) (hd : d ≤ 1-r) (hl : 1+δ-l ≤ -δ+2*s^2*r)
    (he : l=2*s*m+(1-s^2)*d) :
    s^2+2*δ+(1-3*s^2)*r ≤ 2*s*m := by
  have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hd)
  rw [he] at hl
  nlinarith only [h,hl]

/-- A cubic, rather than quadratic, deficit bound from the two Gram sectors. -/
theorem cubic_deficit (s r δ m : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1/3) (hm : m ≤ 1+r)
    (hr : δ ≤ 2*s^2*r) (hp : s^2+2*δ+(1-3*s^2)*r ≤ 2*s*m) :
    (1-s)^2*δ ≤ 2*s^3*(2-s) := by
  have hmul := mul_nonneg hs (sub_nonneg.mpr hm)
  have hc : 0 ≤ 1-2*s-3*s^2 := by
    have hs'' : 0 ≤ (1+s)*(1-3*s) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hs'']
  have h₁ : 2*δ+(1-2*s-3*s^2)*r ≤ 2*s-s^2 := by
    nlinarith only [hmul,hp]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*s^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hr hc
  nlinarith only [h₂,h₃]

/-- Saturation in both rank-one diagonal blocks is impossible away from balance. -/
theorem unsaturated_cross (s r q : ℝ)
    (hs : 0 < s) (hs' : s ≤ 1/2) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : (1+s^2)^2*q ≤ 2+8*s^4*r^2) : q < 2 := by
  by_contra! hq
  have hg := mul_le_mul_of_nonneg_left hq (sq_nonneg (1+s^2))
  have hs₂ : 0 < s^2 := by positivity
  have hs₄ : s^2 ≤ 1/4 := by
    have hm := mul_nonneg (show 0 ≤ 1/2-s by linarith) (show 0 ≤ 1/2+s by linarith)
    nlinarith only [hm]
  have hr₂ : r^2 ≤ 1 := by
    have hr₃ := mul_nonneg (show 0 ≤ 1-r by linarith) (show 0 ≤ 1+r by linarith)
    nlinarith only [hr₃]
  have hx := mul_le_mul_of_nonneg_left hr₂ (show 0 ≤ 8*s^4 by positivity)
  have hy := mul_le_mul_of_nonneg_left hs₄ (show 0 ≤ s^2 by positivity)
  nlinarith only [h,hg,hx,hy,hs₂]
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf.LatitudeBudget

#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf.LatitudeBudget.cross_energy
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf.LatitudeBudget.competitive_phase
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf.LatitudeBudget.cubic_deficit
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf.LatitudeBudget.unsaturated_cross

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf.LatitudeRankTwoDescent
open scoped ComplexConjugate

theorem gram_schur (a b : ℝ) (k M Y : ℂ) :
    a*(b*Complex.normSq M+a*Complex.normSq Y-2*(conj M*k*Y).re) -
      (a*b-Complex.normSq k)*Complex.normSq M =
      Complex.normSq ((a:ℂ)*Y-conj k*M) := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem mixed_rank_real (M k D : ℂ) (hk : k.re=0) :
    (conj M*k*D).re = -k.im*(conj M*D).im := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hk]
  ring

theorem phase_recovery (s : ℝ) (M D : ℂ) :
    (conj M*((2*(s:ℂ))*M-Complex.I*(1-(s:ℂ)^2)*D)).re =
      2*s*Complex.normSq M+(1-s^2)*(conj M*D).im := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, pow_two]
  norm_num [show (2:ℂ) = (1:ℂ)+1 by norm_num, Complex.add_re, Complex.add_im]
  ring

theorem quadratic_close (s w A B : ℝ)
    (h : w^2 ≤ A*s^2+B*s*w) : w^2 ≤ (2*A+B^2)*s^2 := by
  nlinarith only [h, sq_nonneg (w-B*s)]

#print axioms gram_schur
#print axioms mixed_rank_real
#print axioms phase_recovery
#print axioms quadratic_close
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf.LatitudeRankTwoDescent

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf.LatitudeDualSchur
noncomputable section

/-- Determinant of the real symmetric matrix with diagonal `a,b,c` and upper entries `d,e,f`. -/
def dualDet (a b c d e f : ℝ) : ℝ :=
  a*b*c + 2*d*e*f - a*f^2 - b*e^2 - c*d^2

/-- Quadratic form of the same symmetric matrix. -/
def dualForm (a b c d e f x y z : ℝ) : ℝ :=
  a*x^2 + b*y^2 + c*z^2 + 2*d*x*y + 2*e*x*z + 2*f*y*z

/-- Elimination identity for the first two Schur pivots; there is no square root. -/
theorem dual_schur_scaled_identity (a b c d e f x y z : ℝ)
    (ha : a ≠ 0) (hp : a*b-d^2 ≠ 0) :
    dualForm a b c d e f x y z =
      (a*x+d*y+e*z)^2/a +
      ((a*b-d^2)*y+(a*f-d*e)*z)^2/(a*(a*b-d^2)) +
      dualDet a b c d e f*z^2/(a*b-d^2) := by
  unfold dualForm dualDet
  field_simp
  ring

/-- Strictly positive leading minors give a nonnegative quadratic form. -/
theorem dual_schur_nonneg (a b c d e f : ℝ)
    (ha : 0 < a) (hp : 0 < a*b-d^2) (ht : 0 ≤ dualDet a b c d e f) (x y z : ℝ) :
    0 ≤ dualForm a b c d e f x y z := by
  rw [dual_schur_scaled_identity a b c d e f x y z ha.ne' hp.ne']
  positivity

/-- A negative common diagonal shift exposes a certified quadratic gap.
The trace and second coefficient hypotheses bound the determinant lost to the shift. -/
theorem dual_shifted_schur_gap (a b c d e f g : ℝ)
    (ha : g < a)
    (hp : g*(a+b) < a*b-d^2)
    (hh : g ≤ a+b+c)
    (ht : g*(a*b+a*c+b*c-d^2-e^2-f^2) ≤ dualDet a b c d e f)
    (x y z : ℝ) :
    g*(x^2+y^2+z^2) ≤ dualForm a b c d e f x y z := by
  have hminor : 0 < (a-g)*(b-g)-d^2 := by
    nlinarith [sq_nonneg g]
  have hdet : 0 ≤ dualDet (a-g) (b-g) (c-g) d e f := by
    have hrem : 0 ≤ g^2*(a+b+c-g) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hh)
    unfold dualDet at ht ⊢
    nlinarith only [ht, hrem]
  have hc := dual_schur_nonneg (a-g) (b-g) (c-g) d e f (sub_pos.mpr ha) hminor hdet x y z
  unfold dualForm at hc ⊢
  nlinarith only [hc]


/-- A determinant lower of order two and two order-zero pivots yield a squared-scale
dual gap, with explicit constants and no appeal to spectral perturbation. -/
theorem dual_schur_sq_gap (a b c d e f s κ A P D B : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hκ : 0 < κ) (hB : 0 ≤ B)
    (ha : A ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (haB : a ≤ B) (hbB : b ≤ B) (hcB : c ≤ B)
    (hp : P ≤ a*b-d^2) (hd : D*s^2 ≤ dualDet a b c d e f)
    (hA : 2*κ ≤ A) (hP : 4*κ*B < P) (hD : 3*κ*B^2 ≤ D)
    (x y z : ℝ) :
    κ*s^2*(x^2+y^2+z^2) ≤ dualForm a b c d e f x y z := by
  have hg0 : 0 ≤ κ*s^2 := by positivity
  have hs2 : s^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ 1+s by positivity)]
  have hgκ : κ*s^2 ≤ κ := by nlinarith only [mul_le_mul_of_nonneg_left hs2 hκ.le]
  have hag : κ*s^2 < a := by linarith
  have ha0 : 0 ≤ a := hg0.trans hag.le
  have hab : a+b ≤ 2*B := by linarith
  have hminor : κ*s^2*(a+b) < a*b-d^2 :=
    lt_of_le_of_lt (show κ*s^2*(a+b) ≤ 4*κ*B by
      have h := mul_le_mul hgκ hab (add_nonneg ha0 hb) hκ.le
      nlinarith only [h, mul_nonneg hκ.le hB]) (hP.trans_le hp)
  have htrace : κ*s^2 ≤ a+b+c := by linarith
  have hab2 : a*b ≤ B^2 := by
    nlinarith only [mul_le_mul haB hbB hb hB]
  have hac2 : a*c ≤ B^2 := by
    nlinarith only [mul_le_mul haB hcB hc hB]
  have hbc2 : b*c ≤ B^2 := by
    nlinarith only [mul_le_mul hbB hcB hc hB]
  have hcoef : a*b+a*c+b*c-d^2-e^2-f^2 ≤ 3*B^2 := by
    linarith only [hab2, hac2, hbc2, sq_nonneg d, sq_nonneg e, sq_nonneg f]
  have hdet := calc
    κ*s^2*(a*b+a*c+b*c-d^2-e^2-f^2) ≤ κ*s^2*(3*B^2) :=
      mul_le_mul_of_nonneg_left hcoef hg0
    _ = (3*κ*B^2)*s^2 := by ring
    _ ≤ D*s^2 := mul_le_mul_of_nonneg_right hD (sq_nonneg s)
    _ ≤ dualDet a b c d e f := hd
  exact dual_shifted_schur_gap a b c d e f (κ*s^2) hag hminor htrace hdet x y z

/-- In the strict-basin proof, the projected signal lower of order two and the inverse
dual gap of order two combine to a fourth-order excluded distance. Here `R` is a
nonnegative size for the projected PSD residual, `E` bounds the Taylor remainder,
and `H` bounds the stationary dual pairing from above by `H * d²`. -/
theorem strict_basin_quartic_distance (s d k g E H R Q : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hg : 0 < g)
    (hd : 0 < d) (hE : 0 ≤ E)
    (hproj : k*s^2*d ≤ Q) (htaylor : Q ≤ R+E*d^2)
    (hdual : g*s^2*R ≤ H*d^2) :
    k*g*s^4 ≤ (H+g*E)*d := by
  have hprod : 0 ≤ g*s^2 := by positivity
  have hh := mul_le_mul_of_nonneg_left (hproj.trans htaylor) hprod
  have hse : g*s^2*E ≤ g*E := by
    have hs2 : s^2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ 1+s by positivity)]
    have hw := mul_le_mul_of_nonneg_right hs2 (mul_nonneg hg.le hE)
    nlinarith only [hw]
  have hjel := mul_le_mul_of_nonneg_right hse (sq_nonneg d)
  apply (le_of_mul_le_mul_right _ hd)
  nlinarith only [hh, hdual, hjel]

/-- Once the localization is of fifth order, any nonzero competitor contradicts
the fourth-order distance exclusion whenever the explicit linear scale is small. -/
theorem strict_basin_consume_localization (s d K U B : ℝ)
    (hs : 0 < s) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hsmall : B*U*s < K) (hnear : d ≤ U*s^5)
    (houtside : 0 < d → K*s^4 ≤ B*d) : d = 0 := by
  by_contra hn
  have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hn)
  have ha := (houtside hpos).trans (mul_le_mul_of_nonneg_left hnear hB)
  have hb := mul_lt_mul_of_pos_right hsmall (pow_pos hs 4)
  nlinarith only [ha, hb]


/-- The signed maximal-minor vector built by the latitude dual replay annihilates
each of its five literal stationarity equations, before Taylor truncation. -/
theorem signed_maximal_minors_stationary (m : Matrix (Fin 5) (Fin 6) ℝ)
    (i : Fin 5) :
    ∑ j : Fin 6, m i j * ((-1 : ℝ)^(j : ℕ) * (m.submatrix id j.succAbove).det) = 0 := by
  let z : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of (Matrix.vecCons (m i) m)
  have z0 : z 0 = m i := rfl
  have zs (k : Fin 5) : z k.succ = m k := by
    change Matrix.vecCons (m i) m k.succ = m k
    exact Matrix.cons_val_succ _ _ _
  have hz : z.det = 0 := Matrix.det_zero_of_row_eq (i := 0) (j := i.succ)
    (Fin.succ_ne_zero i).symm (z0.trans (zs i).symm)
  calc
    _ = z.det := by
      rw [Matrix.det_succ_row_zero]
      apply Finset.sum_congr rfl
      intro j _
      have hzj : z.submatrix Fin.succ j.succAbove = m.submatrix id j.succAbove := by
        ext p q
        simp [Matrix.submatrix_apply, zs]
      rw [hzj, z0]
      ring
    _ = 0 := hz

/-- Dividing the actual maximal-minor vector by a common nonzero scale keeps every
literal stationarity equation. The analytic proof uses the scale `s³`. -/
theorem signed_maximal_minors_scaled_stationary (m : Matrix (Fin 5) (Fin 6) ℝ)
    (i : Fin 5) (g : ℝ) :
    ∑ j : Fin 6, m i j * (((-1 : ℝ)^(j : ℕ) * (m.submatrix id j.succAbove).det)/g) = 0 := by
  calc
    _ = (∑ j : Fin 6, m i j * ((-1 : ℝ)^(j : ℕ) * (m.submatrix id j.succAbove).det)) * g⁻¹ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_eq_mul_inv, ← mul_assoc]
    _ = 0 := by rw [signed_maximal_minors_stationary, zero_mul]

/-- Quantitative trace pairing with a projected Hermitian Gram factor, written
as the sum of the real and imaginary parts of each rank-one contribution. -/
theorem dual_projected_gram_trace_gap {ι : Type*} [Fintype ι]
    (a b c d e f g : ℝ) (x y z u v w : ι → ℝ)
    (hform : ∀ X Y Z, g*(X^2+Y^2+Z^2) ≤ dualForm a b c d e f X Y Z) :
    g*(∑ j : ι, ((x j)^2+(y j)^2+(z j)^2+(u j)^2+(v j)^2+(w j)^2)) ≤
      ∑ j : ι, (dualForm a b c d e f (x j) (y j) (z j) +
             dualForm a b c d e f (u j) (v j) (w j)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  nlinarith only [hform (x j) (y j) (z j), hform (u j) (v j) (w j)]

#print axioms dual_schur_scaled_identity
#print axioms dual_schur_nonneg
#print axioms dual_shifted_schur_gap
#print axioms dual_schur_sq_gap
#print axioms strict_basin_quartic_distance
#print axioms strict_basin_consume_localization
#print axioms signed_maximal_minors_stationary
#print axioms signed_maximal_minors_scaled_stationary
#print axioms dual_projected_gram_trace_gap

end
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf.LatitudeDualSchur

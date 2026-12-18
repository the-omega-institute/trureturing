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
/-- Polarized, quadratic interpolation of the calibrated physical matrix. -/
private def crossCal (s r t : ℝ) (i j : F) : ℂ :=
  2 * source ((1-s)/2) i j * source ((1-r)/2) i j * comp wA0 wA1 i j -
    (if i=j then 1 else 0) - ((1-t : ℝ) : ℂ)

private theorem crossCal_diagonal (s t : ℝ) (i j : F) :
    crossCal s s t i j = calibrated ((1-s)/2) t (comp wA0 wA1) i j := by
  unfold crossCal calibrated
  ring

private theorem crossCal_interpolate (l h t u : ℝ) (i j : F) :
    crossCal ((1-u)*l+u*h) ((1-u)*l+u*h) t i j =
      (((1-u)^2:ℝ):ℂ) * crossCal l l t i j +
      ((2*u*(1-u):ℝ):ℂ) * crossCal l h t i j +
      ((u^2:ℝ):ℂ) * crossCal h h t i j := by
  unfold crossCal source
  push_cast
  ring

private theorem positive_scale' (M : Mat) (hM : Positive M)
    (w : ℝ) (hw : 0 ≤ w) : Positive (fun i j => (w:ℂ)*M i j) := by
  intro z
  have he : test (fun i j => (w:ℂ)*M i j) z = (w:ℂ)*test M z := by
    unfold test
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  simpa [Complex.mul_re] using mul_nonneg hw (hM z)

private theorem witness_interval (l h t s : ℝ) (hlh : l < h)
    (hl : l ≤ s) (hh : s ≤ h)
    (h0 : Positive (crossCal l l t)) (h1 : Positive (crossCal l h t))
    (h2 : Positive (crossCal h h t)) : physical ((1-s)/2) t := by
  let u := (s-l)/(h-l)
  have hden : 0 < h-l := sub_pos.mpr hlh
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) hden.le
  have hu1 : u ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hs : (1-u)*l+u*h = s := by
    unfold u
    field_simp
    ring
  have hb : 0 ≤ 2*u*(1-u) := by positivity
  have he := funext (fun i => funext (fun j => crossCal_interpolate l h t u i j))
  rw [hs] at he
  refine ⟨wA0,wA1, ?_, ?_⟩
  · intro i
    fin_cases i <;> apply Complex.ext <;>
      norm_num [comp,wA0,wA1,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
        Complex.add_re,Complex.add_im]
  · have hdiag := funext (fun i => funext (fun j => crossCal_diagonal s t i j))
    rw [←hdiag, he]
    exact positive_add' (positive_add'
      (positive_scale' _ h0 _ (sq_nonneg _)) (positive_scale' _ h1 _ hb))
      (positive_scale' _ h2 _ (sq_nonneg _))

private def wideCert0V0 : F → ℂ := ![⟨(1/1),(0/1)⟩,⟨(-84187089075162491401/86714274487500000000),(19408701956189958011/173428548975000000000)⟩,⟨(-120409913813626686863/164582110687500000000),(2850350259200974929/4571725296875000000)⟩,⟨(18830102330236583443/27483893910000000000),(-19644786158633605199/27483893910000000000)⟩]
private def wideCert0W0 : ℝ := (99/100)
private def wideCert0V1 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩,⟨(-1895698960909218181220736118359968226501668/1854785727669227077704738298817133162622775),(-888681953257976149669942679097397321852754/1854785727669227077704738298817133162622775)⟩,⟨(64476244121233428533789986068170409900015/154867178310269622860940421395772866542662),(18329295590451283637911135974128956560535/154867178310269622860940421395772866542662)⟩]
private def wideCert0W1 : ℝ := (54036000806095472038011312420018446107/1215250973720160547500000000000000000000)
private def wideCert0V2 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩,⟨(-48800775492832693497554908575297794676557997638437257602700/70748861065624807264705679904669605003441428035421121387033),(-24907684549448416986629786837049531887510372305137824657550/70748861065624807264705679904669605003441428035421121387033)⟩]
private def wideCert0W2 : ℝ := (148113456522592059870284047253320875792270958901788809603/7958190012780777430276892763362261975878343984375000000000)
private def wideCert0V3 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩]
private def wideCert0W3 : ℝ := (58554231378902038426233736014486481610286168697870809469086547396929/25345779476760087202580809825847885992482891593689616736904572250000000000)

set_option maxHeartbeats 4000000 in
private theorem wideCert0 : Positive (crossCal (498759/1000000) (498759/1000000) (99/200)) := by
  have he : crossCal (498759/1000000) (498759/1000000) (99/200) = (fun i j => wouter wideCert0W0 wideCert0V0 i j + wouter wideCert0W1 wideCert0V1 i j + wouter wideCert0W2 wideCert0V2 i j + wouter wideCert0W3 wideCert0V3 i j) := by
    funext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [crossCal, source, phase, comp, wA0, wA1, wouter, wideCert0V0, wideCert0W0, wideCert0V1, wideCert0W1, wideCert0V2, wideCert0W2, wideCert0V3, wideCert0W3,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  rw [he]
  exact positive_add' (positive_add' (positive_add'
    (weighted_positive _ (by norm_num [wideCert0W0]) wideCert0V0)
    (weighted_positive _ (by norm_num [wideCert0W1]) wideCert0V1))
    (weighted_positive _ (by norm_num [wideCert0W2]) wideCert0V2))
    (weighted_positive _ (by norm_num [wideCert0W3]) wideCert0V3)

private def wideCert1V0 : F → ℂ := ![⟨(1/1),(0/1)⟩,⟨(-1912995396969181657/1970778965625000000),(4852537898156065697/43357137243750000000)⟩,⟨(-30064076738880125501/41145527671875000000),(714892092121099683/1142931324218750000)⟩,⟨(4721418008143815161/6870973477500000000),(-4899225496396624973/6870973477500000000)⟩]
private def wideCert1W0 : ℝ := (99/100)
private def wideCert1V1 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩,⟨(-115305464631496282667120888757822284364772/116802968669777549183878524895206416192975),(-57275884697955402482128721494804516004066/116802968669777549183878524895206416192975)⟩,⟨(4590672398951891338126377027461238784935/9752579991480916415469653382364503679798),(2021113197937317910222261034952773336015/9752579991480916415469653382364503679798)⟩]
private def wideCert1W1 : ℝ := (3402854149155937339661428256233253203/75953185857510034218750000000000000000)
private def wideCert1V2 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩,⟨(-454094348959975927672220370138140186923078950071101529100/1178480040419060214747909800893007120490452648139065813939),(18743949498035787340615555217435991929252251011031328350/1178480040419060214747909800893007120490452648139065813939)⟩]
private def wideCert1W2 : ℝ := (2467159889223433806171478996984662499282175816062245249/125289434362191074241769698969623757369495839843750000000)
private def wideCert1V3 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩]
private def wideCert1W3 : ℝ := (467629775375687074262123528636935212057753534763129552449490532075889/105547618620032080483359671542479950228926165298955081960911687500000000)

set_option maxHeartbeats 4000000 in
private theorem wideCert1 : Positive (crossCal (498759/1000000) (125093/250000) (99/200)) := by
  have he : crossCal (498759/1000000) (125093/250000) (99/200) = (fun i j => wouter wideCert1W0 wideCert1V0 i j + wouter wideCert1W1 wideCert1V1 i j + wouter wideCert1W2 wideCert1V2 i j + wouter wideCert1W3 wideCert1V3 i j) := by
    funext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [crossCal, source, phase, comp, wA0, wA1, wouter, wideCert1V0, wideCert1W0, wideCert1V1, wideCert1W1, wideCert1V2, wideCert1W2, wideCert1V3, wideCert1W3,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  rw [he]
  exact positive_add' (positive_add' (positive_add'
    (weighted_positive _ (by norm_num [wideCert1W0]) wideCert1V0)
    (weighted_positive _ (by norm_num [wideCert1W1]) wideCert1V1))
    (weighted_positive _ (by norm_num [wideCert1W2]) wideCert1V2))
    (weighted_positive _ (by norm_num [wideCert1W3]) wideCert1V3)

private def wideCert2V0 : F → ℂ := ![⟨(1/1),(0/1)⟩,⟨(-1753260313968027643/1806547385156250000),(404407555400305873/3613094770312500000)⟩,⟨(-7506387708044383927/10286381917968750000),(179301018086299641/285732831054687500)⟩,⟨(394608660081856249/572581123125000000),(-135756355454488719/190860374375000000)⟩]
private def wideCert2W0 : ℝ := (99/100)
private def wideCert2V1 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩,⟨(-2336092202817067868787657803298370657996/2451717087690653369360061114358251062925),(-1229151920131765674295612532763139243238/2451717087690653369360061114358251062925)⟩,⟨(35775977715505136176702145900817273735/68236185222834790547083614020400558838),(20129636880942069897787272528404303215/68236185222834790547083614020400558838)⟩]
private def wideCert2W1 : ℝ := (23808857370144728034572091423726643/527452679566041904296875000000000000)
private def wideCert2V2 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩,⟨(-2283070951021266875135313966914842960157943597244580300/19447706732689719648123820110162857794194051101604723537),(6477483557011000921822741572506820531575174674435868050/19447706732689719648123820110162857794194051101604723537)⟩]
private def wideCert2W2 : ℝ := (4523774536564252069812472693687568689042579925937363/219154138111931450268969004558195228476303710937500000)
private def wideCert2V3 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩]
private def wideCert2W3 : ℝ := (9936078341762599253210882090198530773861972468422479043518760747/1306338925684892261988817228962345713394378526340604788836921875000000)

set_option maxHeartbeats 4000000 in
private theorem wideCert2 : Positive (crossCal (125093/250000) (125093/250000) (99/200)) := by
  have he : crossCal (125093/250000) (125093/250000) (99/200) = (fun i j => wouter wideCert2W0 wideCert2V0 i j + wouter wideCert2W1 wideCert2V1 i j + wouter wideCert2W2 wideCert2V2 i j + wouter wideCert2W3 wideCert2V3 i j) := by
    funext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [crossCal, source, phase, comp, wA0, wA1, wouter, wideCert2V0, wideCert2W0, wideCert2V1, wideCert2W1, wideCert2V2, wideCert2W2, wideCert2V3, wideCert2W3,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  rw [he]
  exact positive_add' (positive_add' (positive_add'
    (weighted_positive _ (by norm_num [wideCert2W0]) wideCert2V0)
    (weighted_positive _ (by norm_num [wideCert2W1]) wideCert2V1))
    (weighted_positive _ (by norm_num [wideCert2W2]) wideCert2V2))
    (weighted_positive _ (by norm_num [wideCert2W3]) wideCert2V3)


/-- The same literal four-spinor Gram is feasible throughout this closed interval. -/
theorem wide_latitude_interval (s : ℝ)
    (hl : (498759/1000000:ℝ) ≤ s) (hh : s ≤ (500372/1000000:ℝ)) :
    physical ((1-s)/2) (99/200) := by
  have h := witness_interval (498759/1000000) (125093/250000) (99/200) s (by norm_num)
      (by linarith only [hl]) (by linarith only [hh]) wideCert0 wideCert1 wideCert2
  convert h using 1

#print axioms wide_latitude_interval

private def lowCert0V0 : F → ℂ := ![⟨(1/1),(0/1)⟩,⟨(-84272056605041074561/86609166276000000000),(19410594119196188771/173218332552000000000)⟩,⟨(-120406922273135401943/164382617220000000000),(8587504793164423707/13698551435000000000)⟩,⟨(18869951465724971323/27450580099200000000),(-19581687744123878039/27450580099200000000)⟩]
private def lowCert0W0 : ℝ := (618/625)
private def lowCert0V1 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩,⟨(-2000784612281869936951128851250045291200228/1676023118669864891851863630415596414400775),(-124562149568595285776576956751798186304062/239431874095694984550266232916513773485825)⟩,⟨(73965000605064099641204379995713357258815/139941216550847276913253930510447176217702),(30731442624915580534578397998901775557735/139941216550847276913253930510447176217702)⟩]
private def lowCert0W1 : ℝ := (48828058810484046375873667309995525547/1213777942236863383200000000000000000000)
private def lowCert0V2 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩,⟨(-3066208749517277169835966733329604698647008805146826452900/1688852760771002607063764873429155815703584311417067242091),(2415829946210987487907339434743804041401960946326591728450/5066558282313007821191294620287467447110752934251201726273)⟩]
private def lowCert0W2 : ℝ := (10606891030662263407937113650287789491508903560888768443/7191186693542889051601902389251918365538325234375000000000)
private def lowCert0V3 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩]
private def lowCert0W3 : ℝ := (10717025632692947701569897283899445023511249315818250038729327421963/605031501546211683980593765905995070975809079565164339479100750000000000)

set_option maxHeartbeats 4000000 in
private theorem lowCert0 : Positive (crossCal (499821/1000000) (499821/1000000) (309/625)) := by
  have he : crossCal (499821/1000000) (499821/1000000) (309/625) = (fun i j => wouter lowCert0W0 lowCert0V0 i j + wouter lowCert0W1 lowCert0V1 i j + wouter lowCert0W2 lowCert0V2 i j + wouter lowCert0W3 lowCert0V3 i j) := by
    funext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [crossCal, source, phase, comp, wA0, wA1, wouter, lowCert0V0, lowCert0W0, lowCert0V1, lowCert0W1, lowCert0V2, lowCert0W2, lowCert0V3, lowCert0W3,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  rw [he]
  exact positive_add' (positive_add' (positive_add'
    (weighted_positive _ (by norm_num [lowCert0W0]) lowCert0V0)
    (weighted_positive _ (by norm_num [lowCert0W1]) lowCert0V1))
    (weighted_positive _ (by norm_num [lowCert0W2]) lowCert0V2))
    (weighted_positive _ (by norm_num [lowCert0W3]) lowCert0V3)

private def lowCert1V0 : F → ℂ := ![⟨(1/1),(0/1)⟩,⟨(-42135150974077551823/43304583138000000000),(9705378734977989853/86609166276000000000)⟩,⟨(-60194633555287332649/82191308610000000000),(4295341653923075301/6849275717500000000)⟩,⟨(9438161480480621989/13725290049600000000),(-9788094004605779977/13725290049600000000)⟩]
private def lowCert1W0 : ℝ := (618/625)
private def lowCert1V1 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩,⟨(-498739135972846654266652048866973048251172/419409645744273528705402219615463646387975),(-218769489109144554197366365325369323113266/419409645744273528705402219615463646387975)⟩,⟨(18748761068907672999839204342937030631935/35019025337307732943035186057331939127398),(8085095488058985880865165480682908879015/35019025337307732943035186057331939127398)⟩]
private def lowCert1W1 : ℝ := (12218780648048755388358404067457061803/303444485559215845800000000000000000000)
private def lowCert1V2 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩,⟨(-289361644956441194663264817652605109280597216944113780300/238266569217450202962548193907007770811755407095266854037),(222401257795954543623810723792665304881373621720411693050/238266569217450202962548193907007770811755407095266854037)⟩]
private def lowCert1W2 : ℝ := (1496440420765563033260944693065645455202929981756735301/899764755635761804550808199268799353891702617187500000000)
private def lowCert1V3 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩]
private def lowCert1W3 : ℝ := (32844743503284731673391368619317450795666173241031240375062407153163/42679499211075767605666445233592766946655687295939675229377625000000000)

set_option maxHeartbeats 4000000 in
private theorem lowCert1 : Positive (crossCal (499821/1000000) (250003/500000) (309/625)) := by
  have he : crossCal (499821/1000000) (250003/500000) (309/625) = (fun i j => wouter lowCert1W0 lowCert1V0 i j + wouter lowCert1W1 lowCert1V1 i j + wouter lowCert1W2 lowCert1V2 i j + wouter lowCert1W3 lowCert1V3 i j) := by
    funext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [crossCal, source, phase, comp, wA0, wA1, wouter, lowCert1V0, lowCert1W0, lowCert1V1, lowCert1W1, lowCert1V2, lowCert1W2, lowCert1V3, lowCert1W3,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  rw [he]
  exact positive_add' (positive_add' (positive_add'
    (weighted_positive _ (by norm_num [lowCert1W0]) lowCert1V0)
    (weighted_positive _ (by norm_num [lowCert1W1]) lowCert1V1))
    (weighted_positive _ (by norm_num [lowCert1W2]) lowCert1V2))
    (weighted_positive _ (by norm_num [lowCert1W3]) lowCert1V3)

private def lowCert2V0 : F → ℂ := ![⟨(1/1),(0/1)⟩,⟨(-7022378929113561163/7217430523000000000),(1617576692779026593/14434861046000000000)⟩,⟨(-30092901353316085207/41095654305000000000),(2148465749749871643/3424637858750000000)⟩,⟨(1573557842792461609/2287548341600000000),(-1630890577024164637/2287548341600000000)⟩]
private def lowCert2W0 : ℝ := (618/625)
private def lowCert2V1 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩,⟨(-41440188247757345942171064982678585622476/34984461912219885086914141463447956586925),(-18296224718496829774639025755595017576678/34984461912219885086914141463447956586925)⟩,⟨(1583856701697699526943744025829241171605/2921062427980253187446349000269245260834),(235762130017757912556130975712384002415/973687475993417729148783000089748420278)⟩]
private def lowCert2W1 : ℝ := (1019212291688853170776814026611739449/25287040463267987150000000000000000000)
private def lowCert2V2 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩,⟨(-73298681222035251564590632021213777101096416411362196300/99445665552196202548444433383437786524580598555759162177),(128894145285465787706276467552611569111024939505678414050/99445665552196202548444433383437786524580598555759162177)⟩]
private def lowCert2W2 : ℝ := (69396835695880113432271063072880520952254430255240169/37526301723029611112760247054151597182693769531250000000)
private def lowCert2V3 : F → ℂ := ![⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(0/1),(0/1)⟩,⟨(1/1),(0/1)⟩]
private def lowCert2W3 : ℝ := (68952499684715131086672343339561790276319576627921551593907879267/26719807263055717172235163694712440266823249574450539887432687500000000)

set_option maxHeartbeats 4000000 in
private theorem lowCert2 : Positive (crossCal (250003/500000) (250003/500000) (309/625)) := by
  have he : crossCal (250003/500000) (250003/500000) (309/625) = (fun i j => wouter lowCert2W0 lowCert2V0 i j + wouter lowCert2W1 lowCert2V1 i j + wouter lowCert2W2 lowCert2V2 i j + wouter lowCert2W3 lowCert2V3 i j) := by
    funext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [crossCal, source, phase, comp, wA0, wA1, wouter, lowCert2V0, lowCert2W0, lowCert2V1, lowCert2W1, lowCert2V2, lowCert2W2, lowCert2V3, lowCert2W3,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  rw [he]
  exact positive_add' (positive_add' (positive_add'
    (weighted_positive _ (by norm_num [lowCert2W0]) lowCert2V0)
    (weighted_positive _ (by norm_num [lowCert2W1]) lowCert2V1))
    (weighted_positive _ (by norm_num [lowCert2W2]) lowCert2V2))
    (weighted_positive _ (by norm_num [lowCert2W3]) lowCert2V3)


/-- The same literal four-spinor Gram is feasible throughout this closed interval. -/
theorem low_latitude_interval (s : ℝ)
    (hl : (499821/1000000:ℝ) ≤ s) (hh : s ≤ (500006/1000000:ℝ)) :
    physical ((1-s)/2) (618/1250) := by
  have h := witness_interval (499821/1000000) (250003/500000) (309/625) s (by norm_num)
      (by linarith only [hl]) (by linarith only [hh]) lowCert0 lowCert1 lowCert2
  rw [show (618/1250:ℝ) = 309/625 by norm_num]
  exact h

#print axioms low_latitude_interval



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

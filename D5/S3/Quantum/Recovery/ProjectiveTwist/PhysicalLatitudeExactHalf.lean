/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf
   mirror-E: none(waiver:fixed-original-four-source-chart)
   anchors: []
   utility: none
   digest: Actual two-spinor companions give rank-one slack at one half, with a cubic bound on possible improvements near balance. -/
import D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeSupplier
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Archimedean.Real.Basic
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
open RTPhysicalLatitude
local notation "cc" => starRingEnd ℂ
local notation "I" => Complex.I
noncomputable section

/-- The actual Gram of two complex spinor rows. -/
def comp (a d : F → ℂ) (i j : F) : ℂ := cc (a i) * a j + cc (d i) * d j

/-- Feasibility in the original chart requires a literal unit-diagonal
two-spinor Gram and positivity on every complex test vector. -/
def physical (b t : ℝ) : Prop :=
  ∃ a d : F → ℂ, (∀ i, comp a d i i = 1) ∧ Positive (calibrated b t (comp a d))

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

private theorem source_eq (s : ℝ) (i j : F) : sourceGram ((1-s)/2) i j = src s (G s) i j := by
  have h2 : cc (2:ℂ)=2 := by exact map_ofNat (cc) 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [sourceGram,mode,root,src,G,h2,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im] <;> ring

private theorem outer_positive (v : F → ℂ) : Positive (fun i j => v i * cc (v j)/2) := by
  intro z
  let p := ∑ i:F, cc (z i)*v i
  have h : gramTest (fun i j => v i * cc (v j)/2) z=p*(cc p)/2 := by
    unfold gramTest p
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
    ∃ A D z : F → ℂ, (∀ i, comp A D i i=1) ∧ comp A D 0 1 = 0 ∧
      (∀ i, cc (z i)*z i=1) ∧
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
  refine ⟨A a r u k, D a r u k, out u, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [comp_eq a r u k hu1 hk ha']
    fin_cases i <;> rfl
  · rw [comp_eq a r u k hu1 hk ha']
    rfl
  · intro i
    fin_cases i <;> simp [out,map_pow] <;> grind
  · funext i j
    unfold calibrated sourceSquaredCompanion
    rw [source_eq s i j, comp_eq a r u k hu1 hk ha']
    norm_num only [show (1-(1/2:ℝ))=1/2 by norm_num, Complex.ofReal_div,
      Complex.ofReal_ofNat,Complex.ofReal_one]
    simpa only [mul_assoc] using cal_eq s a r (G s) u k hu1 hi hj hK hk' i j

/-- Exact half feasibility for the original four-source latitude. -/
private theorem rank_two_exact_half (s : ℝ) (hs2 : s^2≤1/2) : physical ((1-s)/2) (1/2) := by
  obtain ⟨A,D,z,hdiag,_,_,hcal⟩ := rank_one_half_certificate s hs2
  exact ⟨A,D,hdiag,hcal.symm ▸ outer_positive z⟩


private theorem scalar_bound (s p t : ℝ) (hs : 0≤s) (hs' : s<1) (hp : p≤1)
    (h0 : 5/4-t≤(1-s^2)*(1-p)+(1+s)^2/2*p)
    (h02 : 3/2-t≤(1-s^2)*(1-p)+(1+s^2)*p) :
    1/2-s^3*(2-s)/(1-s)^2≤t := by
  let A := (1-s)^2/2
  let root := 1/(4*A)
  have ha : 0<A := div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
  have hroot : 4*A*root=1 := by dsimp [root]; field_simp
  have bound : 1/2+s^2-2*s^2*root≤t := by
    by_cases hpr : p≤root
    · have z := mul_le_mul_of_nonneg_left hpr (sq_nonneg s)
      nlinarith only [z,h02]
    · have hr : root ≤ p := le_of_lt (lt_of_not_ge hpr)
      have hs3 : s ≤ 1/3 := by
        by_contra! h
        have hz : 0 < (2/3-(1-s))*(2/3+(1-s)) :=
          mul_pos (by linarith) (by linarith)
        have hA : 4*A < 1 := by dsimp [A]; nlinarith only [hz]
        have hle := mul_le_mul_of_nonneg_left (hr.trans hp) (show 0 ≤ 4*A by positivity)
        linarith only [hle,hA,hroot]
      have hslope : 0 ≤ 1-s^2-(1+s)^2/2 := by
        have hz : 0 ≤ (1+s)*(1-3*s) := mul_nonneg (by linarith) (by linarith)
        nlinarith only [hz]
      have z := mul_le_mul_of_nonneg_left hr hslope
      dsimp [A] at hroot
      nlinarith only [h0,z,hroot]
  have he : 1/2+s^2-2*s^2*root=1/2-s^3*(2-s)/(1-s)^2 := by
    have hh : 1-s≠0 := by linarith
    dsimp [root,A]
    field_simp
    ring
  rwa [he] at bound


private theorem comp_positive (a d : F → ℂ) : Positive (comp a d) := by
  intro z
  have h (u : F → ℂ) :
      (∑ i : F, ∑ j : F, cc (z i) * (cc (u i) * u j) * z j) =
        cc (∑ i : F, u i * z i) * (∑ j : F, u j * z j) := by
    simp only [map_sum, map_mul, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have htest : gramTest (comp a d) z =
      cc (∑ i : F, a i * z i) * (∑ j : F, a j * z j) +
      cc (∑ i : F, d i * z i) * (∑ j : F, d j * z j) := by
    simp [gramTest, comp, mul_add, add_mul, Finset.sum_add_distrib, h]
  rw [htest]
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith only [sq_nonneg (∑ i : F, a i * z i).re, sq_nonneg (∑ i : F, a i * z i).im,
    sq_nonneg (∑ i : F, d i * z i).re, sq_nonneg (∑ i : F, d i * z i).im]

/-- Every physical companion in the central band satisfies the cubic lower
bound. Its Fourier weights come from the original Gram directly. -/
private theorem physical_lower (b t : ℝ) (hl : 0 < b) (hu : b < 1)
    (hp : physical b t) :
    let s := |1-2*b|
    max (1/2 - s^2) (1/2 - s^3*(2-s)/(1-s)^2) ≤ t := by
  dsimp only
  obtain ⟨a,d,hn,hp⟩ := hp
  let x := modeWeight (comp a d)
  obtain ⟨hx,hsum,hraw0,_,hraw2,_⟩ :=
    physical_matrix_supplies_latitude b t (comp a d) (comp_positive a d) hn hp
  change (∑ i : F, x i) = 1 at hsum
  rw [Fin.sum_univ_four] at hsum
  change 5/4 - 2*physicalMode b x 0 ≤ t at hraw0
  change 1/8 ≤ physicalMode b x 2 at hraw2
  have h0 : 5/4-t ≤ 2*(1-b)^2*x 0 + 4*b*(1-b)*x 3 + 2*b^2*x 2 := by
    norm_num [physicalMode, show (0:F)-1=3 by decide, show (0:F)-2=2 by decide] at hraw0
    nlinarith only [hraw0]
  have h2 : 1/4 ≤ 2*(1-b)^2*x 2 + 4*b*(1-b)*x 1 + 2*b^2*x 0 := by
    norm_num [physicalMode, show (2:F)-1=1 by decide, show (2:F)-2=0 by decide] at hraw2
    nlinarith only [hraw2]
  let s := |1-2*b|
  have hs : 0≤s := abs_nonneg _
  have hs' : s<1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hs2 : s^2=(1-2*b)^2 := sq_abs _
  have hbound : s≥(1-2*b) := le_abs_self _
  have hbound' : s≥(2*b-1) := by
    dsimp [s]
    linarith only [neg_le_abs (1-2*b)]
  have hA : 2*(1-b)^2≤(1+s)^2/2 := by
    have z := mul_nonneg (show 0≤(1+s)-2*(1-b) by linarith)
      (show 0≤(1+s)+2*(1-b) by linarith)
    nlinarith only [z]
  have hB : 2*b^2≤(1+s)^2/2 := by
    have z := mul_nonneg (show 0≤(1+s)-2*b by linarith)
      (show 0≤(1+s)+2*b by linarith)
    nlinarith only [z]
  have hA0 := mul_le_mul_of_nonneg_right hA (hx 0)
  have hB2 := mul_le_mul_of_nonneg_right hB (hx 2)
  have hq : 4*b*(1-b)=1-s^2 := by rw [hs2]; ring
  have hq0 : 0 ≤ 4*b*(1-b) := mul_nonneg (by linarith) (by linarith)
  have hz := mul_nonneg hq0 (hx 1)
  rw [hq] at h0 h2 hz
  have hc : 2*(1-b)^2+2*b^2=1+s^2 := by rw [hs2]; ring
  have hp : x 0+x 2 ≤ 1 := by linarith only [hsum,hx 1,hx 3]
  have hm := congrArg (fun y : ℝ => (1-s^2)*y) hsum
  have hi := congrArg (fun y : ℝ => y*(x 0+x 2)) hc
  have hsumTwo : 3/2-t ≤ (1-s^2)*(1-(x 0+x 2))+(1+s^2)*(x 0+x 2) := by
    nlinarith only [h0,h2,hm,hi]
  apply max_le
  · have ht := mul_le_mul_of_nonneg_left hp (sq_nonneg s)
    nlinarith only [hsumTwo,ht]
  · apply scalar_bound s (x 0+x 2) t hs hs' hp _ hsumTwo
    nlinarith only [h0,hA0,hB2,hz,hm]

private theorem physical_mono {b t u : ℝ} (h : t ≤ u) : physical b t → physical b u := by
  rintro ⟨a,d,hu,hp⟩
  refine ⟨a,d,hu,fun z => ?_⟩
  let w := ∑ i : F, z i
  have hconst : gramTest (fun _ _ => ((u-t:ℝ):ℂ)) z =
      ((u-t:ℝ):ℂ) * cc w * w := by
    simp only [gramTest,w,Fin.sum_univ_four,map_add]
    ring
  have hsplit : gramTest (calibrated b u (comp a d)) z =
      gramTest (calibrated b t (comp a d)) z +
      gramTest (fun _ _ => ((u-t:ℝ):ℂ)) z := by
    unfold gramTest
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold calibrated
    push_cast
    ring
  rw [hsplit, Complex.add_re]
  apply add_nonneg (hp z)
  rw [hconst]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,zero_mul,sub_zero,add_zero]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg w.re),
    mul_nonneg (sub_nonneg.mpr h) (sq_nonneg w.im)]

/-- An exact two-spinor witness at one half gives feasibility for every
larger threshold throughout the same interval. -/
private theorem half_feasible (s t : ℝ) (hs : s^2 ≤ 1/2) (ht : 1/2 ≤ t) :
    physical ((1-s)/2) t :=
  physical_mono ht (rank_two_exact_half s hs)

/-- The lower obstruction and the literal half witness bound the
infimum throughout the interval of the half certificate. -/
theorem central_threshold_bounds (b : ℝ) (hb : (1-2*b)^2 ≤ 1/2) :
    let s := |1-2*b|
    max (1/2 - s^2) (1/2 - s^3*(2-s)/(1-s)^2) ≤ sInf {t : ℝ | physical b t} ∧
      sInf {t : ℝ | physical b t} ≤ 1/2 := by
  dsimp only
  have hhalf : physical b (1/2) := by
    have he : (1-(1-2*b))/2 = b := by ring
    simpa only [he] using half_feasible (1-2*b) (1/2) hb le_rfl
  have hb₀ : 0 < b := by
    by_contra! h
    have hh := mul_nonneg (show 0 ≤ -2*b by linarith) (show 0 ≤ 2-2*b by linarith)
    nlinarith only [hh,hb]
  have hb₁ : b < 1 := by
    by_contra! h
    have hh := mul_nonneg (show 0 ≤ 2*b-2 by linarith) (show 0 ≤ 2*b by linarith)
    nlinarith only [hh,hb]
  have hl (t : ℝ) (ht : t ∈ {t : ℝ | physical b t}) :
      max (1/2 - |1-2*b|^2) (1/2 - |1-2*b|^3*(2-|1-2*b|)/(1-|1-2*b|)^2) ≤ t :=
    physical_lower b t hb₀ hb₁ ht
  exact ⟨le_csInf ⟨1/2, hhalf⟩ hl, csInf_le ⟨_, hl⟩ hhalf⟩

/-- The optimal threshold at balance is exactly one half. -/
theorem balanced_exact (t : ℝ) : physical (1/2) t ↔ 1/2 ≤ t := by
  constructor
  · intro h
    have hl := physical_lower (1/2) t (by norm_num) (by norm_num) h
    norm_num at hl ⊢
    exact hl
  · intro h
    simpa using half_feasible 0 t (by norm_num) h

#print axioms rank_one_half_certificate
#print axioms central_threshold_bounds
#print axioms balanced_exact

end
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf

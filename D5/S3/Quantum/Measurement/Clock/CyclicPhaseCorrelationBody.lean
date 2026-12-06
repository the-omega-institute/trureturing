/- GID: D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody
   mirror-E: none(waiver:information-registration-supplied-separately)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Combination]
   utility: none
   digest: Finite unit-phase laws characterize all entries of the cyclic four-path correlation slice. -/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

noncomputable section
open Complex Matrix
open scoped Matrix BigOperators

namespace D5.S3.Quantum.Measurement.Clock.CyclicPhaseCorrelationBody

abbrev Vec := Fin 4 → ℂ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def omega : ℂ := (-1+I*(Real.sqrt 3:ℝ))/2

private theorem root_sq : omega^2 = -1-omega := by
  have h : ((Real.sqrt 3:ℝ):ℂ)^2=3 := by exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ)≤3))
  unfold omega
  ring_nf
  simp [Complex.I_sq,h]
  ring

/-- Inverse three-port Fourier transform with the reference left untouched. -/
def synthesis : Mat := !![1,0,0,0; 0,1,1,1; 0,1,omega,-1-omega; 0,1,-1-omega,omega]

private def analysisMatrix : Mat :=
  !![1,0,0,0; 0,1/3,1/3,1/3; 0,1/3,(-1-omega)/3,omega/3; 0,1/3,omega/3,(-1-omega)/3]

private theorem left_inv : analysisMatrix*synthesis=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [analysisMatrix,synthesis,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  all_goals ring_nf
  all_goals simp only [root_sq]
  all_goals ring

/-- Coherent rank-one matrix in the chosen basis. -/
def projector (a : Vec) : Mat := fun i j => a i*star (a j)

/-- Reference and three Fourier ports. The reference-bright entries retain h. -/
def ports (P U V h : ℝ) : Mat := !![1,h,0,0;h,P,0,0;0,0,U,0;0,0,0,V]

/-- Full complex path matrix in physical coordinates. -/
def physical (A : Mat) : Mat := synthesis*A*synthesisᴴ

private theorem physical_injective : Function.Injective physical := by
  intro A B he
  have g := congrArg (fun X : Mat => analysisMatrix*X*analysisMatrixᴴ) he
  dsimp [physical] at g
  have hr : synthesisᴴ*analysisMatrixᴴ=1 := by rw [← Matrix.conjTranspose_mul,left_inv];simp
  calc
      A = analysisMatrix*(synthesis*A*synthesisᴴ)*analysisMatrixᴴ := by
        calc
          _ = (analysisMatrix*synthesis)*A*(synthesisᴴ*analysisMatrixᴴ) := by rw [left_inv,hr];simp
          _ = _ := by simp only [Matrix.mul_assoc]
      _ = _ := g
      _ = B := by
        calc
          _ = (analysisMatrix*synthesis)*B*(synthesisᴴ*analysisMatrixᴴ) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [left_inv,hr];simp

/-- An ordinary finite probability law of four physical unit phases. Matrix equality
enforces every diagonal, reference coherence, and outer pair coherence. -/
def Toroidal (G : Mat) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (z : ι → Vec),
    (∀ k,0≤w k) ∧ ∑ k,w k=1 ∧ (∀ k j,‖z k j‖=1) ∧ ∑ k,w k • projector (z k)=G

private abbrev Body := convexHull ℝ {M : Mat | ∃ a : Vec, (∀ j,‖(synthesis *ᵥ a) j‖=1) ∧ projector a=M}

private theorem right_inv : synthesis*analysisMatrix=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [analysisMatrix,synthesis,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  all_goals ring_nf
  all_goals simp only [root_sq]
  all_goals ring

private theorem physical_atom (a : Vec) : physical (projector a)=projector (synthesis *ᵥ a) := by
  change synthesis*vecMulVec a (star a)*synthesisᴴ=vecMulVec (synthesis *ᵥ a) (star (synthesis *ᵥ a))
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_conjTranspose,star_star]

private theorem physical_sum {ι : Type} [Fintype ι] (w : ι → ℝ) (a : ι → Mat) :
    physical (∑ k,w k • a k)=∑ k,w k • physical (a k) := by
  simp [physical,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

private theorem body_equiv (A : Mat) : Toroidal (physical A) ↔ A∈Body := by
  classical
  constructor
  · rintro ⟨ι,_,w,z,hw,hs,hu,he⟩
    let a (i : ι) := analysisMatrix *ᵥ z i
    have ea (i : ι) : synthesis *ᵥ a i=z i := by simp [a,Matrix.mulVec_mulVec,right_inv]
    apply mem_convexHull_of_exists_fintype w (fun i => projector (a i)) hw hs
    · intro i
      exact ⟨a i,by simpa only [ea] using hu i,rfl⟩
    · apply physical_injective
      rw [physical_sum];simpa only [physical_atom,ea] using he
  · intro ha
    obtain ⟨ι,_,w,M,hw,hs,hm,he⟩ := mem_convexHull_iff_exists_fintype.mp ha
    choose a hu eq using hm
    refine ⟨ι,inferInstance,w,fun i => synthesis *ᵥ a i,hw,hs,hu,?_⟩
    rw [← he,physical_sum]
    simp only [← eq,physical_atom]

private theorem bright_bound (a : Vec) (hu : ∀ j, ‖(synthesis *ᵥ a) j‖=1) :
    ‖a 1‖ ≤ ‖a 1‖^2 + ‖a 2‖*‖a 3‖ := by
  let z := synthesis *ᵥ a
  have hm : (z 1+z 2+z 3)/3=a 1 := by
    simp [z,synthesis,dotProduct,Fin.sum_univ_succ];ring
  have hc : (z 1*z 2+z 2*z 3+z 3*z 1)/3 = (a 1)^2-a 2*a 3 := by
    simp [z,synthesis,dotProduct,Fin.sum_univ_succ]
    ring_nf
    simp only [root_sq]
    ring
  have hz (j : Fin 4) : z j * star (z j)=1 := by
    rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,hu];norm_num
  have eqc : (a 1)^2-a 2*a 3=z 1*z 2*z 3*star (a 1) := by
    rw [← hc,← hm]
    simp only [Complex.star_def] at hz
    simp
    linear_combination -(z 2*z 3/3)*hz 1 - (z 1*z 3/3)*hz 2 - (z 1*z 2/3)*hz 3
  have b := norm_sub_le ((a 1)^2) (a 2*a 3)
  rw [eqc,norm_pow,norm_mul] at b
  simpa [z,hu] using b

private theorem weightedCS {ι : Type} [Fintype ι] (w f g : ι → ℝ) (hw : ∀ i,0≤w i) :
    (∑ i,w i*f i*g i)^2 ≤ (∑ i,w i*(f i)^2)*(∑ i,w i*(g i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (w i)*f i) (fun i => Real.sqrt (w i)*g i)
  have he (i : ι) : Real.sqrt (w i)*f i*(Real.sqrt (w i)*g i)=w i*f i*g i := by
    calc
      _ = (Real.sqrt (w i))^2*f i*g i := by ring
      _ = _ := by rw [Real.sq_sqrt (hw i)]
  simpa only [he,mul_pow,Real.sq_sqrt (hw _)] using h

private theorem necessary {P U V h : ℝ} (hzero : 0≤h)
    (hb : ports P U V h∈Body) : 0≤P ∧ 0≤U ∧ 0≤V ∧ h^2≤P ∧ h≤P+Real.sqrt (U*V) := by
  classical
  obtain ⟨ι,inst,w,z,hw,h1,ha,hsum⟩ := mem_convexHull_iff_exists_fintype.mp hb
  choose u hu he using ha
  have entry (i j : Fin 4) :
      ∑ k,w k * ((u k i)*star (u k j)).re=(ports P U V h i j).re := by
    have g := congrArg (fun X : Mat => (X i j).re) hsum
    simp only [Matrix.sum_apply,Matrix.smul_apply,← he,projector,Complex.real_smul,
      Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at g
    exact g
  have dn (i : Fin 4) :
      ∑ k,w k*‖u k i‖^2=(ports P U V h i i).re := by
    simpa only [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm] using entry i i
  have hP : ∑ k,w k*‖u k 1‖^2=P := by simpa [ports] using dn 1
  have hUE : ∑ k,w k*‖u k 2‖^2=U := by simpa [ports] using dn 2
  have hVE : ∑ k,w k*‖u k 3‖^2=V := by simpa [ports] using dn 3
  have hu0 (k : ι) : ‖u k 0‖=1 := by simpa [synthesis,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using hu k 0
  have hmean : h ≤ ∑ k,w k*‖u k 1‖ := by
    have g := entry 1 0
    simp [ports] at g
    rw [← g];apply Finset.sum_le_sum;intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    simpa [hu0] using Complex.re_le_norm (u i 1*star (u i 0))
  have hm2 := weightedCS w (fun k => ‖u k 1‖) (fun _ => 1) hw
  simp [h1,hP] at hm2
  have hcs := weightedCS w (fun k => ‖u k 2‖) (fun k => ‖u k 3‖) hw
  rw [hUE,hVE] at hcs
  have hs : (∑ k,w k*‖u k 2‖*‖u k 3‖)≤Real.sqrt (U*V) :=
    (Real.le_sqrt_of_sq_le hcs)
  refine ⟨hP ▸ Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _)),
    hUE ▸ Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _)),
    hVE ▸ Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _)),
    (pow_le_pow_left₀ hzero hmean 2).trans hm2,?_⟩
  apply hmean.trans
  calc
    _ ≤ ∑ k,w k*(‖u k 1‖^2+‖u k 2‖*‖u k 3‖) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (bright_bound (u i) (hu i)) (hw i))
    _ = P+(∑ k,w k*‖u k 2‖*‖u k 3‖) := by simp [mul_add,Finset.sum_add_distrib,hP,mul_assoc]
    _ ≤ _ := by linarith


private theorem mix {P U V h P' U' V' h' a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hs : a+b=1)
    (h0 : ports P U V h∈Body) (h1 : ports P' U' V' h'∈Body) :
    ports (a*P+b*P') (a*U+b*U') (a*V+b*V') (a*h+b*h')∈Body := by
  have e : a • ports P U V h + b • ports P' U' V' h' =
      ports (a*P+b*P') (a*U+b*U') (a*V+b*V') (a*h+b*h') := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ports,Complex.real_smul,← Complex.ofReal_add,hs] <;> push_cast <;> ring
  rw [← e]
  exact (convex_convexHull ℝ _) h0 h1 ha hb hs

private def rot (j : Fin 3) : ℂ := ![1,omega,-1-omega] j
private def pulse (j : Fin 3) (q x s t : ℝ) : Vec :=
  ![(q:ℂ),x,(s:ℂ)*rot j,(t:ℂ)*star (rot j)]

private theorem orbit_unit (q x s t : ℝ) (hq : q^2=1) (h1 : x+s+t=1)
    (h0 : x*s+x*t+s*t=0) (j : Fin 3) (k : Fin 4) :
    ‖(synthesis *ᵥ pulse j q x s t) k‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
  rw [Complex.sq_norm]
  have hsum : x^2+s^2+t^2=1 := by nlinarith [congrArg (fun r : ℝ => r^2) h1]
  have hsqrt : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 3^4=9 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hsqrt];norm_num
  fin_cases j <;> fin_cases k <;>
    simp [synthesis,pulse,rot,omega,dotProduct,Fin.sum_univ_succ,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im] <;> ring_nf <;>
    norm_num [hsqrt,h4] <;> try nlinarith [h1,h0,hsum]
  all_goals exact (sq_eq_one_iff.mp hq)

private theorem orbit (q x s t : ℝ) (hq : q^2=1) (h1 : x+s+t=1)
    (h0 : x*s+x*t+s*t=0) : ports (x^2) (s^2) (t^2) (q*x)∈Body := by
  classical
  apply mem_convexHull_of_exists_fintype (fun _ : Fin 3 => (1:ℝ)/3)
    (fun j => projector (pulse j q x s t)) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_succ])
  · intro j
    exact ⟨_,orbit_unit q x s t hq h1 h0 j,rfl⟩
  · ext i j
    have hqc : (q:ℂ)^2=1 := by exact_mod_cast hq
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ,ports,projector,pulse,rot,Complex.real_smul,star_mul',
        omega,Complex.ext_iff,Complex.mul_re,Complex.mul_im] <;>
        ring_nf <;> norm_num [Real.sq_sqrt] <;> try nlinarith
    all_goals first | exact sq_eq_one_iff.mp hq | constructor
    all_goals try simp only [← Complex.ofReal_pow, Complex.ofReal_re,Complex.ofReal_im]
    all_goals ring_nf
    all_goals norm_num [Real.sq_sqrt] <;> ring

private theorem corner_flat (q : ℝ) (hq : q^2=1) : ports 1 0 0 q∈Body := by
  simpa using orbit q 1 0 0 hq (by norm_num) (by norm_num)
private theorem corner_left : ports 0 1 0 0∈Body := by
  simpa using orbit 1 0 1 0 (by norm_num) (by norm_num) (by norm_num)
private theorem corner_right : ports 0 0 1 0∈Body := by
  simpa using orbit 1 0 0 1 (by norm_num) (by norm_num) (by norm_num)

private theorem between {a b x : ℝ} (hax : a≤x) (hxb : x≤b) :
    ∃ l : ℝ, 0≤l ∧ l≤1 ∧ (1-l)*a+l*b=x := by
  obtain he|hp := (hax.trans hxb).eq_or_lt
  · exact ⟨0,by norm_num,by norm_num,by linarith⟩
  · refine ⟨(x-a)/(b-a), div_nonneg (sub_nonneg.mpr hax) (by linarith),?_,?_⟩
    · apply (div_le_one (by linarith)).mpr;linarith
    · field_simp;ring

private theorem low {P U V h : ℝ} (hp : 0≤P) (hu : 0≤U) (hv : 0≤V)
    (hn : P+U+V=1) (hz : 0≤h) (hl : h≤P) : ports P U V h∈Body := by
  have simplex (q : ℝ) (hq : q^2=1) : ports P U V (P*q)∈Body := by
    by_cases he : U+V=0
    · have eu : U=0 := by linarith
      have ev : V=0 := by linarith
      have ep : P=1 := by linarith
      simpa [eu,ev,ep] using corner_flat q hq
    have hpos : 0<U+V := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm he)
    let a := U/(U+V)
    let b := V/(U+V)
    have ha : 0≤a := div_nonneg hu hpos.le
    have hb : 0≤b := div_nonneg hv hpos.le
    have hab : a+b=1 := by dsimp [a,b];field_simp
    have hmid := mix ha hb hab corner_left corner_right
    simp at hmid
    have hh := mix hp hpos.le (by linarith : P+(U+V)=1) (corner_flat q hq) hmid
    simpa [a,b,he,mul_div_cancel₀] using hh
  obtain ⟨l,hl0,hl1,he⟩ := between (by linarith : -P≤h) hl
  have hh := mix (sub_nonneg.mpr hl1) hl0 (by ring : 1-l+l=1)
    (simplex (-1) (by norm_num)) (simplex 1 (by norm_num))
  convert hh using 1 <;> congr 1 <;> norm_num at * <;> linarith <;> ring


private theorem high {P U V h : ℝ} (hp : 0≤P) (hu : 0≤U) (hv : 0≤V)
    (hn : P+U+V=1) (hph : P<h) (hh : h^2≤P) (hm : h≤P+Real.sqrt (U*V)) :
    ports P U V h∈Body := by
  have hlt : h<1 := by nlinarith [sq_nonneg (h-1)]
  let x := (h-P)/(1-h)
  have hxrel : x*(1-h)=h-P := by dsimp [x];field_simp
  have hx0 : 0≤x := div_nonneg (by linarith) (by linarith)
  have hxh : x≤h := by apply (div_le_iff₀ (by linarith : 0<1-h)).mpr;nlinarith
  have hx1 : x<1 := lt_of_le_of_lt hxh hlt
  let k := (1-h)/(1-x)
  have hkrel : k*(1-x)=1-h := by dsimp [k]; field_simp
  have hk0 : 0≤k := div_nonneg (by linarith) (by linarith)
  have hk1 : k≤1 := by apply (div_le_one (by linarith : 0<1-x)).mpr;linarith
  have hkP : (1-k)+k*x^2=P := by
    linear_combination -(1+x)*hkrel - hxrel
  let y := Real.sqrt ((1-x)*(1+3*x))
  let s := (1-x+y)/2
  let t := (1-x-y)/2
  have hy : y^2=(1-x)*(1+3*x) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hsum : x+s+t=1 := by dsimp [s,t];ring
  have hprod : s*t= -x*(1-x) := by dsimp [s,t];nlinarith
  have hpair : x*s+x*t+s*t=0 := by linear_combination x*hsum + hprod
  have hnorm : x^2+s^2+t^2=1 := by nlinarith [congrArg (fun z : ℝ => z^2) hsum]
  have orbit_mix (s t : ℝ) (hs : x+s+t=1) (ht : x*s+x*t+s*t=0) :
      ports P (k*s^2) (k*t^2) h∈Body := by
    have c := mix (sub_nonneg.mpr hk1) hk0 (by ring : 1-k+k=1)
      (corner_flat 1 (by norm_num)) (orbit 1 x s t (by norm_num) hs ht)
    simpa only [mul_one,zero_mul,mul_zero,zero_add,one_mul,hkP,
      show 1-k+k*x=h by nlinarith [hkrel]] using c
  let A := k*s^2
  let B := k*t^2
  have habs : A+B=U+V := by
    dsimp [A,B]
    linear_combination k*hnorm - hkP - hn
  have he : k*(s*t)= -(h-P) := by
    rw [hprod]
    calc
      _ = -x*(k*(1-x)) := by ring
      _ = _ := by rw [hkrel];linarith
  have hprodAB : A*B=(h-P)^2 := by
    dsimp [A,B]
    calc
      _ = (k*(s*t))^2 := by ring
      _ = _ := by rw [he];ring
  have hc : A*B≤U*V := by
    rw [hprodAB]
    have e : h-P≤Real.sqrt (U*V) := by linarith
    have t := pow_le_pow_left₀ (by linarith : 0≤h-P) e 2
    simpa [Real.sq_sqrt (mul_nonneg hu hv)] using t
  have side : (U-A)*(U-B)≤0 := by nlinarith only [hc,congrArg (fun z : ℝ => U*z) habs]
  have ab := orbit_mix s t hsum hpair
  have ba := orbit_mix t s (by linarith) (by nlinarith)
  have inter (A B : ℝ) (ha : A≤U) (hb : U≤B) (hs : A+B=U+V)
      (ab : ports P A B h∈Body) (ba : ports P B A h∈Body) : ports P U V h∈Body := by
    obtain ⟨l,hl0,hl1,e⟩ := between ha hb
    have m := mix (sub_nonneg.mpr hl1) hl0 (by ring : 1-l+l=1) ab ba
    have v : (1-l)*B+l*A=V := by linear_combination hs - e
    simpa only [e,v,show (1-l)*P+l*P=P by ring,show (1-l)*h+l*h=h by ring] using m
  obtain ⟨u,v⟩ | ⟨u,v⟩ := mul_nonpos_iff.mp side
  · exact inter A B (by linarith) (by linarith) habs ab ba
  · exact inter B A (by linarith) (by linarith) (by linarith) ba ab

private theorem population_sum {P U V h : ℝ} (hG : Toroidal (physical (ports P U V h))) :
    P+U+V=1 := by
  obtain ⟨ι,_,w,z,hw,hs,hu,he⟩ := hG
  have e := congrArg (fun X : Mat => (X 1 1).re) he
  have hz (i : ι) : z i 1*star (z i 1)=1 := by
    rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,hu];norm_num
  simp only [Matrix.sum_apply,Matrix.smul_apply,projector,hz] at e
  simpa [Complex.real_smul,add_assoc,
    physical,synthesis,ports,Matrix.mul_apply,Fin.sum_univ_succ,hs,Matrix.conjTranspose_apply]
    using e.symm

private theorem calibrated (P U V h : ℝ) (hz : 0≤h) :
    Toroidal (physical (ports P U V h)) ↔
      0≤P ∧ 0≤U ∧ 0≤V ∧ P+U+V=1 ∧ h^2≤P ∧ h≤P+Real.sqrt (U*V) := by
  constructor
  · intro hg
    obtain ⟨hp,hu,hv,e,f⟩ := necessary hz ((body_equiv _).mp hg)
    exact ⟨hp,hu,hv,population_sum hg,e,f⟩
  · rintro ⟨hp,hu,hv,hn,e,f⟩
    apply (body_equiv _).mpr
    rcases le_or_gt h P with le|lt
    · exact low hp hu hv hn hz le
    · exact high hp hu hv hn lt e f

private def phase (h : ℂ) : ℂ := if h=0 then 1 else h/(‖h‖:ℂ)

private theorem phase_unit (h : ℂ) : ‖phase h‖=1 := by
  by_cases h0 : h=0 <;> simp [phase,h0,norm_ne_zero_iff.mpr]

private theorem phase_rec (h : ℂ) : phase h*(‖h‖:ℂ)=h := by
  by_cases h0 : h=0 <;> simp [phase,h0]

private def rotate (d : Vec) (M : Mat) : Mat := fun i j => d i*M i j*star (d j)

private theorem rotate_law {G : Mat} (law : Toroidal G) (d : Vec) (hd : ∀ j,‖d j‖=1) :
    Toroidal (rotate d G) := by
  obtain ⟨ι,_,w,z,hw,hs,hu,he⟩ := law
  refine ⟨ι,inferInstance,w,fun i j => d j*z i j,hw,hs,?_,?_⟩
  · intro i j;simp [hd,hu]
  · rw [← he]
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,projector,rotate,Complex.real_smul,
      Finset.mul_sum,Finset.sum_mul,star_mul']
    apply Finset.sum_congr rfl;intro k _;ring

private theorem rotate_iff (G : Mat) (d : Vec) (hd : ∀ j,‖d j‖=1) :
    Toroidal (rotate d G) ↔ Toroidal G := by
  refine ⟨fun h => ?_,fun h => rotate_law h d hd⟩
  have back := rotate_law h (star d) (fun i => by simpa using hd i)
  have hu (i : Fin 4) : d i*star (d i)=1 := by
    rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,hd];norm_num
  convert back using 1
  ext i j
  dsimp [rotate]
  calc
    _ = (d i*star (d i))*G i j*(d j*star (d j)) := by rw [hu,hu];ring
    _ = _ := by simp <;> ring

/-- Full physical path matrix with a common complex outer-to-reference coherence. -/
def endpoint (P U V : ℝ) (h : ℂ) : Mat :=
  physical !![1,star h,0,0;h,P,0,0;0,0,U,0;0,0,0,V]

private theorem endpoint_rotate (P U V : ℝ) (h : ℂ) :
    endpoint P U V h=rotate ![star (phase h),1,1,1] (physical (ports P U V ‖h‖)) := by
  have unit : phase h*star (phase h)=1 := by
    rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,phase_unit];norm_num
  have bar : star (phase h)*(‖h‖:ℂ)=star h := by
    simpa [mul_comm] using congrArg star (phase_rec h)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [endpoint,rotate,physical,synthesis,ports,Matrix.mul_apply,Fin.sum_univ_succ,
      Matrix.conjTranspose_apply,unit,mul_comm,bar,phase_rec] <;>
      first | simpa [mul_comm] using (phase_rec h).symm | simpa [mul_comm] using bar.symm |
        simpa [mul_comm] using unit.symm

/-- Finite realizability of the entire physical matrix, including its calibrated
outer-reference coherence. Inputs can have invalid populations or arbitrary complex phase. -/
theorem classification (P U V : ℝ) (h : ℂ) :
    Toroidal (endpoint P U V h) ↔ 0≤P ∧ 0≤U ∧ 0≤V ∧ P+U+V=1 ∧
      ‖h‖^2≤P ∧ ‖h‖≤P+Real.sqrt (U*V) := by
  rw [endpoint_rotate,rotate_iff _ _ (by intro i;fin_cases i <;> simp [phase_unit])]
  exact calibrated P U V ‖h‖ (norm_nonneg _)

end D5.S3.Quantum.Measurement.Clock.CyclicPhaseCorrelationBody

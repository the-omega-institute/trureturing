/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersAllConstantRelativeObstruction
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersAllConstantRelativeObstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Both actual relative complex components exclude entirely constant nonpure Fourier profiles. -/
import D5.S3.Quantum.FourierCircuit.Axial.KramersTwoChirpInterference
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersAllConstantRelativeObstruction
open KramersCommonPhaseAutocorrelation KramersTwoChirpInterference

private theorem cubic_other (x y : ℂ) (hx : x^3=1) (hy : y^3=1) (hx1 : x≠1)
    (hy1 : y≠1) (hyx : y≠x) : y=x^2 := by
  have hfac : (x-1)*(x^2+x+1)=0 := by linear_combination hx
  have hq := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hx1)
  have hp : (y-1)*(y-x)*(y-x^2)=0 := by
    linear_combination hy+(x*(y-1)-y^2+1)*hq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (mul_ne_zero (sub_ne_zero.mpr hy1) (sub_ne_zero.mpr hyx)))

private theorem unit_ne_zero (z : ℂ) (h : z*conj z=1) : z≠0 := by
  intro hz
  rw [hz,zero_mul] at h
  norm_num at h

private theorem unit_cube_conj (z : ℂ) (hu : z*conj z=1) (hc : z^3=1) : conj z=z^2 := by
  apply (mul_left_cancel₀ (unit_ne_zero z hu))
  rw [hu]
  linear_combination -hc

private theorem cubic_row_data (w : ℂ) (a : Fin 3 → ℂ)
    (hw : w^2+w+1=0) (hcw : conj w=w^2)
    (ha : a 0≠0) (hm : ∀ i, Complex.normSq (a i)=Complex.normSq (a 0))
    (hf : cross a a=0) :
    ∃ r : Fin 3 → ℂ, r 0=1 ∧ (∀ i, r i^3=1) ∧
      (∀ i, r i*conj (r i)=1) ∧ (∀ i, a i=a 0*r i) ∧ r 1*r 2≠1 := by
  obtain ⟨e,he0,he⟩ := constant_flat_phase_roots w a hw ha hm hf
  let r : Fin 3 → ℂ := fun i=>w^(e i).val
  have hw3 : w^3=1 := by linear_combination (w-1)*hw
  have hwU : w*conj w=1 := by rw [hcw]; linear_combination hw3
  have hr0 : r 0=1 := by simp [r,he0]
  have hrC (i : Fin 3) : r i^3=1 := by
    dsimp [r]
    rw [←pow_mul,mul_comm,pow_mul,hw3,one_pow]
  have hrU (i : Fin 3) : r i*conj (r i)=1 := by
    dsimp [r]
    rw [map_pow,←mul_pow,hwU,one_pow]
  have hrepr (i : Fin 3) : a i=a 0*r i := he i
  have hprod : r 1*r 2≠1 := by
    intro hh
    have hr2 : r 2=conj (r 1) := by
      apply mul_left_cancel₀ (unit_ne_zero (r 1) (hrU 1))
      rw [hh,hrU]
    have hR : conj (r 1)=r 1^2 := unit_cube_conj (r 1) (hrU 1) (hrC 1)
    have hc0 : cross r r=0 := by
      unfold cross at hf ⊢
      rw [hrepr 0,hrepr 1,hrepr 2] at hf
      simp only [map_mul] at hf
      have hfac : a 0*conj (a 0)*(r 0*conj (r 1)+r 1*conj (r 2)+r 2*conj (r 0))=0 := by
        linear_combination hf
      exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero ha (by simpa using ha))
    unfold cross at hc0
    rw [hr0,hr2,Complex.conj_conj,map_one,one_mul,mul_one,hR] at hc0
    have hz : 3*r 1^2=0 := by linear_combination hc0
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 (unit_ne_zero _ (hrU 1)))) hz
  exact ⟨r,hr0,hrC,hrU,hrepr,hprod⟩

private theorem phase_pair_forces_one (P Q P' Q' chi sig tau : ℂ)
    (hP : P≠0) (hQ : Q≠0) (hP' : P'≠0) (hQ' : Q'≠0)
    (hneq : P'*Q-P*Q'≠0)
    (hchi : chi^3=1) (hsig : sig^3=1) (htau : tau^3=1)
    (h1 : P+Q*chi=(P+Q)*sig) (h2 : P'+Q'*chi=(P'+Q')*tau) : chi=1 := by
  by_contra hchi1
  have hs1 : sig≠1 := by
    intro h
    rw [h] at h1
    have hh : Q*(chi-1)=0 := by linear_combination h1
    exact (mul_ne_zero hQ (sub_ne_zero.mpr hchi1)) hh
  have hsc : sig≠chi := by
    intro h
    rw [h] at h1
    have hh : P*(chi-1)=0 := by linear_combination -h1
    exact (mul_ne_zero hP (sub_ne_zero.mpr hchi1)) hh
  have ht1 : tau≠1 := by
    intro h
    rw [h] at h2
    have hh : Q'*(chi-1)=0 := by linear_combination h2
    exact (mul_ne_zero hQ' (sub_ne_zero.mpr hchi1)) hh
  have htc : tau≠chi := by
    intro h
    rw [h] at h2
    have hh : P'*(chi-1)=0 := by linear_combination -h2
    exact (mul_ne_zero hP' (sub_ne_zero.mpr hchi1)) hh
  have he : sig=tau := (cubic_other chi sig hchi hsig hchi1 hs1 hsc).trans
    (cubic_other chi tau hchi htau hchi1 ht1 htc).symm
  rw [←he] at h2
  have hh : (P'*Q-P*Q')*(chi-sig)=0 := by linear_combination P'*h1-P*h2
  exact (mul_ne_zero hneq (sub_ne_zero.mpr hsc.symm)) hh

/-- Literal two relative complex components cannot both be flat positive
constant-modulus rows when all four original components are likewise flat
positive constant-modulus rows. Distinct masses are not assumed. -/
theorem actual_nonpure_all_constant_obstruction
    (w : ℂ) (a b c d : Fin 3 → ℂ)
    (hw : w^2+w+1=0) (hcw : conj w=w^2)
    (ha : a 0≠0) (hb : b 0≠0) (hc : c 0≠0) (hd : d 0≠0)
    (hu : Complex.normSq (c 0)+Complex.normSq (d 0)=1)
    (hma : ∀ i, Complex.normSq (a i)=Complex.normSq (a 0))
    (hmb : ∀ i, Complex.normSq (b i)=Complex.normSq (b 0))
    (hmc : ∀ i, Complex.normSq (c i)=Complex.normSq (c 0))
    (hmd : ∀ i, Complex.normSq (d i)=Complex.normSq (d 0))
    (hfa : cross a a=0) (hfb : cross b b=0) (hfc : cross c c=0) (hfd : cross d d=0)
    (F G : Fin 3 → ℂ)
    (hF : F=firstRelative a b c d 1 1 1 1) (hG : G=secondRelative a b c d 1 1 1 1)
    (hF0 : F 0≠0) (hG0 : G 0≠0)
    (hmF : ∀ i, Complex.normSq (F i)=Complex.normSq (F 0))
    (hmG : ∀ i, Complex.normSq (G i)=Complex.normSq (G 0))
    (hfF : cross F F=0) (hfG : cross G G=0) : False := by
  obtain ⟨r,r0,rC,rU,hr,rT⟩ := cubic_row_data w a hw hcw ha hma hfa
  obtain ⟨s,s0,sC,sU,hs,sT⟩ := cubic_row_data w b hw hcw hb hmb hfb
  obtain ⟨t,t0,tC,tU,ht,tT⟩ := cubic_row_data w c hw hcw hc hmc hfc
  obtain ⟨u,u0,uC,uU,huR,uT⟩ := cubic_row_data w d hw hcw hd hmd hfd
  obtain ⟨v,v0,vC,vU,hv,vT⟩ := cubic_row_data w F hw hcw hF0 hmF hfF
  obtain ⟨z,z0,zC,zU,hz,zT⟩ := cubic_row_data w G hw hcw hG0 hmG hfG
  let P:=conj (a 0)*c 0
  let Q:=b 0*conj (d 0)
  let P':=conj (a 0)*d 0
  let Q':= -(b 0*conj (c 0))
  have hP : P≠0 := mul_ne_zero (by simpa using ha) hc
  have hQ : Q≠0 := mul_ne_zero hb (by simpa using hd)
  have hP' : P'≠0 := mul_ne_zero (by simpa using ha) hd
  have hQ' : Q'≠0 := neg_ne_zero.mpr (mul_ne_zero hb (by simpa using hc))
  have hneq : P'*Q-P*Q'≠0 := by
    have he : P'*Q-P*Q'=(conj (a 0)*b 0)*(c 0*conj (c 0)+d 0*conj (d 0)) := by
      dsimp [P,Q,P',Q']; ring
    rw [he,Complex.mul_conj,Complex.mul_conj,←Complex.ofReal_add,hu,Complex.ofReal_one,mul_one]
    exact mul_ne_zero (by simpa using ha) hb
  have hFp : F 0=P+Q := by rw [hF]; simp [firstRelative,P,Q]
  have hGp : G 0=P'+Q' := by rw [hG]; simp [secondRelative,P',Q',sub_eq_add_neg]
  let chi := fun i=>r i*s i*conj (t i)*conj (u i)
  let xi := fun i=>conj (r i)*t i
  let xi' := fun i=>conj (r i)*u i
  have hchiC (i : Fin 3) : (chi i)^3=1 := by simp [chi,mul_pow,←map_pow,rC,sC,tC,uC]
  have hxiC (i : Fin 3) : (xi i)^3=1 := by simp [xi,mul_pow,←map_pow,rC,tC]
  have hxi'C (i : Fin 3) : (xi' i)^3=1 := by simp [xi',mul_pow,←map_pow,rC,uC]
  have hxiU (i : Fin 3) : xi i*conj (xi i)=1 := by
    dsimp [xi]; simp only [map_mul,Complex.conj_conj]
    calc
      _=(r i*conj (r i))*(t i*conj (t i)) := by ring
      _=1 := by rw [rU,tU,mul_one]
  have hxi'U (i : Fin 3) : xi' i*conj (xi' i)=1 := by
    dsimp [xi']; simp only [map_mul,Complex.conj_conj]
    calc
      _=(r i*conj (r i))*(u i*conj (u i)) := by ring
      _=1 := by rw [rU,uU,mul_one]
  have hFrow (i : Fin 3) : F i=xi i*(P+Q*chi i) := by
    rw [hF]; simp only [firstRelative,one_mul,hr i,hs i,ht i,huR i,map_mul]
    dsimp [xi,P,Q,chi]
    linear_combination -(b 0*conj (d 0)*s i*conj (u i)*t i*conj (t i))*rU i
      -(b 0*conj (d 0)*s i*conj (u i))*tU i
  have hGrow (i : Fin 3) : G i=xi' i*(P'+Q'*chi i) := by
    rw [hG]; simp only [secondRelative,one_mul,hr i,hs i,ht i,huR i,map_mul]
    dsimp [xi',P',Q',chi]

    linear_combination (b 0*conj (c 0)*s i*conj (t i)*u i*conj (u i))*rU i
      +(b 0*conj (c 0)*s i*conj (t i))*uU i
  have hchi1 (i : Fin 3) : chi i=1 := by
    let sig := conj (xi i)*v i
    let tau := conj (xi' i)*z i
    have hsC : sig^3=1 := by simp [sig,mul_pow,←map_pow,hxiC,vC]
    have htC : tau^3=1 := by simp [tau,mul_pow,←map_pow,hxi'C,zC]
    have he1 := hFrow i
    rw [hv i,hFp] at he1
    have he2 := hGrow i
    rw [hz i,hGp] at he2
    have h1 : P+Q*chi i=(P+Q)*sig := by
      dsimp [sig]
      linear_combination -conj (xi i)*he1-(P+Q*chi i)*hxiU i
    have h2 : P'+Q'*chi i=(P'+Q')*tau := by
      dsimp [tau]
      linear_combination -conj (xi' i)*he2-(P'+Q'*chi i)*hxi'U i
    exact phase_pair_forces_one P Q P' Q' (chi i) sig tau hP hQ hP' hQ' hneq (hchiC i) hsC htC h1 h2
  have hvxi (i : Fin 3) : v i=xi i := by
    have he := hFrow i
    rw [hv i,hFp,hchi1 i,mul_one] at he
    have hh : (P+Q)*(v i-xi i)=0 := by linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by simpa [hFp] using hF0))
  have hzxi (i : Fin 3) : z i=xi' i := by
    have he := hGrow i
    rw [hz i,hGp,hchi1 i,mul_one] at he
    have hh : (P'+Q')*(z i-xi' i)=0 := by linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by simpa [hGp] using hG0))
  let R := r 1*r 2
  let S := s 1*s 2
  let T := t 1*t 2
  let U := u 1*u 2
  have hR3 : R^3=1 := by simp [R,mul_pow,rC]
  have hT3 : T^3=1 := by simp [T,mul_pow,tC]
  have hU3 : U^3=1 := by simp [U,mul_pow,uC]
  have hRU : R*conj R=1 := by
    dsimp [R]; rw [map_mul]
    calc
      _=(r 1*conj (r 1))*(r 2*conj (r 2)) := by ring
      _=1 := by rw [rU,rU,mul_one]
  have hTU : T*conj T=1 := by
    dsimp [T]; rw [map_mul]
    calc
      _=(t 1*conj (t 1))*(t 2*conj (t 2)) := by ring
      _=1 := by rw [tU,tU,mul_one]
  have hUU : U*conj U=1 := by
    dsimp [U]; rw [map_mul]
    calc
      _=(u 1*conj (u 1))*(u 2*conj (u 2)) := by ring
      _=1 := by rw [uU,uU,mul_one]
  have hVT : conj R*T≠1 := by
    intro hh
    apply vT
    rw [hvxi 1,hvxi 2]
    dsimp [xi,R,T] at hh ⊢
    rw [map_mul] at hh
    linear_combination hh
  have hZT : conj R*U≠1 := by
    intro hh
    apply zT
    rw [hzxi 1,hzxi 2]
    dsimp [xi',R,U] at hh ⊢
    rw [map_mul] at hh
    linear_combination hh
  have hTR : T≠R := by intro hh; rw [hh,mul_comm] at hVT; exact hVT hRU
  have hUR : U≠R := by intro hh; rw [hh,mul_comm] at hZT; exact hZT hRU
  have hT : T=R^2 := cubic_other R T hR3 hT3 rT tT hTR
  have hU : U=R^2 := cubic_other R U hR3 hU3 rT uT hUR
  have htag : R*S*conj T*conj U=1 := by
    calc
      _=chi 1*chi 2 := by dsimp [R,S,T,U,chi]; simp only [map_mul]; ring
      _=1 := by rw [hchi1,hchi1,mul_one]
  have hmul : R*S=T*U := by
    calc
      _=(R*S)*((T*conj T)*(U*conj U)) := by rw [hTU,hUU,mul_one,mul_one]
      _=(R*S*conj T*conj U)*(T*U) := by ring
      _=T*U := by rw [htag,one_mul]
  rw [hT,hU] at hmul
  have hh : R*(S-1)=0 := by linear_combination hmul+R*hR3
  exact sT (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (unit_ne_zero R hRU)))

#print axioms actual_nonpure_all_constant_obstruction
end D5.S3.Quantum.FourierCircuit.Axial.KramersAllConstantRelativeObstruction

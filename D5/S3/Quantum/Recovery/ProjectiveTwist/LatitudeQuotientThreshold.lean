/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/LatitudeQuotientThreshold
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/LatitudeQuotientThreshold
   mirror-E: none(waiver:fixed-four-record-source-latitude-quotient-threshold)
   anchors: []
   utility: none
   digest: A sharp common Fourier quotient lower bound and witness vary exactly with the source latitude throughout a nontrivial interval. -/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace RTLatitude
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
def den (b : R) := 2*b^3+2*b^2-3*b+1
private theorem den_pos (b : R) (h₀ : 1/5 ≤ b) (h₁ : b ≤ 1/4) : 0 < den b := by
  let x := 20*b-4
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ 1-x := by dsimp [x]; linarith
  have hsum : 0 < x + (1-x) := by linarith
  have hpoly : (12000:R) * den b =
    5952*x^0*(1-x)^3 + 16680*x^1*(1-x)^2 + 15600*x^2*(1-x)^1 + 4875*x^3*(1-x)^0 := by dsimp [x,den]; ring
  have hcmp : (4875:R) * (x+(1-x))^3 ≤ 12000*den b := by
    rw [hpoly]
    have he : (4875:R) * (x+(1-x))^3 =
      4875*x^0*(1-x)^3 + 14625*x^1*(1-x)^2 + 14625*x^2*(1-x)^1 + 4875*x^3*(1-x)^0 := by ring
    rw [he]
    have hf : 0 ≤ 1077*x^0*(1-x)^3 + 2055*x^1*(1-x)^2 + 975*x^2*(1-x)^1 + 0*x^3*(1-x)^0 := by positivity
    linarith only [hf]
  have hp : 0 < (4875:R) * (x+(1-x))^3 := by positivity
  linarith only [hcmp,hp]

def xn (b : R) := -4*b^3+12*b^2-10*b+3
private theorem xn_pos (b : R) (h₀ : 1/5 ≤ b) (h₁ : b ≤ 1/4) : 0 < xn b := by
  let x := 20*b-4
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ 1-x := by dsimp [x]; linarith
  have hsum : 0 < x + (1-x) := by linarith
  have hpoly : (6000:R) * xn b =
    8688*x^0*(1-x)^3 + 24360*x^1*(1-x)^2 + 22800*x^2*(1-x)^1 + 7125*x^3*(1-x)^0 := by dsimp [x,xn]; ring
  have hcmp : (7125:R) * (x+(1-x))^3 ≤ 6000*xn b := by
    rw [hpoly]
    have he : (7125:R) * (x+(1-x))^3 =
      7125*x^0*(1-x)^3 + 21375*x^1*(1-x)^2 + 21375*x^2*(1-x)^1 + 7125*x^3*(1-x)^0 := by ring
    rw [he]
    have hf : 0 ≤ 1563*x^0*(1-x)^3 + 2985*x^1*(1-x)^2 + 1425*x^2*(1-x)^1 + 0*x^3*(1-x)^0 := by positivity
    linarith only [hf]
  have hp : 0 < (7125:R) * (x+(1-x))^3 := by positivity
  linarith only [hcmp,hp]

def zn (b : R) := -16*b^4+16*b^3+2*b^2-4*b+1
private theorem zn_pos (b : R) (h₀ : 1/5 ≤ b) (h₁ : b ≤ 1/4) : 0 < zn b := by
  let x := 20*b-4
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ 1-x := by dsimp [x]; linarith
  have hsum : 0 < x + (1-x) := by linarith
  have hpoly : (30000:R) * zn b =
    11472*x^0*(1-x)^4 + 43200*x^1*(1-x)^3 + 61350*x^2*(1-x)^2 + 39000*x^3*(1-x)^1 + 9375*x^4*(1-x)^0 := by dsimp [x,zn]; ring
  have hcmp : (9375:R) * (x+(1-x))^4 ≤ 30000*zn b := by
    rw [hpoly]
    have he : (9375:R) * (x+(1-x))^4 =
      9375*x^0*(1-x)^4 + 37500*x^1*(1-x)^3 + 56250*x^2*(1-x)^2 + 37500*x^3*(1-x)^1 + 9375*x^4*(1-x)^0 := by ring
    rw [he]
    have hf : 0 ≤ 2097*x^0*(1-x)^4 + 5700*x^1*(1-x)^3 + 5100*x^2*(1-x)^2 + 1500*x^3*(1-x)^1 + 0*x^4*(1-x)^0 := by positivity
    linarith only [hf]
  have hp : 0 < (9375:R) * (x+(1-x))^4 := by positivity
  linarith only [hcmp,hp]

def optN (b : R) := -(32*b^6-96*b^5+148*b^4-136*b^3+68*b^2-16*b+1)
private theorem optN_pos (b : R) (h₀ : 1/5 ≤ b) (h₁ : b ≤ 1/4) : 0 < optN b := by
  let x := 20*b-4
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ 1-x := by dsimp [x]; linarith
  have hsum : 0 < x + (1-x) := by linarith
  have hpoly : (6000000:R) * optN b =
    2159232*x^0*(1-x)^6 + 13282560*x^1*(1-x)^5 + 33799200*x^2*(1-x)^4 + 45594000*x^3*(1-x)^3 + 34421250*x^4*(1-x)^2 + 13800000*x^5*(1-x)^1 + 2296875*x^6*(1-x)^0 := by dsimp [x,optN]; ring
  have hcmp : (2159232:R) * (x+(1-x))^6 ≤ 6000000*optN b := by
    rw [hpoly]
    have he : (2159232:R) * (x+(1-x))^6 =
      2159232*x^0*(1-x)^6 + 12955392*x^1*(1-x)^5 + 32388480*x^2*(1-x)^4 + 43184640*x^3*(1-x)^3 + 32388480*x^4*(1-x)^2 + 12955392*x^5*(1-x)^1 + 2159232*x^6*(1-x)^0 := by ring
    rw [he]
    have hf : 0 ≤ 0*x^0*(1-x)^6 + 327168*x^1*(1-x)^5 + 1410720*x^2*(1-x)^4 + 2409360*x^3*(1-x)^3 + 2032770*x^4*(1-x)^2 + 844608*x^5*(1-x)^1 + 137643*x^6*(1-x)^0 := by positivity
    linarith only [hf]
  have hp : 0 < (2159232:R) * (x+(1-x))^6 := by positivity
  linarith only [hcmp,hp]

def sc (b : R) := (1-b)*den b
def yN (b : R) := (1-2*b)^2*(1+2*b-2*b^2)
def pN (b : R) := 2*(1-b)*xn b
def lN (b : R) := (1-b)^2*((1-2*b)^2+2*b^2)
def mN (b : R) := (1-2*b)^3
def nN (b : R) := (1-2*b)^2*(2*b^2-2*b+1)^2
def cN (b : R) := (1-b)^2*(4*b^4-4*b^3+6*b^2-4*b+1)
def v0 (b x0 _x1 x2 x3 : R) := (1-b)^2*x0+b^2*x2+2*(1-b)*b*x3
def v1 (b x0 x1 _x2 x3 : R) := 2*(1-b)*b*x0+(1-b)^2*x1+b^2*x3
def v2 (b x0 x1 x2 _x3 : R) := b^2*x0+2*(1-b)*b*x1+(1-b)^2*x2
def v3 (b _x0 x1 x2 x3 : R) := b^2*x1+2*(1-b)*b*x2+(1-b)^2*x3
def feasible (b x0 x1 x2 x3 t : R) : Prop :=
  0≤x0 ∧ 0≤x1 ∧ 0≤x2 ∧ 0≤x3 ∧ x0+x1+x2+x3=1 ∧
  5/4-2*v0 b x0 x1 x2 x3≤t ∧ 1/8≤v1 b x0 x1 x2 x3 ∧
  1/8≤v2 b x0 x1 x2 x3 ∧ 1/8≤v3 b x0 x1 x2 x3
private theorem scale_pos (b : R) (ha : 1/5≤b) (hb : b≤1/4) : 0<sc b := by
  exact mul_pos (by linarith) (den_pos b ha hb)

/-- Uniform sharp quotient relaxation lower bound for an entire source latitude interval. -/
theorem lower (b x0 x1 x2 x3 t : R) (ha : 1/5≤b) (hb : b≤1/4)
    (h : feasible b x0 x1 x2 x3 t) : optN b/(4*sc b)≤t := by
  rcases h with ⟨h0,h1,h2,h3,hs,ht,hb1,hb2,hb3⟩
  have hsc := scale_pos b ha hb
  have hh : sc b*v0 b x0 x1 x2 x3 + lN b*v2 b x0 x1 x2 x3 +
      mN b*v3 b x0 x1 x2 x3 + nN b*x1 = cN b := by
    unfold v0 v2 v3 sc den lN mN nN cN
    linear_combination ((1-b)^2*(4*b^4-4*b^3+6*b^2-4*b+1))*hs
  have imp : optN b=5*sc b-8*cN b+lN b+mN b := by
    unfold optN sc den cN lN mN
    ring
  have hl : 0≤lN b := by unfold lN; positivity
  have hb' : 0≤1-2*b := by linarith
  have hm : 0≤mN b := by unfold mN; positivity
  have hn : 0≤nN b := by unfold nN; positivity
  have hc2 := mul_le_mul_of_nonneg_left hb2 hl
  have hc3 := mul_le_mul_of_nonneg_left hb3 hm
  have hx := mul_nonneg hn h1
  have ht' := mul_le_mul_of_nonneg_left ht hsc.le
  rw [mul_sub] at ht'
  rw [←mul_assoc] at ht'
  apply (div_le_iff₀ (by positivity : 0 < 4*sc b)).mpr
  linarith only [hh,imp,hc2,hc3,hx,ht']

/-- The sharp witness is positive on three physical quotient Fourier weights. -/
theorem attains (b : R) (ha : 1/5≤b) (hb : b≤1/4) :
    feasible b (pN b/(8*sc b)) 0 (yN b/(8*sc b)) (zn b/(8*sc b)) (optN b/(4*sc b)) := by
  have hsc := scale_pos b ha hb
  have hden : 8*sc b ≠ 0 := by positivity
  have hd : sc b ≠ 0 := ne_of_gt hsc
  have hbp : 0 ≤ b := by linarith
  have hbl : 0 ≤ 1-b := by linarith
  have hx := xn_pos b ha hb
  have hz := zn_pos b ha hb
  have ht := optN_pos b ha hb
  have hxp : 0 ≤ pN b := by unfold pN; positivity
  have hyp : 0 ≤ yN b := by
    unfold yN
    have he : 1+2*b-2*b^2=1+2*b*(1-b) := by ring
    rw [he]
    positivity
  have e0 : v0 b (pN b/(8*sc b)) 0 (yN b/(8*sc b)) (zn b/(8*sc b)) =
      5/8-optN b/(8*sc b) := by
    unfold v0
    field_simp [hd]
    simp only [sc,den,pN,xn,yN,zn,optN]
    ring
  have e1 : v1 b (pN b/(8*sc b)) 0 (yN b/(8*sc b)) (zn b/(8*sc b)) =
      1/8+optN b/(8*sc b) := by
    unfold v1
    field_simp [hd]
    simp only [sc,den,pN,xn,zn,optN]
    ring
  have e2 : v2 b (pN b/(8*sc b)) 0 (yN b/(8*sc b)) (zn b/(8*sc b)) = 1/8 := by
    unfold v2
    field_simp [hd]
    simp only [sc,den,pN,xn,yN]
    ring
  have e3 : v3 b (pN b/(8*sc b)) 0 (yN b/(8*sc b)) (zn b/(8*sc b)) = 1/8 := by
    unfold v3
    field_simp [hd]
    simp only [sc,den,yN,zn]
    ring
  refine ⟨by positivity,le_rfl,by positivity,by positivity,?_,?_,?_,e2.ge,e3.ge⟩
  · field_simp [hd]
    simp only [sc,den,pN,xn,yN,zn]
    ring
  · rw [e0]
    have hh : 2*(optN b/(8*sc b)) = optN b/(4*sc b) := by field_simp [hd]; ring
    linarith only [hh]
  · rw [e1]
    have hh : 0 ≤ optN b/(8*sc b) := by positivity
    linarith only [hh]
/-- Equality in the lower bound kills both nonpreferred phase sectors and
the absent quotient sector. This is stronger than the averaged bound. -/
theorem equality_forces_sectors (b x0 x1 x2 x3 t : R) (ha : 1/5≤b) (hb : b≤1/4)
    (h : feasible b x0 x1 x2 x3 t) (hte : t=optN b/(4*sc b)) :
    x1=0 ∧ v2 b x0 x1 x2 x3=1/8 ∧ v3 b x0 x1 x2 x3=1/8 ∧
      5/4-2*v0 b x0 x1 x2 x3=t := by
  rcases h with ⟨h0,h1,h2,h3,hs,ht,hb1,hb2,hb3⟩
  have hsc := scale_pos b ha hb
  have hh : sc b*v0 b x0 x1 x2 x3 + lN b*v2 b x0 x1 x2 x3 +
      mN b*v3 b x0 x1 x2 x3 + nN b*x1 = cN b := by
    unfold v0 v2 v3 sc den lN mN nN cN
    linear_combination ((1-b)^2*(4*b^4-4*b^3+6*b^2-4*b+1))*hs
  have imp : optN b=5*sc b-8*cN b+lN b+mN b := by
    unfold optN sc den cN lN mN
    ring
  have hb0 : 0<b := by linarith
  have ha0 : 0<1-b := by linarith
  have hb' : 0<1-2*b := by linarith
  have hl : 0<lN b := by unfold lN; positivity
  have hm : 0<mN b := by unfold mN; positivity
  have hn : 0<nN b := by
    unfold nN
    have e : 2*b^2-2*b+1=(1-b)^2+b^2 := by ring
    rw [e]
    positivity
  have hlin := (eq_div_iff (by positivity : (4:R)*sc b≠0)).mp hte
  have ht₀ := mul_nonneg hsc.le (sub_nonneg.mpr ht)
  have hc₂ := mul_nonneg hl.le (sub_nonneg.mpr hb2)
  have hc₃ := mul_nonneg hm.le (sub_nonneg.mpr hb3)
  have hx := mul_nonneg hn.le h1
  have zeros : sc b*(t-(5/4-2*v0 b x0 x1 x2 x3)) +
       2*(lN b*(v2 b x0 x1 x2 x3-1/8)) +
       2*(mN b*(v3 b x0 x1 x2 x3-1/8)) + 2*(nN b*x1) = 0 := by
    linear_combination (1/4:R)*hlin+(1/4:R)*imp+2*hh
  have xz : nN b*x1=0 := by linarith only [zeros,ht₀,hc₂,hc₃,hx]
  have yz : lN b*(v2 b x0 x1 x2 x3-1/8)=0 := by linarith only [zeros,ht₀,hc₂,hc₃,hx]
  have zz : mN b*(v3 b x0 x1 x2 x3-1/8)=0 := by linarith only [zeros,ht₀,hc₂,hc₃,hx]
  have tz : sc b*(t-(5/4-2*v0 b x0 x1 x2 x3))=0 := by linarith only [zeros,ht₀,hc₂,hc₃,hx]
  exact ⟨(mul_eq_zero.mp xz).resolve_left (ne_of_gt hn),
    sub_eq_zero.mp ((mul_eq_zero.mp yz).resolve_left (ne_of_gt hl)),
    sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_left (ne_of_gt hm)),
    (sub_eq_zero.mp ((mul_eq_zero.mp tz).resolve_left (ne_of_gt hsc))).symm⟩
/-- Uniform subquarter exclusion already at latitude 3/14. -/
theorem extended_subquarter (b x0 x1 x2 x3 t : R) (ha : 3/14≤b) (hb : b≤1/4)
    (h : feasible b x0 x1 x2 x3 t) : 1/4<t := by
  let x := 28*b-6
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ 1-x := by dsimp [x]; linarith
  have hsum : 0 < x + (1-x) := by linarith
  have hpoly : (225886080:R) * (optN b-sc b) =
    971760*x^0*(1-x)^6 + 27031200*x^1*(1-x)^5 + 115577280*x^2*(1-x)^4 + 211932840*x^3*(1-x)^3 + 198046485*x^4*(1-x)^2 + 93278850*x^5*(1-x)^1 + 17647350*x^6*(1-x)^0 := by dsimp [x,optN,sc,den]; ring
  have hcmp : (971760:R) * (x+(1-x))^6 ≤ 225886080*(optN b-sc b) := by
    rw [hpoly]
    have he : (971760:R) * (x+(1-x))^6 =
      971760*x^0*(1-x)^6 + 5830560*x^1*(1-x)^5 + 14576400*x^2*(1-x)^4 + 19435200*x^3*(1-x)^3 + 14576400*x^4*(1-x)^2 + 5830560*x^5*(1-x)^1 + 971760*x^6*(1-x)^0 := by ring
    rw [he]
    have hf : 0 ≤ 0*x^0*(1-x)^6 + 21200640*x^1*(1-x)^5 + 101000880*x^2*(1-x)^4 + 192497640*x^3*(1-x)^3 + 183470085*x^4*(1-x)^2 + 87448290*x^5*(1-x)^1 + 16675590*x^6*(1-x)^0 := by positivity
    linarith only [hf]
  have hp : 0 < (971760:R) * (x+(1-x))^6 := by positivity
  have hd : sc b<optN b := by linarith only [hcmp,hp]
  have hh : 1/5≤b := by linarith
  have hsc := scale_pos b hh hb
  have hlt : 1/4 < optN b/(4*sc b) := by
    apply (lt_div_iff₀ (by positivity : 0<4*sc b)).mpr
    linarith only [hd]
  exact lt_of_lt_of_le hlt (lower b x0 x1 x2 x3 t hh hb h)
/-- Exact numerical consequence of the continuous leakage bound and a
three-mode distance lower bound. The full matrix suppliers are written separately. -/
theorem rank_two_uniform_numeric_gap (d ell tStar : R)
    (hd : 0≤d) (hell : 0≤ell) (hleak : ell≤16*d) (ht : tStar≤1/2)
    (hrank : 1/16≤4*(16*d^2+8*tStar*ell)) : 1/5000<d := by
  by_contra! hsmall
  have hsq' := mul_le_mul_of_nonneg_left hsmall hd
  have hsq : d^2≤d/5000 := by
    convert hsq' using 1 <;> ring
  have hcap := mul_le_mul_of_nonneg_right ht hell
  linarith only [hsq,hcap,hleak,hrank,hsmall]

/-- At this source latitude the quotient optimum is below one quarter. Adding
the numerical gap 1/5000 from the conditional estimate above puts it above
one quarter. -/
theorem explicit_separating_latitude :
    optN (1063/5000:R)/(4*sc (1063/5000:R))<1/4 ∧
    1/4<optN (1063/5000:R)/(4*sc (1063/5000:R))+1/5000 := by
  norm_num [optN,sc,den]
end RTLatitude

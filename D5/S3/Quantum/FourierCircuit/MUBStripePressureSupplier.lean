/- GID: D5/S3/Quantum/FourierCircuit/MUBStripePressureSupplier
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/MUBStripePressureSupplier
   mirror-E: none(waiver:strict-bipartite-stripe-pressure-supplier)
   anchors: []
   utility: none
   digest: Literal signed scalar stripe pressure yields the exact polynomial obstruction and reconstructed Born value. -/
import D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Quantum.FourierCircuit.MUBStripePressureSupplier
open D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic
set_option maxHeartbeats 2000000

def F (p q : ℝ) : ℝ := 24*q^2+(A p)*q+B p
def N1 (p q : ℝ) : ℝ := (2:ℝ)*p^4*q^0+(4:ℝ)*p^3*q^1+(-22:ℝ)*p^3*q^0+(3:ℝ)*p^2*q^2+(-82:ℝ)*p^2*q^1+(-10:ℝ)*p^2*q^0+(-98:ℝ)*p^1*q^2+(8:ℝ)*p^1*q^1+(-2:ℝ)*p^1*q^0+(-48:ℝ)*p^0*q^3+(39:ℝ)*p^0*q^2+(6:ℝ)*p^0*q^1
def N2 (p q : ℝ) : ℝ := (-2:ℝ)*p^5*q^0+(27:ℝ)*p^4*q^0+(36:ℝ)*p^3*q^1+(-24:ℝ)*p^3*q^0+(-12:ℝ)*p^2*q^2+(-132:ℝ)*p^2*q^1+(42:ℝ)*p^2*q^0+(72:ℝ)*p^1*q^2+(252:ℝ)*p^1*q^1+(18:ℝ)*p^1*q^0+(192:ℝ)*p^0*q^3+(468:ℝ)*p^0*q^2+(36:ℝ)*p^0*q^1+(3:ℝ)*p^0*q^0
def D (p q : ℝ) : ℝ := (1:ℝ)*p^8*q^0+(2:ℝ)*p^7*q^1+(12:ℝ)*p^7*q^0+(1:ℝ)*p^6*q^2+(30:ℝ)*p^6*q^1+(36:ℝ)*p^6*q^0+(42:ℝ)*p^5*q^2+(66:ℝ)*p^5*q^1+(-12:ℝ)*p^5*q^0+(40:ℝ)*p^4*q^3+(159:ℝ)*p^4*q^2+(-306:ℝ)*p^4*q^1+(-74:ℝ)*p^4*q^0+(16:ℝ)*p^3*q^4+(288:ℝ)*p^3*q^3+(-564:ℝ)*p^3*q^2+(-362:ℝ)*p^3*q^1+(-12:ℝ)*p^3*q^0+(288:ℝ)*p^2*q^4+(-720:ℝ)*p^2*q^3+(-81:ℝ)*p^2*q^2+(234:ℝ)*p^2*q^1+(36:ℝ)*p^2*q^0+(192:ℝ)*p^1*q^5+(-624:ℝ)*p^1*q^4+(-96:ℝ)*p^1*q^3+(1002:ℝ)*p^1*q^2+(294:ℝ)*p^1*q^1+(12:ℝ)*p^1*q^0+(64:ℝ)*p^0*q^6+(-192:ℝ)*p^0*q^5+(-192:ℝ)*p^0*q^4+(488:ℝ)*p^0*q^3+(465:ℝ)*p^0*q^2+(42:ℝ)*p^0*q^1+(1:ℝ)*p^0*q^0
private def K (p q : ℝ) : ℝ := (-9792:ℝ)*p^8*q^0+(-1483776:ℝ)*p^7*q^0+(-235008:ℝ)*p^6*q^1+(282901248:ℝ)*p^6*q^0+(146092032:ℝ)*p^5*q^1+(-4203528192:ℝ)*p^5*q^0+(-5640192:ℝ)*p^4*q^2+(-4020475392:ℝ)*p^4*q^1+(9674782848:ℝ)*p^4*q^0+(-541458432:ℝ)*p^3*q^2+(16465600512:ℝ)*p^3*q^1+(-500954112:ℝ)*p^3*q^0+(1011253248:ℝ)*p^2*q^3+(-4538032128:ℝ)*p^2*q^2+(-47945986560:ℝ)*p^2*q^1+(-11894688000:ℝ)*p^2*q^0+(-21849440256:ℝ)*p^1*q^3+(-57601622016:ℝ)*p^1*q^2+(-8081068032:ℝ)*p^1*q^1+(-7619733504:ℝ)*p^1*q^0+(-12421693440:ℝ)*p^0*q^4+(-20854112256:ℝ)*p^0*q^3+(21424435200:ℝ)*p^0*q^2+(6619553280:ℝ)*p^0*q^1+(-119112768:ℝ)*p^0*q^0

theorem linear_remainder_certificate (p q : ℝ) :
    24^5*(4*N1 p q*N2 p q-9*D p q) =
      K p q*F p q+576*(U p*q+V p) := by
  unfold F A B K N1 N2 D U V
  ring

noncomputable def G (x : ℝ) : ℝ := 1+x
noncomputable def J (p x : ℝ) : ℝ := 2*x^2-2*x+p-1

theorem F_supplier (a b c p q : ℝ)
    (hs : a+b+c=0) (hp : p=a*b+b*c+c*a) (hq : q=a*b*c) :
    G a*(b*J p b)*(c*J p c)+G b*(a*J p a)*(c*J p c)+
      G c*(a*J p a)*(b*J p b) = F p q := by
  have hc : c = -a-b := by linarith
  unfold G J F A B
  rw [hp,hq,hc]
  ring

theorem N1_supplier (a b c p q : ℝ)
    (hs : a+b+c=0) (hp : p=a*b+b*c+c*a) (hq : q=a*b*c) :
    a^2*(J p a)^2*(G b)^2*(G c)^2+b^2*(J p b)^2*(G a)^2*(G c)^2+
      c^2*(J p c)^2*(G a)^2*(G b)^2 = N1 p q := by
  have hc : c = -a-b := by linarith
  unfold G J N1
  rw [hp,hq,hc]
  ring

theorem N2_supplier (a b c p q : ℝ)
    (hs : a+b+c=0) (hp : p=a*b+b*c+c*a) (hq : q=a*b*c) :
    (G a)^2*(J p b)^2*(J p c)^2+(G b)^2*(J p a)^2*(J p c)^2+
      (G c)^2*(J p a)^2*(J p b)^2 = N2 p q := by
  have hc : c = -a-b := by linarith
  unfold G J N2
  rw [hp,hq,hc]
  ring

theorem D_supplier (a b c p q : ℝ)
    (hs : a+b+c=0) (hp : p=a*b+b*c+c*a) (hq : q=a*b*c) :
    ((G a)*(G b)*(G c)*(J p a)*(J p b)*(J p c))^2 = D p q := by
  have hc : c = -a-b := by linarith
  unfold G J D
  rw [hp,hq,hc]
  ring

theorem linear_remainder_of_cleared (p q : ℝ)
    (hf : F p q=0) (hs : 4*N1 p q*N2 p q=9*D p q) : U p*q+V p=0 := by
  have he := linear_remainder_certificate p q
  rw [hf,mul_zero,zero_add,hs,sub_self,mul_zero] at he
  linarith

private theorem fraction_sum (x y z a b c : ℝ) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    (x/a+y/b+z/c)*(a*b*c)=x*b*c+y*a*c+z*a*b := by
  field_simp

private theorem fraction_square_sum (x y z a b c : ℝ) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    (x/a^2+y/b^2+z/c^2)*(a*b*c)^2=x*b^2*c^2+y*a^2*c^2+z*a^2*b^2 := by
  field_simp

theorem stripe_born_from_rational_pressure
    (a b c p q w : ℝ) (hab : a≤b) (hbc : b≤c) (hp0 : -1<p) (hp1 : p<0)
    (hs : a+b+c=0) (hp : p=a*b+b*c+c*a) (hq : q=a*b*c)
    (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (ga : G a≠0) (gb : G b≠0) (gc : G c≠0)
    (ja : J p a≠0) (jb : J p b≠0) (jc : J p c≠0)
    (hF : G a/(a*J p a)+G b/(b*J p b)+G c/(c*J p c)=0)
    (hS : ((a*J p a)^2/(G a)^2+(b*J p b)^2/(G b)^2+(c*J p c)^2/(G c)^2)*
          ((G a)^2/(J p a)^2+(G b)^2/(J p b)^2+(G c)^2/(J p c)^2)=(9:ℝ)/4)
    (hw : w=(3/2)*(phase p c)^2/((phase p a)^2+(phase p b)^2+(phase p c)^2)) :
    (6:ℝ)/5<w := by
  have hf := fraction_sum (G a) (G b) (G c) (a*J p a) (b*J p b) (c*J p c)
    (mul_ne_zero ha ja) (mul_ne_zero hb jb) (mul_ne_zero hc jc)
  rw [hF,zero_mul,F_supplier a b c p q hs hp hq] at hf
  have hn1 := fraction_square_sum ((a*J p a)^2) ((b*J p b)^2) ((c*J p c)^2)
    (G a) (G b) (G c) ga gb gc
  simp only [mul_pow] at hn1
  rw [N1_supplier a b c p q hs hp hq] at hn1
  have hn2 := fraction_square_sum ((G a)^2) ((G b)^2) ((G c)^2) (J p a) (J p b) (J p c) ja jb jc
  rw [N2_supplier a b c p q hs hp hq] at hn2
  have hn : 4*N1 p q*N2 p q=9*D p q := by
    rw [← hn1,← hn2,← D_supplier a b c p q hs hp hq]
    simp only [← mul_pow] 
    calc
      _ = 4*(((a*J p a)^2/(G a)^2+(b*J p b)^2/(G b)^2+(c*J p c)^2/(G c)^2)*
          ((G a)^2/(J p a)^2+(G b)^2/(J p b)^2+(G c)^2/(J p c)^2))*
          ((G a*G b*G c)*(J p a*J p b*J p c))^2 := by ring
      _ = _ := by rw [hS]; ring
  exact stripe_pressure_forbids_born a b c p q w hab hbc hp0 hp1 hf.symm
    (linear_remainder_of_cleared p q hf.symm hn) hs hp hq hw

private theorem signed_pressure_lane (x g j u k A B : ℝ)
    (hx : x≠0) (hg : g≠0) (hj : j≠0)
    (h : (x*j/g)*u=k) (hu : u^2*A=1) (hAB : A*B=x^2) :
    u=k*(g/(x*j)) ∧ (x*j/g)^2=k^2*A ∧ k^2*(g^2/j^2)=B := by
  have hz : x*j*u=k*g := by
    have hh := h
    rw [div_mul_eq_mul_div, div_eq_iff hg] at hh
    exact hh
  have h0 : u=k*(g/(x*j)) := by
    rw [← mul_div_assoc,eq_div_iff (mul_ne_zero hx hj)]
    nlinarith only [hz]
  have h1 : (x*j/g)^2=k^2*A := by
    calc
      _ = (x*j/g)^2*(u^2*A) := by rw [hu,mul_one]
      _ = ((x*j/g)*u)^2*A := by ring
      _ = _ := by rw [h]
  have h2 : (x*j)^2=k^2*A*g^2 := (div_eq_iff (pow_ne_zero 2 hg)).mp (by simpa only [div_pow] using h1)
  have h3 : j^2*B=k^2*g^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination B*h2+(k^2*g^2)*hAB
  have h4 : k^2*(g^2/j^2)=B := by
    rw [← mul_div_assoc,div_eq_iff (pow_ne_zero 2 hj)]
    nlinarith only [h3]
  exact ⟨h0,h1,h4⟩

theorem stripe_signed_pressure_impossible
    (a b c p q ua ub uc k Aa Ab Ac Ba Bb Bc : ℝ)
    (hab : a≤b) (hbc : b≤c) (hp0 : -1<p) (hp1 : p<0)
    (hs : a+b+c=0) (hp : p=a*b+b*c+c*a) (hq : q=a*b*c)
    (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (ga : G a≠0) (gb : G b≠0) (gc : G c≠0)
    (ja : J p a≠0) (jb : J p b≠0) (jc : J p c≠0) (hk : k≠0)
    (hpa : phase p a*ua=k) (hpb : phase p b*ub=k) (hpc : phase p c*uc=k)
    (hua : ua^2*Aa=1) (hub : ub^2*Ab=1) (huc : uc^2*Ac=1)
    (hAa : Aa*Ba=a^2) (hAb : Ab*Bb=b^2) (hAc : Ac*Bc=c^2)
    (hu : ua+ub+uc=0) (hA : Aa+Ab+Ac=(3:ℝ)/2) (hB : Ba+Bb+Bc=(3:ℝ)/2)
    (hcap : Ac≤1) : False := by
  obtain ⟨u0,p0,b0⟩ := signed_pressure_lane a (G a) (J p a) ua k Aa Ba ha ga ja hpa hua hAa
  obtain ⟨u1,p1,b1⟩ := signed_pressure_lane b (G b) (J p b) ub k Ab Bb hb gb jb hpb hub hAb
  obtain ⟨u2,p2,b2⟩ := signed_pressure_lane c (G c) (J p c) uc k Ac Bc hc gc jc hpc huc hAc
  have hF : G a/(a*J p a)+G b/(b*J p b)+G c/(c*J p c)=0 := by
    apply mul_left_cancel₀ hk
    linear_combination hu-u0-u1-u2
  have p0' : (phase p a)^2=k^2*Aa := p0
  have p1' : (phase p b)^2=k^2*Ab := p1
  have p2' : (phase p c)^2=k^2*Ac := p2
  have hps : (phase p a)^2+(phase p b)^2+(phase p c)^2=k^2*(3/2) := by
    linear_combination p0'+p1'+p2'+k^2*hA
  have hB' : k^2*((G a)^2/(J p a)^2+(G b)^2/(J p b)^2+(G c)^2/(J p c)^2)=(3:ℝ)/2 := by
    linear_combination b0+b1+b2+hB
  have hS : ((a*J p a)^2/(G a)^2+(b*J p b)^2/(G b)^2+(c*J p c)^2/(G c)^2)*
        ((G a)^2/(J p a)^2+(G b)^2/(J p b)^2+(G c)^2/(J p c)^2)=(9:ℝ)/4 := by
    have h' : (a*J p a)^2/(G a)^2+(b*J p b)^2/(G b)^2+(c*J p c)^2/(G c)^2=k^2*(3/2) := by
      simpa only [phase,G,J,div_pow] using hps
    rw [h']
    linear_combination ((3:ℝ)/2)*hB'
  have hn : (phase p a)^2+(phase p b)^2+(phase p c)^2≠0 := by
    rw [hps]
    exact mul_ne_zero (pow_ne_zero 2 hk) (by norm_num)
  have hw : Ac=(3/2)*(phase p c)^2/((phase p a)^2+(phase p b)^2+(phase p c)^2) := by
    apply (eq_div_iff hn).2
    rw [hps,p2']
    ring
  have h := stripe_born_from_rational_pressure a b c p q Ac hab hbc hp0 hp1 hs hp hq
    ha hb hc ga gb gc ja jb jc hF hS hw
  linarith


end D5.S3.Quantum.FourierCircuit.MUBStripePressureSupplier
#print axioms D5.S3.Quantum.FourierCircuit.MUBStripePressureSupplier.linear_remainder_certificate
#print axioms D5.S3.Quantum.FourierCircuit.MUBStripePressureSupplier.F_supplier
#print axioms D5.S3.Quantum.FourierCircuit.MUBStripePressureSupplier.N1_supplier
#print axioms D5.S3.Quantum.FourierCircuit.MUBStripePressureSupplier.N2_supplier
#print axioms D5.S3.Quantum.FourierCircuit.MUBStripePressureSupplier.D_supplier
#print axioms D5.S3.Quantum.FourierCircuit.MUBStripePressureSupplier.stripe_born_from_rational_pressure
#print axioms D5.S3.Quantum.FourierCircuit.MUBStripePressureSupplier.stripe_signed_pressure_impossible

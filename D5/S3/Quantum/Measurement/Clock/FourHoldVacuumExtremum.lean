/- GID: D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum
   mirror-E: none(waiver:arbitrary-finite-resolved-spectra)
   anchors: []
   utility: none
   digest: Exact four-hold vacuum response and unique aggregated extremal line spectrum. -/
import Mathlib

noncomputable section
open Finset
namespace D5.S3.Quantum.Measurement.Clock.FourHoldVacuumExtremum

/-- Positive half-band coordinate cot(u/2), including zero at u=π. -/
def cosine (r : ℝ) := (r^2-1)/(1+r^2)
/-- The positive half-band sine at the same half-angle coordinate. -/
def sine (r : ℝ) := 2*r/(1+r^2)
/-- Difference between the first and second sine moments of one resolved vacuum line. -/
def imbalance (r : ℝ) := (1-2*cosine r)*sine r

/-- A finite distribution of symmetrized mode weights. -/
structure Spectrum where
  n : ℕ
  freq : Fin n → ℝ
  weight : Fin n → ℝ
  inBand : ∀ i, 0 ≤ freq i
  positive : ∀ i, 0 ≤ weight i

def average (S : Spectrum) (f : ℝ → ℝ) := ∑ i, S.weight i * f (S.freq i)

/-- Geometric loss through four holds forces cosine moments 1, 0, 1/2 and 0. -/
def Geometric (S : Spectrum) : Prop :=
  average S (fun _ => 1)=1 ∧ average S cosine=0 ∧
  average S (fun r => (cosine r)^2)=1/2 ∧ average S (fun r => (cosine r)^3)=0

def cubic (x : ℝ) := x^3-x^2-9*x-15

private theorem root_exists : ∃ p : ℝ, p ∈ Set.Icc 4 (41/10) ∧ cubic p=0 := by
  exact intermediate_value_Icc (by norm_num : (4:ℝ)≤41/10)
    (show ContinuousOn cubic (Set.Icc 4 (41/10)) by unfold cubic; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (cubic 4) (cubic (41/10)) by norm_num [cubic])

def p : ℝ := Classical.choose root_exists
def s := Real.sqrt (p^2+2*p+5)
def gap := Real.sqrt (s^2-4*p)
def a := (s-gap)/2
def b := (s+gap)/2
def h := 6/p^2
def c := (h+2)/(2*s)

private theorem calibration : 4≤p ∧ p≤41/10 ∧ cubic p=0 :=
  ⟨(Classical.choose_spec root_exists).1.1,(Classical.choose_spec root_exists).1.2,
    (Classical.choose_spec root_exists).2⟩

private theorem s_square : s^2=p^2+2*p+5 :=
  Real.sq_sqrt (by nlinarith [calibration.1,sq_nonneg p])

private theorem root_data :
    0<a ∧ a<1 ∧ 2<b ∧ 2/3<a ∧ a+b=s ∧ a*b=p := by
  have hp := calibration.1
  have hu := calibration.2.1
  have hsp : 0<s := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg p])
  have hs := s_square
  have hgp : 0<gap := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (p-1)])
  have hg : gap^2=s^2-4*p := Real.sq_sqrt (by nlinarith [sq_nonneg (p-1)])
  have hh : gap<s := by nlinarith
  have ha : 0<a := by unfold a; linarith
  have hab : a*b=p := by unfold a b; nlinarith
  have hsum : a+b=s := by unfold a b; ring
  have hps : p+1<s := by nlinarith [sq_nonneg (s-p-1)]
  have hbig : 2<b := by unfold b; linarith
  have has : a<1 := by
    by_contra! contra
    nlinarith [mul_nonneg (sub_nonneg.mpr contra) (sub_nonneg.mpr (show 1≤b by linarith))]
  have hs6 : s<6 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0≤p+41/10 by linarith)]
  have ha23 : 2/3<a := by
    by_contra! contra
    have hb6 : b<6 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right contra (show 0≤b by linarith)]
  exact ⟨ha,has,hbig,ha23,hsum,hab⟩

private def x := cosine a
private def y := cosine b

private theorem contact_data : -(1/2:ℝ)<x ∧ x<0 ∧ 1/2<y ∧ y<1 ∧ x+y-2*x*y=1 := by
  obtain ⟨ha,ha1,hb,ha23,hs,hp⟩ := root_data
  have da : 0<1+a^2 := by positivity
  have db : 0<1+b^2 := by positivity
  unfold x y cosine
  refine ⟨(lt_div_iff₀ da).mpr ?_, div_neg_of_neg_of_pos ?_ da,
    (lt_div_iff₀ db).mpr ?_, (div_lt_iff₀ db).mpr ?_, ?_⟩
  · nlinarith [mul_pos (sub_pos.mpr ha23) (show 0<a+2/3 by linarith)]
  · nlinarith [mul_pos (sub_pos.mpr ha1) (show 0<1+a by linarith)]
  · nlinarith [mul_pos (sub_pos.mpr hb) (show 0<b+2 by linarith)]
  · linarith
  · field_simp
    have hr : a^2+b^2=(a*b)^2+5 := by
      have hu := s_square
      rw [←hs,←hp] at hu
      nlinarith
    nlinarith


private def dual4 := c*(s^2+2*p)-2*s*h
private def dual2 := c*p^2-2*s*p*h
private def minorant (t : ℝ) :=
  -(c*(1+t)^3+dual4*(1+t)^2*(1-t)+dual2*(1+t)*(1-t)^2)/8

/-- The normalized least imbalance, expressed in the certificate coefficients. -/
def minimum := -(5*c+dual4+dual2)/16

-- Equate the three odd coefficients of the physical readout and its nonnegative gap.
private theorem odd_coeff :
    h*p^2=6 ∧ h-2*s*c= -2 ∧ h*(s^2+2*p)-2*s*p*c=4 := by
  have hp := calibration.1
  have hp0 : p≠0 := by linarith
  have hs : s≠0 := by have := s_square; intro e; rw [e] at this; nlinarith [sq_nonneg p]
  have hc := calibration.2.2
  unfold cubic at hc
  have he1 : h*p^2=6 := by unfold h;field_simp
  have he5 : h-2*s*c= -2 := by unfold c;field_simp;ring
  refine ⟨he1,he5,?_⟩
  have main : h*(s^2+p)-2*p=4 := by
    unfold h
    field_simp [hp0]
    nlinarith [s_square]
  linear_combination main + p*he5

private theorem certificate (r : ℝ) :
    (1+r^2)^3*(imbalance r-minorant (cosine r))=
      r*(r^2-s*r+p)^2*(c*r+h) := by
  obtain ⟨e1,e5,e3⟩ := odd_coeff
  unfold imbalance sine cosine minorant dual4 dual2
  have hr : (1+r^2)≠0 := by positivity
  field_simp [hr]
  linear_combination (norm:=ring) -8*(r*e1+r^3*e3+r^5*e5)

private theorem cert_nonneg (r : ℝ) (hr : 0≤r) :
    minorant (cosine r) ≤ imbalance r := by
  have hp := calibration.1
  have hh : 0<h := by unfold h; positivity
  have hsp : 0<s := by unfold s;apply Real.sqrt_pos.mpr; nlinarith [sq_nonneg p]
  have hc : 0<c := by unfold c; positivity
  have hcert:=certificate r
  have hnn : 0≤r*(r^2-s*r+p)^2*(c*r+h) := by positivity
  have hrp : 0<(1+r^2)^3 := by positivity
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hrp).mp (hcert.symm ▸ hnn))

private theorem poly_average (S : Spectrum) (hg : Geometric S) (u v w z : ℝ) :
    average S (fun r => u + v*cosine r + w*(cosine r)^2 + z*(cosine r)^3)=u+w/2 := by
  obtain ⟨h0,h1,h2,h3⟩ := hg
  unfold average at *
  simp only [mul_one] at h0
  simp_rw [mul_add, mul_left_comm (S.weight _) v, mul_left_comm (S.weight _) w,
    mul_left_comm (S.weight _) z]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.sum_mul,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,h0,h1,h2,h3]
  ring

private theorem expected_minorant (S : Spectrum) (hg : Geometric S) :
    average S (fun r => minorant (cosine r))=minimum := by
  unfold minimum
  let u := -(c+dual4+dual2)/8
  let v := -(3*c+dual4-dual2)/8
  let w := -(3*c-dual4-dual2)/8
  let z := -(c-dual4+dual2)/8
  have heq (r : ℝ) : minorant (cosine r)=u+v*cosine r+w*(cosine r)^2+z*(cosine r)^3 := by
    unfold minorant u v w z; ring
  simp_rw [heq]
  rw [poly_average S hg]
  unfold u w
  ring


-- Exact quadratic interpolation weights for the three contact frequencies.
private def weight0 := (1/2+x*y)/((1+x)*(1+y))
private def weightA := (y-1/2)/((1+x)*(y-x))
private def weightB := (1/2-x)/((1+y)*(y-x))

def optimizer : Spectrum where
  n := 3
  freq := ![0,a,b]
  weight := ![weight0,weightA,weightB]
  inBand := by
    intro i; fin_cases i <;> simp <;> first | exact root_data.1.le | linarith [root_data.2.2.1]
  positive := by
    obtain ⟨hx,hx0,hy,hy1,_⟩ := contact_data
    have h1 : 0<1+x := by linarith
    have h2 : 0<1+y := by linarith
    have h3 : 0<y-x := by linarith
    intro i; fin_cases i <;> simp [weight0,weightA,weightB]
    · apply div_nonneg _ (mul_pos h1 h2).le
      nlinarith [mul_nonneg (show 0≤x+1/2 by linarith) (show 0≤y by linarith)]
    · exact div_nonneg (by linarith) (mul_pos h1 h3).le
    · exact div_nonneg (by linarith) (mul_pos h2 h3).le

private theorem opt_mean (f : ℝ→ℝ) :
    average optimizer f=weight0*f 0+weightA*f a+weightB*f b := by
  change (∑ i : Fin 3, (![weight0,weightA,weightB] : Fin 3→ℝ) i * f ((![0,a,b] : Fin 3→ℝ) i)) = _
  rw [Fin.sum_univ_three]
  rfl

private theorem opt_feasible : Geometric optimizer := by
  obtain ⟨hx,hx0,hy,hy1,hxy⟩ := contact_data
  have h1 : 1+x≠0 := by linarith
  have h2 : 1+y≠0 := by linarith
  have h3 : y-x≠0 := by linarith
  have h0 : cosine 0= -1 := by norm_num [cosine]
  unfold Geometric
  simp only [opt_mean,h0]
  change weight0*1+weightA*1+weightB*1=1 ∧ weight0*(-1)+weightA*x+weightB*y=0 ∧
    weight0*(-1)^2+weightA*x^2+weightB*y^2=1/2 ∧ weight0*(-1)^3+weightA*x^3+weightB*y^3=0
  unfold weight0 weightA weightB
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  · field_simp
    linear_combination (norm:=ring) (y-x)*(1+x)*(1+y)*hxy

private theorem contact_iff (r : ℝ) (hr : 0≤r) :
    imbalance r=minorant (cosine r) ↔ r=0 ∨ r=a ∨ r=b := by
  have ht := certificate r
  obtain ⟨_,_,_,_,hs,hp⟩ := root_data
  have factor : r^2-s*r+p=(r-a)*(r-b) := by rw [←hs,←hp]; ring
  rw [factor] at ht
  have hsp : 0<s := by unfold s;apply Real.sqrt_pos.mpr; nlinarith [sq_nonneg p,calibration.1]
  have hp' : 0<p := by linarith [calibration.1]
  have hh : 0<h := by unfold h; positivity
  have hc : 0<c := by unfold c; positivity
  have hz : 0<c*r+h := by positivity
  constructor
  · intro e
    rw [e,sub_self,mul_zero] at ht
    rcases mul_eq_zero.mp ht.symm with h'|h'
    · rcases mul_eq_zero.mp h' with h'|h'
      · exact Or.inl h'
      · rcases mul_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp h') with h'|h'
        · exact Or.inr (Or.inl (sub_eq_zero.mp h'))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h'))
    · exact (hz.ne' h').elim
  · rintro (rfl|rfl|rfl) <;> simp only [sub_self,mul_zero,zero_mul,zero_pow (by decide : 2≠0)] at ht <;>
      exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (by positivity))

private theorem opt_value : average optimizer imbalance=minimum := by
  rw [←expected_minorant optimizer opt_feasible,opt_mean,opt_mean,
    (contact_iff 0 le_rfl).2 (Or.inl rfl),
    (contact_iff a root_data.1.le).2 (Or.inr (Or.inl rfl)),
    (contact_iff b (by linarith [root_data.2.2.1])).2 (Or.inr (Or.inr rfl))]

private theorem mass_congr (S : Spectrum) {f g : ℝ → ℝ}
    (h : ∀ i, 0<S.weight i → f (S.freq i)=g (S.freq i)) : average S f=average S g := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0<S.weight i
  · rw [h i hi]
  · rw [le_antisymm (le_of_not_gt hi) (S.positive i),zero_mul,zero_mul]

private theorem law_of_contacts (S : Spectrum) (hg : Geometric S)
    (h : ∀ i, 0<S.weight i → S.freq i=0 ∨ S.freq i=a ∨ S.freq i=b) (f : ℝ → ℝ) :
    average S f=average optimizer f := by
  obtain ⟨hx,hx0,hy,hy1,_⟩ := contact_data
  have h1 : 1+x≠0 := by linarith
  have h2 : 1+y≠0 := by linarith
  have h3 : y-x≠0 := by linarith
  -- A quadratic in the observed cosine interpolates every readout on the contact set.
  let A := (f a-f 0)/(1+x)
  let B := ((f b-f 0)/(1+y)-A)/(y-x)
  let P := fun t : ℝ => f 0+(1+t)*(A+B*(t-x))
  have q0 : P (cosine 0) = f 0 := by simp [P,cosine]
  have qa : P (cosine a) = f a := by change f 0+(1+x)*(A+B*(x-x))=f a; unfold A; field_simp; ring
  have qb : P (cosine b) = f b := by
    change f 0+(1+y)*(A+B*(y-x))=f b
    unfold B
    rw [div_mul_cancel₀ _ h3]
    field_simp
    ring
  have common (S' : Spectrum) (hg' : Geometric S') :
      average S' (fun r => P (cosine r))=f 0+A-B*x+B/2 := by
    have pe (r : ℝ) : P (cosine r)=(f 0+A-B*x)+(A+B-B*x)*cosine r+B*(cosine r)^2+0*(cosine r)^3 := by
      unfold P;ring
    simp_rw [pe]
    rw [poly_average S' hg']
  calc
    _=average S (fun r => P (cosine r)) := by
      apply mass_congr
      intro i hi
      rcases h i hi with e|e|e <;> rw [e] <;> first | exact q0.symm | exact qa.symm | exact qb.symm
    _=average optimizer (fun r => P (cosine r)) := (common S hg).trans (common optimizer opt_feasible).symm
    _=_ := by rw [opt_mean,opt_mean,q0,qa,qb]

/-- The minimum is attained and every attaining finite spectrum has the same aggregated mode weights. -/
theorem sharp :
    IsLeast {v : ℝ | ∃ S : Spectrum, Geometric S ∧ average S imbalance=v} minimum ∧
      ∀ S : Spectrum, Geometric S → (average S imbalance=minimum ↔
        ∀ f : ℝ→ℝ, average S f=average optimizer f) := by
  have bounds (S : Spectrum) (hg : Geometric S) : minimum ≤ average S imbalance := by
    rw [←expected_minorant S hg]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (cert_nonneg _ (S.inBand i)) (S.positive i))
  refine ⟨⟨⟨optimizer,opt_feasible,opt_value⟩,?_⟩,?_⟩
  · rintro _ ⟨S,hg,rfl⟩
    exact bounds S hg
  · intro S hg
    constructor
    · intro he
      apply law_of_contacts S hg
      intro i hi
      have hz : (∑ j, S.weight j*(imbalance (S.freq j)-minorant (cosine (S.freq j))))=0 := by
        simp_rw [mul_sub,Finset.sum_sub_distrib]
        change average S imbalance-average S (fun r => minorant (cosine r))=0
        rw [he,expected_minorant S hg,sub_self]
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j∈Finset.univ) => mul_nonneg (S.positive j) (sub_nonneg.mpr (cert_nonneg _ (S.inBand j))))).mp hz i (by simp)
      exact (contact_iff _ (S.inBand i)).mp (sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left hi.ne'))
    · intro he
      exact (he imbalance).trans opt_value

end D5.S3.Quantum.Measurement.Clock.FourHoldVacuumExtremum

/- GID: D5/S3/Observer/Conditioning/BoundedPrimeShutterClearance
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/BoundedPrimeShutterClearance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least odd denominator beyond a spacing horizon attains the best two-order folded shutter clearance and the sharp worst-case linear error bound. -/
import D5.S3.Observer.Conditioning.PairedPrimeShutterOrientation
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.BoundedPrimeShutterClearance
/-- The least odd grid denominator strictly larger than Q. -/
def denom (Q : ℕ) := Q+1+Q%2

def tested (Q n : ℕ) : Prop := 0<n ∧ n≤Q ∨ ∃ q : ℕ, 0<q ∧ q≤Q ∧ n=2*q

def best (Q : ℕ) : ℝ := 1/(2*(denom Q:ℝ))

/-- Distance to collinearity, in half-turns, at absolute order n. -/
def clearance (Δ : ℝ) (n : ℕ) : ℝ :=
  |(n:ℝ)*(2*Δ) - round ((n:ℝ)*(2*Δ))|

private theorem initial {Q k : ℕ} (hk : 0<k) (h : k<denom Q) : tested Q k := by
  unfold denom at h
  by_cases small : k≤Q
  · exact Or.inl ⟨hk,small⟩
  · exact Or.inr ⟨(Q+1)/2,by omega,by omega,by omega⟩

private theorem upper (Δ : ℝ) {Q : ℕ} (hq : 0<Q) :
    ∃ n : ℕ, tested Q n ∧ clearance Δ n ≤ 1/(denom Q:ℝ) := by
  have hD : 1 < denom Q := by unfold denom; omega
  obtain ⟨k,hk,leK,dh⟩ := Real.exists_nat_abs_mul_sub_round_le (2*Δ) (n:=denom Q-1) (by omega)
  refine ⟨k,initial hk (by omega),?_⟩
  have cast : ((denom Q-1 : ℕ):ℝ)+1=denom Q := by
    rw [Nat.cast_sub (by omega : 1≤denom Q),Nat.cast_one]; ring
  simpa only [clearance,cast] using dh

private theorem lower {Q n : ℕ} (test : tested Q n) :
    1/(denom Q:ℝ) ≤ clearance (best Q) n := by
  have Dpos : 0<denom Q := by unfold denom; omega
  have Dr : 0<(denom Q:ℝ) := by exact_mod_cast Dpos
  have span : Q<denom Q := by unfold denom; omega
  have oddD : denom Q % 2 = 1 := by unfold denom; omega
  have rempos : 0<n % denom Q := by
    rcases test with hn | ⟨q,hq,cap,rfl⟩
    · simpa only [Nat.mod_eq_of_lt (lt_of_le_of_lt hn.2 span)] using hn.1
    · have a : 2*q < 2*denom Q := by omega
      by_cases small : 2*q<denom Q
      · rw [Nat.mod_eq_of_lt small]; omega
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
  have denomEq : (n:ℝ)*(2*best Q)=(n:ℝ)/denom Q := by unfold best; field_simp
  rw [clearance,denomEq,abs_sub_round_div_natCast_eq]
  apply div_le_div_of_nonneg_right _ Dr.le
  have rlt := Nat.mod_lt n Dpos
  exact_mod_cast (show 1 ≤ min (n % denom Q) (denom Q - n % denom Q) by omega)

private theorem first_floor {Q : ℕ} (hq : 0<Q) : clearance (best Q) 1=1/(denom Q:ℝ) := by
  have D : 2<denom Q := by unfold denom; omega
  have Dr : (0:ℝ)<denom Q := by exact_mod_cast (show 0<denom Q by omega)
  have denomEq : ((1:ℕ):ℝ)*(2*best Q)=((1:ℕ):ℝ)/denom Q := by unfold best; field_simp
  rw [clearance,denomEq,abs_sub_round_div_natCast_eq,Nat.mod_eq_of_lt (by omega : 1<denom Q)]
  rw [min_eq_left (by omega : 1≤denom Q-1),Nat.cast_one]
def angle (Δ : ℝ) (n : ℕ) : ℝ := (n:ℝ) * (2*Δ) * Real.pi
def energy (a x y : ℝ) : ℝ := x^2 + (x*Real.cos a+y*Real.sin a)^2
def lowerSq (a : ℝ) : ℝ := 1 - |Real.cos a|

private theorem angle_cos (Δ : ℝ) (n : ℕ) :
    |Real.cos (angle Δ n)| = Real.cos (clearance Δ n * Real.pi) := by
  let t : ℝ := (n:ℝ)*(2*Δ)
  let k : ℤ := round t
  change |Real.cos (t*Real.pi)|=Real.cos (|t-(k:ℝ)| * Real.pi)
  have decomp : t*Real.pi = (t-(k:ℝ))*Real.pi+(k:ℝ)*Real.pi := by ring
  have bound := abs_sub_round t
  have right : |t-(k:ℝ)| * Real.pi ≤ Real.pi/2 := by
    have b := mul_le_mul_of_nonneg_right bound Real.pi_pos.le
    linarith
  have sign : 0 ≤ Real.cos (|t-(k:ℝ)| * Real.pi) :=
    Real.cos_nonneg_of_mem_Icc ⟨by have := Real.pi_pos; have := mul_nonneg (abs_nonneg (t-(k:ℝ))) Real.pi_pos.le; linarith, right⟩
  have same : Real.cos ((t-(k:ℝ))*Real.pi) = Real.cos (|t-(k:ℝ)| * Real.pi) := by
    rw [←abs_of_nonneg Real.pi_pos.le,←abs_mul,Real.cos_abs]
    rw [abs_of_nonneg Real.pi_pos.le]
  rw [decomp,Real.cos_add_int_mul_pi,abs_mul,abs_zpow]
  simp [same,abs_of_nonneg sign]

private theorem energy_lower (a x y : ℝ) : lowerSq a*(x^2+y^2) ≤ energy a x y := by
  let c := Real.cos a
  let s := Real.sin a
  have trig : s^2+c^2=1 := Real.sin_sq_add_cos_sq a
  change (1-|c|)*(x^2+y^2) ≤ x^2+(x*c+y*s)^2
  have scaled : (x^2 + (x*c+y*s)^2)*(1+|c|) - (1-|c|)*(1+|c|)*(x^2+y^2) =
      (1+|c|)*(x^2+(x*c+y*s)^2) - s^2*(x^2+y^2) := by
    have abs2 : |c|^2=c^2 := sq_abs c
    linear_combination (x^2+y^2)*(abs2+trig)
  have cross : s^2*(x^2+y^2) = x^2+(x*c+y*s)^2-2*c*x*(x*c+y*s) := by
    linear_combination x^2*trig
  have pos : 0 < 1+|c| := by positivity
  apply (mul_le_mul_iff_left₀ pos).mp
  have A := scaled
  rw [cross] at A
  by_cases hc : 0 ≤ c
  · rw [abs_of_nonneg hc] at A ⊢
    nlinarith only [A,mul_nonneg hc (sq_nonneg (x+(x*c+y*s)))]
  · have nn := le_of_lt (lt_of_not_ge hc)
    rw [abs_of_nonpos nn] at A ⊢
    nlinarith only [A,mul_nonpos_of_nonpos_of_nonneg nn (sq_nonneg (x-(x*c+y*s)))]

private theorem energy_attained {a : ℝ} (nz : Real.sin a ≠ 0) :
    ∃ x y : ℝ, 0 < x^2+y^2 ∧ energy a x y=lowerSq a*(x^2+y^2) := by
  let c := Real.cos a
  let s := Real.sin a
  have trig : s^2+c^2=1 := Real.sin_sq_add_cos_sq a
  have pos : 0<s^2 := sq_pos_of_ne_zero nz
  by_cases hc : 0≤c
  · refine ⟨s,-1-c,by positivity,?_⟩
    change s^2+(s*c+(-1-c)*s)^2 = (1-|c|)*(s^2+(-1-c)^2)
    rw [abs_of_nonneg hc]
    linear_combination (1+c)*trig
  · refine ⟨s,1-c,by positivity,?_⟩
    change s^2+(s*c+(1-c)*s)^2=(1-|c|)*(s^2+(1-c)^2)
    rw [abs_of_nonpos (le_of_lt (lt_of_not_ge hc))]
    linear_combination (1-c)*trig
/-- Coordinate with unit Euclidean row lengths, at physical displacement Δ turns. -/
def sharpSq (Q : ℕ) : ℝ := 1 - Real.cos (Real.pi/(denom Q:ℝ))

private theorem physical (Δ : ℝ) (n : ℕ) :
    angle Δ n = D5.S3.Observer.Conditioning.PairedPrimeShutterOrientation.shift Δ n := by
  unfold angle D5.S3.Observer.Conditioning.PairedPrimeShutterOrientation.shift
  ring

private theorem monotoneClear {Δ Δ' : ℝ} {n m : ℕ}
    (h : clearance Δ n ≤ clearance Δ' m) : lowerSq (angle Δ n) ≤ lowerSq (angle Δ' m) := by
  unfold lowerSq
  rw [angle_cos,angle_cos]
  apply sub_le_sub_left
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · unfold clearance
    positivity
  · have hh := abs_sub_round ((m:ℝ)*(2*Δ'))
    have le : clearance Δ' m ≤ 1 := by unfold clearance; linarith
    simpa using mul_le_mul_of_nonneg_right le Real.pi_pos.le
  · exact mul_le_mul_of_nonneg_right h Real.pi_pos.le

private theorem first_value {Q : ℕ} (hq : 0<Q) :
    lowerSq (angle (best Q) 1)=sharpSq Q := by
  unfold lowerSq sharpSq
  rw [angle_cos,first_floor hq]
  congr 2
  ring

private theorem first_angle {Q : ℕ} (hq : 0<Q) : Real.sin (angle (best Q) 1) ≠ 0 := by
  have den : 2 < denom Q := by unfold denom; omega
  have dr : (2:ℝ) < denom Q := by exact_mod_cast den
  have a : angle (best Q) 1=Real.pi/(denom Q:ℝ) := by unfold angle best; rw [Nat.cast_one]; field_simp
  rw [a]
  exact (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
    (div_lt_self Real.pi_pos (by linarith))).ne'

private theorem actual_minimum (a : ℝ) :
    ∃ x y : ℝ, 0<x^2+y^2 ∧ energy a x y=lowerSq a*(x^2+y^2) := by
  by_cases zero : Real.sin a=0
  · refine ⟨0,1,by norm_num,?_⟩
    have c := Real.sin_eq_zero_iff_cos_eq.mp zero
    rcases c with c|c <;> simp [energy,lowerSq,c,zero]
  · exact energy_attained zero

/-- Amplification in Euclidean norm for the coefficient vector including its signal amplitude. -/
def amplification (Q : ℕ) : ℝ := (Real.sqrt (sharpSq Q))⁻¹

private theorem half_factor {Q : ℕ} (hq : 0<Q) :
    0<sharpSq Q ∧ amplification Q=1/(Real.sqrt 2 * Real.sin (Real.pi/(2*(denom Q:ℝ)))) := by
  let u := Real.pi/(2*(denom Q:ℝ))
  have denom_gt : 2<denom Q := by unfold denom; omega
  have dr : (2:ℝ)<denom Q := by exact_mod_cast denom_gt
  have positive : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi
    (div_pos Real.pi_pos (by linarith)) (div_lt_self Real.pi_pos (by linarith))
  have arg : Real.pi/(denom Q:ℝ)=2*u := by unfold u; ring
  have sq : sharpSq Q=2*(Real.sin u)^2 := by
    rw [sharpSq,arg,Real.cos_two_mul_eq_one_sub];ring
  constructor
  · rw [sq]; positivity
  · unfold amplification
    rw [sq,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_sq positive.le,one_div]

private theorem error_bound {Q : ℕ} (hc : 0<sharpSq Q) {a x y : ℝ}
    (h : sharpSq Q*(x^2+y^2) ≤ energy a x y) :
    Real.sqrt (x^2+y^2) ≤ amplification Q * Real.sqrt (energy a x y) := by
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul hc.le] at hs
  change _ ≤ (Real.sqrt (sharpSq Q))⁻¹ * _
  have pos := Real.sqrt_pos.mpr hc
  calc
    _ = (Real.sqrt (sharpSq Q))⁻¹*(Real.sqrt (sharpSq Q)*Real.sqrt (x^2+y^2)) := by
      rw [←mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr pos.le)

/-- The observed lower gain squared, from a unit-row two-channel frame. -/
def read (Δ : ℝ) (n : ℕ) : ℝ := lowerSq (angle Δ n)

def conditioningLaw (observe : ℝ → ℕ → ℝ) : Prop :=
  (∀ (Δ : ℝ) (n : ℕ), angle Δ n =
    D5.S3.Observer.Conditioning.PairedPrimeShutterOrientation.shift Δ n ∧
    (∀ x y : ℝ, observe Δ n*(x^2+y^2) ≤ energy (angle Δ n) x y) ∧
    ∃ x y : ℝ, 0<x^2+y^2 ∧ energy (angle Δ n) x y=observe Δ n*(x^2+y^2)) ∧
  ∀ Q : ℕ, 0<Q →
    (∀ Δ : ℝ, ∃ n : ℕ, tested Q n ∧ clearance Δ n ≤ 1/(denom Q:ℝ) ∧ observe Δ n ≤ sharpSq Q) ∧
    (∀ n : ℕ, tested Q n → 1/(denom Q:ℝ) ≤ clearance (best Q) n ∧ sharpSq Q ≤ observe (best Q) n) ∧
    (0<sharpSq Q ∧ amplification Q=1/(Real.sqrt 2 * Real.sin (Real.pi/(2*(denom Q:ℝ)))) ∧
      ∀ n : ℕ, tested Q n → ∀ x y : ℝ, Real.sqrt (x^2+y^2) ≤
        amplification Q * Real.sqrt (energy (angle (best Q) n) x y)) ∧
    (tested Q 1 ∧ clearance (best Q) 1=1/(denom Q:ℝ) ∧ observe (best Q) 1=sharpSq Q ∧
      ∃ x y : ℝ, 0 < x^2+y^2 ∧ energy (angle (best Q) 1) x y = sharpSq Q*(x^2+y^2))

private theorem full_conditioning : conditioningLaw read := by
  refine ⟨fun d n => ⟨physical d n,energy_lower (angle d n),actual_minimum _⟩,?_⟩
  intro Q hq
  refine ⟨?_,?_,?_,?_⟩
  · intro Δ
    obtain ⟨n,ht,small⟩ := upper Δ hq
    refine ⟨n,ht,small,?_⟩
    rw [←first_value hq]
    exact monotoneClear (small.trans_eq (first_floor hq).symm)
  · intro n ht
    refine ⟨lower ht,?_⟩
    rw [←first_value hq]
    exact monotoneClear ((first_floor hq).trans_le (lower ht))
  · obtain ⟨positive,factor⟩ := half_factor hq
    refine ⟨positive,factor,?_⟩
    intro n ht x y
    have le := monotoneClear ((first_floor hq).trans_le (lower ht))
    rw [first_value hq] at le
    exact error_bound positive ((mul_le_mul_of_nonneg_right le (by positivity : 0≤x^2+y^2)).trans (energy_lower _ _ _))
  · refine ⟨Or.inl ⟨by decide,hq⟩,first_floor hq,first_value hq,?_⟩
    rw [←first_value hq]
    exact energy_attained (first_angle hq)

/-- A horizon-limited instrument reports zero outside the enabled frequency set. -/
def measured (Q : ℕ) (setting : ℝ × ℕ) : ℝ := by
  classical
  exact if tested Q setting.2 then read setting.1 setting.2 else 0

def windowLaw (Q : ℕ) (observe : ℝ × ℕ → ℝ) : Prop :=
  (∀ Δ n, ¬tested Q n → observe (Δ,n)=0) ∧
  (∀ Δ n, tested Q n → angle Δ n =
      D5.S3.Observer.Conditioning.PairedPrimeShutterOrientation.shift Δ n ∧
    (∀ x y : ℝ, observe (Δ,n)*(x^2+y^2) ≤ energy (angle Δ n) x y) ∧
    ∃ x y : ℝ, 0<x^2+y^2 ∧ energy (angle Δ n) x y=observe (Δ,n)*(x^2+y^2)) ∧
  (0<Q →
    (∀ Δ : ℝ, ∃ n : ℕ, tested Q n ∧ clearance Δ n ≤ 1/(denom Q:ℝ) ∧ observe (Δ,n) ≤ sharpSq Q) ∧
    (∀ n : ℕ, tested Q n → 1/(denom Q:ℝ) ≤ clearance (best Q) n ∧ sharpSq Q ≤ observe (best Q,n)) ∧
    (0<sharpSq Q ∧ amplification Q=1/(Real.sqrt 2 * Real.sin (Real.pi/(2*(denom Q:ℝ)))) ∧
      ∀ n : ℕ, tested Q n → ∀ x y : ℝ, Real.sqrt (x^2+y^2) ≤
        amplification Q * Real.sqrt (energy (angle (best Q) n) x y)) ∧
    (tested Q 1 ∧ clearance (best Q) 1=1/(denom Q:ℝ) ∧ observe (best Q,1)=sharpSq Q ∧
      ∃ x y : ℝ, 0 < x^2+y^2 ∧ energy (angle (best Q) 1) x y = sharpSq Q*(x^2+y^2)))

/-- The least odd denominator beyond Q gives the best two-order angular clearance
and sharp Euclidean linear inverse bound for all the enabled spacings. -/
theorem bounded_prime_shutter_clearance (Q : ℕ) : windowLaw Q (measured Q) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro d n off
    simp [measured,off]
  · intro d n on
    simpa only [measured,ite_eq_left on] using full_conditioning.1 d n
  · intro pos
    obtain ⟨bad,good,half,w⟩ := full_conditioning.2 Q pos
    refine ⟨?_,?_,half,?_⟩
    · intro d
      obtain ⟨n,ht,g,l⟩ := bad d
      exact ⟨n,ht,g,by simpa only [measured,ite_eq_left ht] using l⟩
    · intro n ht
      simpa only [measured,ite_eq_left ht] using good n ht
    · simpa only [measured,ite_eq_left w.1] using w

end D5.S3.Observer.Conditioning.BoundedPrimeShutterClearance

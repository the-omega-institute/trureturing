/- GID: D5/S3/Geometry/UnitQuaternions/RationalIntensityOctet
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/RationalIntensityOctet
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact optimal rational directional analyzer requires eight channels, forced by a Gaussian integer parity obstruction. -/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame

noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.RationalIntensityOctet

open Complex

def red : GaussianInt →+* ZMod 2 :=
  Zsqrtd.lift (d := -1) ⟨(1 : ZMod 2), by decide⟩

structure Lift (z : ℂ) where
  numerator : GaussianInt
  denominator : ℕ
  positive : 0<denominator
  value : (denominator:ℂ)*z=numerator
  num_one : red numerator=1
  den_one : (denominator : ZMod 2)=1

private theorem reduce {z : ℂ} (unit : z.re^2+z.im^2=1) (c : ℕ)
    (cp : 0<c) (a b : ℤ) (ha : (c:ℝ)*z.re=a) (hb : (c:ℝ)*z.im=b) :
    Nonempty (Lift z) := by
  induction c using Nat.strong_induction_on generalizing a b with
  | h c ih =>
    have norm : (a^2+b^2:ℤ)=(c:ℤ)^2 := by
      exact_mod_cast (show (a:ℝ)^2+(b:ℝ)^2=(c:ℝ)^2 by
        rw [←ha,←hb];linear_combination (c:ℝ)^2*unit)
    have parity := congrArg (fun k : ℤ => k%4) norm
    change (a^2+b^2)%4=(c:ℤ)^2%4 at parity
    rw [Int.add_emod,Int.sq_emod_four,Int.sq_emod_four,Int.sq_emod_four] at parity
    by_cases even : c%2=0
    · have ac : a%2=0 := by omega
      have bc : b%2=0 := by omega
      have ca : (c:ℝ)=2*((c/2:ℕ):ℝ) := by exact_mod_cast (show c=2*(c/2) by omega)
      have aa : (a:ℝ)=2*((a/2:ℤ):ℝ) := by exact_mod_cast (show a=2*(a/2) by omega)
      have bb : (b:ℝ)=2*((b/2:ℤ):ℝ) := by exact_mod_cast (show b=2*(b/2) by omega)
      apply ih (c/2) (by omega) (by omega) (a/2) (b/2)
      · rw [ca,aa] at ha
        linarith only [ha]
      · rw [ca,bb] at hb
        linarith only [hb]
    · have ab : (a+b)%2=1 := by omega
      have odd : c%2=1 := by omega
      refine ⟨⟨⟨a,b⟩,c,cp,?_,?_,?_⟩⟩
      · apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,ha,hb]
      · change (a:ZMod 2)+b*1=1
        rw [mul_one,←Int.cast_add]
        simpa only [Int.cast_one] using
          ((ZMod.intCast_eq_intCast_iff' (a+b) 1 2).mpr (by simpa using ab))
      · exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simpa [Nat.ModEq] using odd)

private theorem lift_of_rational (z : ℂ) (unit : z.re^2+z.im^2=1)
    (x y : ℚ) (hx : (x:ℝ)=z.re) (hy : (y:ℝ)=z.im) : Nonempty (Lift z) := by
  apply reduce unit (x.den*y.den) (Nat.mul_pos x.den_pos y.den_pos)
    (x.num*(y.den:ℤ)) (y.num*(x.den:ℤ))
  · rw [←hx,Rat.cast_def]
    push_cast
    field_simp
  · rw [←hy,Rat.cast_def]
    push_cast
    field_simp

open Complex Finset Polynomial
open scoped Polynomial ComplexConjugate

private theorem integral_frequency {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ)
    (mass : ∑ i,p i=1) (unit : ∀ i,z i*conj (z i)=1) (mom : D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame.modes p z)
    (k : ℤ) (lo : -4≤k) (hi : k≤4) :
    ∑ i,(p i:ℂ)*z i^k=if k=0 then 1 else 0 := by
  by_cases hz : k=0
  · subst k;simpa using congrArg Complex.ofReal mass
  simp only [hz,ite_false]
  cases k with
  | ofNat k =>
    change (k:ℤ)≠0 at hz
    change (k:ℤ)≤4 at hi
    change (∑ i,(p i:ℂ)*z i^(k:ℤ))=0
    simpa only [zpow_natCast] using mom k (by omega) (by omega)
  | negSucc k =>
    have conjinv (i : Fin n) : (z i)⁻¹=conj (z i) := inv_eq_of_mul_eq_one_right (unit i)
    have e := congrArg (fun v : ℂ => conj v) (mom (k+1) (by omega) (by omega))
    simpa [zpow_negSucc,←inv_pow,conjinv] using e

private theorem root_coefficient {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ)
    (mass : ∑ i,p i=1) (unit : ∀ i,z i*conj (z i)=1) (mom : D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame.modes p z)
    (f : ℂ[X]) (degree : f.natDegree≤n) (atNodes : ∀ i,f.eval (z i)=0)
    (N : n≤7) (minN : 4≤n) : f.coeff (n-4)=0 := by
  let d := n-4
  have extract (i : Fin n) : (p i:ℂ)*z i^(-(d:ℤ))*f.eval (z i) =
      ∑ j ∈ range (n+1), f.coeff j*((p i:ℂ)*z i^((j:ℤ)-d)) := by
    rw [eval_eq_sum_range' (by omega : f.natDegree<n+1)]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    have nonz : z i≠0 := fun h => by simpa [h] using unit i
    rw [sub_eq_neg_add,zpow_add₀ nonz,zpow_natCast]
    ring
  have zero : (∑ i,(p i:ℂ)*z i^(-(d:ℤ))*f.eval (z i))=0 := by simp [atNodes]
  simp_rw [extract] at zero
  rw [Finset.sum_comm] at zero
  simp_rw [←Finset.mul_sum] at zero
  have compress (j : ℕ) (hj : j∈range (n+1)) :
      f.coeff j*(∑ i,(p i:ℂ)*z i^((j:ℤ)-d))=if j=d then f.coeff d else 0 := by
    have jj := mem_range.mp hj
    rw [integral_frequency p z mass unit mom _ (by dsimp [d];omega) (by dsimp [d];omega)]
    have same : ((j:ℤ)-(d:ℤ)=0) ↔ j=d := by omega
    by_cases e : j=d
    · simp [e]
    · simp [e,mt same.mp e]
  rw [sum_congr rfl compress] at zero
  simpa [d,show n-4<n+1 by omega] using zero

def liftedPolynomial {n : ℕ} {z : Fin n → ℂ} (f : ∀ i,Lift (z i)) : GaussianInt[X] :=
  ∏ i,(C ((f i).denominator:GaussianInt)*X-C (f i).numerator)

private theorem no_five_to_seven {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ)
    (mass : ∑ i,p i=1) (unit : ∀ i,z i*conj (z i)=1) (mom : D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame.modes p z)
    (l : ∀ i,Lift (z i)) (five : 5≤n) (seven : n≤7) : False := by
  let P := liftedPolynomial l
  let Q := P.map GaussianInt.toComplex
  have expand : Q=∏ i,(C ((l i).denominator:ℂ)*X-C ((l i).numerator:ℂ)) := by
    simp [Q,P,liftedPolynomial,Polynomial.map_prod]
  have roots (i : Fin n) : Q.eval (z i)=0 := by
    rw [expand]
    simp only [eval_prod,eval_sub,eval_mul,eval_C,eval_X]
    apply prod_eq_zero (mem_univ i)
    exact sub_eq_zero.mpr (l i).value
  have deg : Q.natDegree≤n := by
    rw [expand]
    refine (natDegree_prod_le _ _).trans ?_
    have term (i : Fin n) : (C ((l i).denominator:ℂ)*X-C ((l i).numerator:ℂ)).natDegree≤1 :=
      (natDegree_sub_le _ _).trans <| max_le ((natDegree_C_mul_le _ _).trans_eq natDegree_X) (by simp)
    exact (sum_le_sum (fun i _ => term i)).trans_eq (by simp)
  have zero := root_coefficient p z mass unit mom Q deg roots seven (by omega)
  have intZero : P.coeff (n-4)=0 := by
    apply GaussianInt.toComplex_injective
    simpa [Q,coeff_map] using zero
  have redP : P.map red = (X+1)^(n) := by
    have negOne : -(1 : ZMod 2)=1 := by decide
    have negPoly : -(1 : (ZMod 2)[X])=1 := by simpa only [map_neg,map_one] using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) negOne
    have polyDen (i : Fin n) : ((l i).denominator : (ZMod 2)[X])=1 := by
      simpa using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (l i).den_one
    simp [P,liftedPolynomial,Polynomial.map_prod,polyDen,(fun i => (l i).num_one),sub_eq_add_neg,negPoly]
  have contradiction := congrArg (fun f : (ZMod 2)[X] => f.coeff (n-4)) redP
  change (P.map red).coeff (n-4)=((X+1 : (ZMod 2)[X])^n).coeff (n-4) at contradiction
  rw [coeff_map,intZero,map_zero,coeff_X_add_one_pow] at contradiction
  have odd (k : ℕ) (lo : 5≤k) (hi : k≤7) : (k.choose (k-4):ZMod 2)≠0 := by
    interval_cases k <;> decide
  exact odd n five seven contradiction.symm

open D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
open Finset Complex
open scoped ComplexConjugate

def rationalReal (x : ℝ) := ∃ q : ℚ,(q:ℝ)=x

def coord (r : Ray) : Fin 3 → ℝ := ![r.a,r.b,r.c]

/-- All nine entries of the rank-one projector are rational in the calibrated frame. -/
def rationalProjector (r : Ray) := ∀ i j,rationalReal (coord r i*coord r j)

private theorem rational_iff (r : Ray) (lat : r.a^2=1/5) :
    rationalProjector r ↔ rationalReal (angular r).re ∧ rationalReal (angular r).im := by
  have nz : r.a≠0 := by intro e;rw [e] at lat;norm_num at lat
  constructor
  · intro h
    obtain ⟨q,hq⟩ := h 0 1
    obtain ⟨t,ht⟩ := h 0 2
    change (q:ℝ)=r.a*r.b at hq
    change (t:ℝ)=r.a*r.c at ht
    constructor
    · refine ⟨5*q/2,?_⟩
      change ((5*q/2:ℚ):ℝ)=r.b/(2*r.a)
      push_cast
      rw [hq];field_simp
      linear_combination 5*r.b*lat
    · refine ⟨5*t/2,?_⟩
      change ((5*t/2:ℚ):ℝ)=r.c/(2*r.a)
      push_cast
      rw [ht];field_simp
      linear_combination 5*r.c*lat
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    let v : Fin 3 → ℚ := ![1,2*x,2*y]
    have scaled (i : Fin 3) : coord r i=r.a*(v i:ℝ) := by
      fin_cases i
      · simp [coord,v]
      · simp [coord,v,hx,angular]
        field_simp
      · simp [coord,v,hy,angular]
        field_simp
    intro i j
    refine ⟨v i*v j/5,?_⟩
    push_cast
    rw [scaled,scaled]
    linear_combination -(v i:ℝ)*(v j:ℝ)*lat

private theorem unit_angle (r : Ray) (lat : r.a^2=1/5) :
    angular r*conj (angular r)=1 := by
  have nz : r.a≠0 := by intro h;rw [h] at lat;norm_num at lat
  apply Complex.ext
  · simp only [angular,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re]
    field_simp
    nlinarith only [r.unit,lat]
  · simp [angular,Complex.mul_im];ring

private theorem seven_impossible {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray)
    (pos : ∀ i,0<p i) (mass : ∑ i,p i=1) (rat : ∀ i,rationalProjector (r i))
    (gain : measuredGain p r (4/25) reading) : 8≤n := by
  obtain ⟨lat,mom⟩ := (directional_intensity_frame.2.1 p r pos mass).mp gain
  have five := signed_threshold_count.1 p r mass gain
  let z := fun i => angular (r i)
  have hz (i : Fin n) := unit_angle (r i) (lat i)
  have lifts (i : Fin n) : Nonempty (Lift (z i)) := by
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := (rational_iff (r i) (lat i)).mp (rat i)
    apply lift_of_rational (z i) _ x y hx hy
    have u := congrArg Complex.re (hz i)
    simp [Complex.mul_re] at u
    dsimp [z]
    nlinarith only [u]
  by_contra! seven
  exact no_five_to_seven p z mass hz mom (fun i => (lifts i).some) five (by omega)

open D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
open Finset Complex
open scoped ComplexConjugate

def x8 : Fin 8 → ℚ := ![1,-1,0,0,3/5,3/5,-3/5,-3/5]
def y8 : Fin 8 → ℚ := ![0,0,1,-1,4/5,-4/5,4/5,-4/5]
def az8 (i : Fin 8) : ℂ := ⟨x8 i,y8 i⟩
def weight8 : Fin 8 → ℝ := ![39/256,39/256,11/144,11/144,625/4608,625/4608,625/4608,625/4608]

private theorem unit8 (i : Fin 8) : az8 i*conj (az8 i)=1 := by
  apply Complex.ext <;> fin_cases i <;> norm_num [az8,x8,y8,Complex.mul_re,Complex.mul_im]

private theorem exact8 : modes weight8 az8 := by
  intro k lo hi
  interval_cases k <;> apply Complex.ext <;>
    norm_num [weight8,az8,x8,y8,pow_succ,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]

private theorem coneAz (i : Fin 8) : angular (onCone (az8 i) (unit8 i))=az8 i := by
  apply Complex.ext <;> simp [angular,onCone]

private theorem eight_attain : ∃ (p : Fin 8 → ℝ) (r : Fin 8 → Ray),
    (∀ i,0<p i) ∧ (∑ i,p i)=1 ∧ (∀ i,rationalProjector (r i)) ∧
    Function.Injective (fun i => angular (r i)) ∧ measuredGain p r (4/25) reading := by
  let r := fun i => onCone (az8 i) (unit8 i)
  have lat (i : Fin 8) : (r i).a^2=1/5 := Real.sq_sqrt (by norm_num)
  have pos (i : Fin 8) : 0<weight8 i := by fin_cases i <;> norm_num [weight8]
  have mass : ∑ i,weight8 i=1 := by norm_num [weight8,Fin.sum_univ_succ]
  refine ⟨weight8,r,pos,mass,?_,?_,?_⟩
  · intro i
    rw [rational_iff _ (lat i),show angular (r i)=az8 i from coneAz i]
    exact ⟨⟨x8 i,rfl⟩,⟨y8 i,rfl⟩⟩
  · intro i j eq
    change angular (onCone (az8 i) _)=angular (onCone (az8 j) _) at eq
    simp only [coneAz] at eq
    have ex := congrArg Complex.re eq
    have ey := congrArg Complex.im eq
    let code : Fin 8 → ℤ := ![5,-5,50,-50,43,-37,37,-43]
    have value (t : Fin 8) : (code t:ℝ)=5*(az8 t).re+50*(az8 t).im := by
      fin_cases t <;> norm_num [code,az8,x8,y8]
    have sep : Function.Injective code := by decide
    apply sep
    exact_mod_cast (show (code i:ℝ)=(code j:ℝ) by rw [value,value,ex,ey])
  · apply (directional_intensity_frame.2.1 weight8 r pos mass).mpr
    refine ⟨lat,?_⟩
    simpa only [r,coneAz] using exact8

/-- The least number of channels with rational projectors and the optimal worst-direction gain. -/
def rationalMenuLaw (read : Observation → ℝ) :=
  (∀ {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray), (∀ i,0<p i) → (∑ i,p i)=1 →
    (∀ i,rationalProjector (r i)) → measuredGain p r (4/25) read → 8≤n) ∧
  (∃ (p : Fin 8 → ℝ) (r : Fin 8 → Ray), (∀ i,0<p i) ∧ (∑ i,p i)=1 ∧
    (∀ i,rationalProjector (r i)) ∧ Function.Injective (fun i => angular (r i)) ∧
    measuredGain p r (4/25) read)

/-- Eight directional analyzers are necessary and sufficient to obtain the gain 4/25
when each entry of every rank-one projector is rational in the calibrated frame. -/
theorem rational_intensity_octet : rationalMenuLaw reading :=
  ⟨fun p r pos mass rat gain => seven_impossible p r pos mass rat gain,eight_attain⟩

end D5.S3.Geometry.UnitQuaternions.RationalIntensityOctet

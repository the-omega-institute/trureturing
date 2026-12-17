/- GID: D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentSplitOnset
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Native circle populations avoid every split prime at every finite order. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PrimeLocalCircle
import D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentPopulations
import D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentQuadrature
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic
import D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation

/-!
Native circle populations avoid every split prime at every finite order.

[Manuscript and proof](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#L845-L901).
-/

namespace D5.S3.Quantum.AURICOmega.NativeClock

noncomputable section

open PrimeLocalCircle PrimeLocalCircle

namespace NativeCirclePadicLocal

variable {p : ℕ} [Fact p.Prime]

/-- The subring of rationals integral at p is exactly the nonnegative part
of the rational p-adic valuation, with zero included. -/
private theorem valuation_nonneg_iff (q : ℚ) :
    0 ≤ padicValRat p q ↔ q ∈ localRationals p Fact.out := by
  have hden : (padicValNat p q.den = 0) ↔ ¬p ∣ q.den := by
    simpa only [not_not] using not_congr (dvd_iff_padicValNat_ne_zero q.den_nz).symm
  change 0 ≤ padicValRat p q ↔ ¬p ∣ q.den
  rw [← hden, padicValRat_def]
  constructor
  · intro h
    rcases q.num_or_den_zero_padicVal (Fact.out : p.Prime) with hn | hd
    · rw [hn] at h
      omega
    · exact hd
  · intro h
    rw [h, Nat.cast_zero, sub_zero]
    exact Int.natCast_nonneg _

/-- A nonzero rational of valuation zero is a unit in the prime-local subring. -/
private theorem inverse_of_zero_valuation (q : ℚ) (h : padicValRat p q = 0) :
    q⁻¹ ∈ localRationals p Fact.out := by
  apply (valuation_nonneg_iff q⁻¹).mp
  rw [padicValRat.inv,h,neg_zero]

/-- If two nonzero rationals have different valuations, the inverse of
one minus their ratio is integral at p. -/
private theorem inverse_one_sub_div_local (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : padicValRat p x ≠ padicValRat p y) :
    (1-x/y)⁻¹ ∈ localRationals p Fact.out := by
  let u := x/y
  have hu : u ≠ 0 := div_ne_zero hx hy
  have huv : padicValRat p u ≠ 0 := by
    unfold u
    rw [padicValRat.div hx hy,sub_ne_zero]
    exact hne
  have h1u : (1 : ℚ)-u ≠ 0 := by
    intro hh
    exact huv (by rw [← sub_eq_zero.mp hh, padicValRat.one])
  apply (valuation_nonneg_iff ((1:ℚ)-u)⁻¹).mp
  rw [padicValRat.inv,sub_eq_add_neg,
    padicValRat.add_eq_min (by simpa only [sub_eq_add_neg] using h1u) one_ne_zero (neg_ne_zero.mpr hu),
    padicValRat.one,padicValRat.neg]
  · exact neg_nonneg.mpr (min_le_left _ _)
  · simpa only [padicValRat.one,padicValRat.neg] using huv.symm


end NativeCirclePadicLocal

namespace NativeCircleSplitLifts

variable (p : ℕ) [Fact p.Prime]

private theorem p_ne_two (h5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro hz
  have h := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
  omega

private theorem lift_with_value (h5 : 5 ≤ p) (a : ℕ) (ha : 0 < a)
    (t q : ℤ) (hq : 1+t^2 = (p : ℤ)^a*q) (c : ZMod p) :
    ∃ u Q : ℤ, 1+u^2 = (p : ℤ)^a*Q ∧ (Q : ZMod p) = c := by
  let M := (p : ℤ)^a
  have hM : (M : ZMod p) = 0 := by
    simp only [M,Int.cast_pow,Int.cast_natCast,ZMod.natCast_self,zero_pow ha.ne']
  have ht : (t : ZMod p) ≠ 0 := by
    intro ht
    have he := congrArg (Int.cast : ℤ → ZMod p) hq
    change ((1+t^2 : ℤ) : ZMod p) = (M*q : ℤ) at he
    simp only [Int.cast_add,Int.cast_one,Int.cast_pow,Int.cast_mul,hM,zero_mul,ht,
      zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,one_ne_zero] at he
  have h2t : (2 : ZMod p)*(t : ZMod p) ≠ 0 := mul_ne_zero (p_ne_two p h5) ht
  let k : ℕ := ((c-(q:ZMod p))/(2*(t:ZMod p))).val
  let u := t+M*(k:ℤ)
  let Q := q+2*t*(k:ℤ)+M*(k:ℤ)^2
  refine ⟨u,Q,?_,?_⟩
  · change 1+(t+M*(k:ℤ))^2=M*(q+2*t*(k:ℤ)+M*(k:ℤ)^2)
    linear_combination hq
  · have hk : (k : ZMod p) = (c-(q:ZMod p))/(2*(t:ZMod p)) := ZMod.natCast_zmod_val _
    simp only [Q,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,
      hM,zero_mul,add_zero,hk]
    rw [mul_div_cancel₀ _ h2t]
    ring

private theorem exists_root_mod_pow (h5 : 5 ≤ p) (hsplit : p%4=1) (a : ℕ)
    (ha : 0 < a) : ∃ t : ℤ, (p : ℤ)^a ∣ 1+t^2 := by
  have hs : IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff,ZMod.card p]
    simp [hsplit]
  obtain ⟨r,hr⟩ := hs
  have hStart : ∃ t : ℤ, (p : ℤ) ∣ 1+t^2 := by
    refine ⟨(r.val:ℤ),?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_add,Int.cast_one,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
    linear_combination -hr
  cases a with
  | zero => omega
  | succ b =>
    induction b with
    | zero => simpa using hStart
    | succ b ih =>
      obtain ⟨t,q,hq⟩ := ih (Nat.succ_pos b)
      obtain ⟨u,Q,hQ,hzero⟩ := lift_with_value p h5 (b+1) (Nat.succ_pos b) t q hq 0
      obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
      refine ⟨u,z,?_⟩
      calc
        1+u^2 = (p : ℤ)^(b+1)*((p : ℤ)*z) := by rw [hQ,hz]
        _ = (p : ℤ)^(b+1+1)*z := by
          rw [show (p : ℤ)^(b+1+1) = (p : ℤ)^(b+1)*(p : ℤ) from pow_succ _ _]
          rw [mul_assoc]

/-- At every positive order a split prime has a residue whose value under
t²+1 is divisible by p to exactly that order. -/
private theorem exists_lift_of_exact_order (h5 : 5 ≤ p) (hsplit : p%4=1) (a : ℕ)
    (ha : 0 < a) : ∃ t q : ℤ, 1+t^2=(p:ℤ)^a*q ∧ (q:ZMod p)=1 := by
  obtain ⟨t,q,hq⟩ := exists_root_mod_pow p h5 hsplit a ha
  exact lift_with_value p h5 a ha t q hq 1


end NativeCircleSplitLifts

open D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation

namespace NativeCircleSplitValuation

variable (p : ℕ) [Fact p.Prime]

private theorem modEq_cast {x y : ℤ} (h : x ≡ y [ZMOD (p:ℤ)]) :
    (x : ZMod p) = (y : ZMod p) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h.dvd
  rw [Int.cast_sub, sub_eq_zero] at hz
  exact hz.symm

private theorem int_valuation_zero {q : ℤ} (h : (q : ZMod p) ≠ 0) :
    padicValInt p q = 0 :=
  padicValInt.eq_zero_of_not_dvd (fun hd => h ((ZMod.intCast_zmod_eq_zero_iff_dvd q p).mpr hd))

/-- The congruences chosen by the split-prime lift give a clock whose rational
p-adic valuation is minus the chosen positive order. -/
private theorem clock_valuation (h5 : 5 ≤ p) (a : ℕ) (ha : 0 < a) (t q : ℤ)
    (hq : 1+t^2=(p:ℤ)^a*q) (hqres : (q:ZMod p)=1)
    (A B : ℕ) (hA : (A : ℤ) ≡ t [ZMOD (p : ℤ)^(a+1)])
    (hB : (B : ℤ) ≡ 1 [ZMOD (p : ℤ)^(a+1)]) :
    padicValRat p (clock A B) = -(a : ℤ) := by
  let P : ℤ := p
  let num := (B:ℤ)^2-(A:ℤ)^2
  let den := (B:ℤ)^2+(A:ℤ)^2
  have hpow : P ∣ P^(a+1) := dvd_pow_self _ (Nat.succ_ne_zero a)
  have hAr := modEq_cast p (hA.of_dvd hpow)
  have hBr := modEq_cast p (hB.of_dvd hpow)
  have hp2 : (2:ZMod p) ≠ 0 := by
    intro hz
    have h := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
    omega
  have hPzero : ((P^a : ℤ) : ZMod p) = 0 := by
    simp only [P,Int.cast_pow,Int.cast_natCast,ZMod.natCast_self,zero_pow ha.ne']
  have he := congrArg (Int.cast : ℤ → ZMod p) hq
  change ((1+t^2 : ℤ) : ZMod p) = ((P^a*q : ℤ) : ZMod p) at he
  rw [Int.cast_mul,hPzero,zero_mul,Int.cast_add,Int.cast_one,Int.cast_pow] at he
  have hnum : (num : ZMod p) = 2 := by
    unfold num
    simp only [Int.cast_sub,Int.cast_pow,hAr,hBr,Int.cast_one,one_pow]
    linear_combination -he
  have hnum0 : num ≠ 0 := by
    intro hz
    exact hp2 (by simpa [hz] using hnum.symm)
  have hdenmod : (1+t^2) ≡ den [ZMOD P^(a+1)] := by
    simpa only [pow_two, one_mul, den] using
      (hB.symm.mul hB.symm).add (hA.symm.mul hA.symm)
  obtain ⟨z,hz⟩ := hdenmod.dvd
  let q' := q+P*z
  have hden : den = P^a*q' := by
    unfold q'
    rw [pow_succ] at hz
    change 1+t^2=P^a*q at hq
    linear_combination hq + hz
  have hq' : (q' : ZMod p) ≠ 0 := by
    have hh : (q' : ZMod p) = 1 := by
      simp only [q',P,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero,hqres]
    rw [hh]
    exact one_ne_zero
  have hq'0 : q' ≠ 0 := by
    intro hh
    exact hq' (by simp [hh])
  have hP0 : P ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hden0 : den ≠ 0 := hden ▸ mul_ne_zero (pow_ne_zero _ hP0) hq'0
  have hvPow : padicValRat p ((P : ℚ)^a) = a := by
    rw [padicValRat.pow, show (P : ℚ) = (p : ℚ) by simp [P],
      padicValRat.self (Fact.out : p.Prime).one_lt, mul_one]
  have hvr : padicValRat p (den : ℚ) = a := by
    rw [hden,Int.cast_mul,Int.cast_pow,padicValRat.mul (pow_ne_zero a (by exact_mod_cast hP0))
      (by exact_mod_cast hq'0), hvPow,padicValRat.of_int,int_valuation_zero p hq']
    simp
  have hclock : clock A B = (num : ℚ)/(den : ℚ) := by
    simp only [clock,num,den,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_natCast]
  rw [hclock,padicValRat.div (by exact_mod_cast hnum0) (by exact_mod_cast hden0),
    hvr,padicValRat.of_int,int_valuation_zero p (hnum.trans_ne hp2),Nat.cast_zero,zero_sub]


end NativeCircleSplitValuation

open NativeCircleResidueDensity NativeCircleApertureApproximation
open NativeCircleSplitLifts NativeCircleSplitValuation
open D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation

namespace NativeCircleSplitDensity

/-- Interior native circle speeds with any prescribed negative integral
p-adic valuation are dense for a split prime. -/
private theorem approximate_negative_valuation (p : ℕ) [Fact p.Prime]
    (h5 : 5 ≤ p) (hsplit : p%4=1) (a : ℕ) (ha : 0 < a)
    {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ x : ℚ, Native x ∧ |(x:ℝ)-r| < ε ∧ padicValRat p x = -(a:ℤ) := by
  obtain ⟨t,q,hq,hqres⟩ := exists_lift_of_exact_order p h5 hsplit a ha
  obtain ⟨u,hu0,hu1,hu⟩ := exists_real_aperture hr0 hr1
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp speed_continuous.continuousAt ε hε
  let M := p^(a+1)
  have hM : 0 < M := pow_pos (Fact.out : p.Prime).pos _
  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  let t0 := (t % (M : ℤ)).toNat
  have ht0 : (t0 : ℤ) = t % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hMZ.ne')
  obtain ⟨A,B,hA,hAB,hAm,hBm,hclose'⟩ := approximate_mod_class M hM t0 1 hu0 hu1 hδ
  have hAr : (A : ℤ) ≡ t [ZMOD (p : ℤ)^(a+1)] := by
    rw [← Nat.cast_pow]
    change (A : ℤ) ≡ t [ZMOD (M : ℤ)]
    have hk := Int.natCast_modEq_iff.mpr hAm
    rw [ht0] at hk
    exact hk.trans (by rw [Int.ModEq,Int.emod_emod])
  have hBr : (B : ℤ) ≡ 1 [ZMOD (p : ℤ)^(a+1)] := by
    rw [← Nat.cast_pow]
    exact Int.natCast_modEq_iff.mpr hBm
  refine ⟨clock A B, clock_native hA hAB, ?_, clock_valuation p h5 a ha t q hq hqres A B hAr hBr⟩
  have hd : dist ((A : ℝ)/B) u < δ := by rw [Real.dist_eq]; exact hclose'
  have hOut := hclose hd
  rw [Real.dist_eq,hu] at hOut
  rw [cast_clock (hA.trans hAB)]
  exact hOut


end NativeCircleSplitDensity

open Finset Polynomial
open PrimeLocalCircle NativeCirclePadicLocal

namespace NativeCircleSplitWeightFactors

variable {p : ℕ} [Fact p.Prime]

private abbrev Local := localRationals p (Fact.out : p.Prime)

/-- A Lagrange factor whose two nodes have distinct negative valuations is
represented over the prime-local rationals. -/
private theorem basisDivisor_coeff_local (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hyv : padicValRat p y < 0) (hneq : padicValRat p x ≠ padicValRat p y) :
    Lagrange.basisDivisor x y ∈ (Polynomial.mapRingHom (Local (p := p)).subtype).range := by
  have hyinv : y⁻¹ ∈ Local (p := p) :=
    (valuation_nonneg_iff _).mp (by rw [padicValRat.inv]; exact neg_nonneg.mpr hyv.le)
  have hscale : (1-x/y)⁻¹ ∈ Local (p := p) := inverse_one_sub_div_local x y hx hy hneq
  let u : Local (p := p) := ⟨y⁻¹,hyinv⟩
  let v : Local (p := p) := ⟨(1-x/y)⁻¹,hscale⟩
  refine ⟨C v * (1-C u*X),?_⟩
  change (C v * (1-C u*X)).map (Local (p := p)).subtype = _
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_one]
  change C ((1-x/y)⁻¹) * (1-C y⁻¹*X) = Lagrange.basisDivisor x y
  have hxy : x-y ≠ 0 := sub_ne_zero.mpr (fun h => hneq (congrArg (padicValRat p) h))
  have hden : (1-x/y) * (-y) = x-y := by
    field_simp [hy]
    ring
  have hmul : (1-x/y)⁻¹ * (-y)⁻¹ = (x-y)⁻¹ := by rw [← mul_inv, hden]
  have hpol : (1-C y⁻¹*X) = C (-y)⁻¹*(X-C y) := by
    rw [mul_sub]
    have hc : (-y)⁻¹*y = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel₀ hy]
    rw [← map_mul,hc,inv_neg,map_neg,neg_mul,map_neg,map_one]
    ring
  rw [hpol,← mul_assoc,← map_mul,hmul,Lagrange.basisDivisor]

/-- A scale of valuation L pays for the target moments uniformly. A
nonzero node of valuation at most -L supplies the inverse factor at zero. -/
private theorem scaled_zero_factor_local (x S : ℚ) (hx : x ≠ 0) (hS : S ≠ 0)
    (hpay : padicValRat p x + padicValRat p S ≤ 0) :
    Polynomial.C S⁻¹ * Lagrange.basisDivisor x 0 ∈
      (Polynomial.mapRingHom (Local (p := p)).subtype).range := by
  have hlocal : (S*x)⁻¹ ∈ Local (p := p) := by
    apply (valuation_nonneg_iff _).mp
    rw [padicValRat.inv,padicValRat.mul hS hx]
    omega
  let a : Local (p := p) := ⟨(S*x)⁻¹,hlocal⟩
  refine ⟨C a*X,?_⟩
  change (C a*X).map (Local (p := p)).subtype = _
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    Lagrange.basisDivisor,sub_zero,map_zero,← mul_assoc,← map_mul]
  change C ((S*x)⁻¹) * X = _
  rw [mul_inv]


end NativeCircleSplitWeightFactors

open Finset Polynomial
open PrimeLocalCircle NativeCirclePadicLocal NativeCircleInterpolation
open NativeCircleSplitWeightFactors

namespace NativeCircleSplitWeightLocal

variable {p : ℕ} [Fact p.Prime] {d : ℕ}
private abbrev Local := localRationals p (Fact.out : p.Prime)

/-- The shifted rational weights are local even when the nodes away from zero
have poles. The inverse zero-node factor pays the valuation bound on the moments. -/
private theorem shifted_weights_local
    (z μ : Fin (d+1) → ℚ) (hz0 : z 0 = 0) (hμ0 : μ 0 = 1)
    (hz : ∀ j ≠ 0, z j ≠ 0 ∧ padicValRat p (z j) < 0)
    (hDistinct : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j →
      padicValRat p (z i) ≠ padicValRat p (z j))
    (S : ℚ) (hS : S ≠ 0) (hPay : ∀ j ≠ 0, padicValRat p (z j) + padicValRat p S ≤ 0)
    (hμ : ∀ k ≠ 0, S * μ k ∈ Local (p := p)) :
    ∀ j, weight μ z j ∈ Local (p := p) := by
  classical
  have hinj : Function.Injective z := by
    intro i j h
    by_cases hi : i = 0
    · subst i
      rw [hz0] at h
      by_contra hn
      exact (hz j (Ne.symm hn)).1 h.symm
    · by_cases hj : j = 0
      · subst j
        exact ((hz i hi).1 (h.trans hz0)).elim
      · by_contra hne
        exact hDistinct i j hi hj hne (congrArg (padicValRat p) h)
  have hf (j : Fin (d+1)) (hj : j ≠ 0) : weight μ z j ∈ Local (p := p) := by
    let Q := Lagrange.basis univ z j
    let φ := Polynomial.mapRingHom (Local (p := p)).subtype
    let F : Fin (d+1) → ℚ[X] := fun k => Lagrange.basisDivisor (z j) (z k)
    have h0 : 0 ∈ (univ : Finset (Fin (d+1))).erase j :=
      mem_erase.mpr ⟨Ne.symm hj, mem_univ _⟩
    have hQ : C S⁻¹ * Q ∈ φ.range := by
      change C S⁻¹ * (∏ k ∈ univ.erase j, F k) ∈ φ.range
      rw [← mul_prod_erase _ _ h0, ← mul_assoc]
      refine mul_mem ?_ (Subring.prod_mem _ fun k hk => ?_)
      · change C S⁻¹ * Lagrange.basisDivisor (z j) (z 0) ∈ φ.range
        rw [hz0]
        exact scaled_zero_factor_local (z j) S (hz j hj).1 hS (hPay j hj)
      · have hkn : k ≠ 0 := (mem_erase.mp hk).1
        have hkj : k ≠ j := (mem_erase.mp (mem_erase.mp hk).2).1
        exact basisDivisor_coeff_local (z j) (z k) (hz j hj).1 (hz k hkn).1
          (hz k hkn).2 (hDistinct j k hj hkn hkj.symm)
    obtain ⟨Qp,hQp⟩ := hQ
    change Qp.map (Local (p := p)).subtype = C S⁻¹*Q at hQp
    have hc (k : ℕ) : S⁻¹ * Q.coeff k ∈ Local (p := p) := by
      have he := congrArg (fun P : ℚ[X] => P.coeff k) hQp
      rw [coeff_map,coeff_C_mul] at he
      rw [← he]
      exact (Qp.coeff k).property
    have hc0 : Q.coeff 0 = 0 := by
      have he : Q.eval (z 0) = 0 := Lagrange.eval_basis_of_ne hj (mem_univ 0)
      exact (coeff_zero_eq_eval_zero Q).trans (by simpa only [hz0] using he)
    change (∑ k : Fin (d+1), Q.coeff k * μ k) ∈ Local (p := p)
    apply sum_mem
    intro k _
    by_cases hk : k = 0
    · subst k
      simpa only [Fin.val_zero,hc0,zero_mul] using (Local (p := p)).zero_mem
    · have hg := mul_mem (hc k.val) (hμ k hk)
      convert hg using 1
      field_simp [hS]
  intro j
  by_cases hj : j = 0
  · subst j
    have hsum := exact_moments μ z hinj (0 : Fin (d+1))
    simp only [Fin.val_zero,pow_zero,mul_one,hμ0] at hsum
    rw [← Finset.sum_erase_add _ _ (mem_univ (0 : Fin (d+1)))] at hsum
    have hr : (1:ℚ) - ∑ k ∈ univ.erase (0 : Fin (d+1)), weight μ z k ∈ Local (p := p) :=
      sub_mem (Local (p := p)).one_mem (sum_mem fun k hk => hf k (mem_erase.mp hk).1)
    have he : (1:ℚ) - ∑ k ∈ univ.erase (0 : Fin (d+1)), weight μ z k = weight μ z 0 := by
      rw [← hsum]
      ring
    exact he ▸ hr
  · exact hf j hj


end NativeCircleSplitWeightLocal

open Finset Polynomial
open NativeCircleInterpolation PrimeLocalCircle

namespace NativeCircleShiftedMoments

/-- Target raw moments after translating the origin to the first node. -/
def shiftedMoment (b : ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ range (k+1), (k.choose j : ℚ) * (-b)^(k-j) * nativeTargetMoment j

private theorem shiftedMoment_zero (b : ℚ) : shiftedMoment b 0 = 1 := by
  norm_num [shiftedMoment,nativeTargetMoment,Finset.sum_range_succ]

private theorem translated_exact {n : ℕ} (r w : Fin n → ℚ) (b : ℚ)
    (hexact : ∀ k : Fin n, (∑ i, w i*r i^k.val) = nativeTargetMoment k.val)
    (k : Fin n) : (∑ i, w i*(r i-b)^k.val) = shiftedMoment b k.val := by
  have h (i : Fin n) :
      (r i-b)^k.val = ∑ j ∈ range (k.val+1),
        (k.val.choose j : ℚ) * (-b)^(k.val-j) * r i^j := by
    rw [sub_eq_add_neg,add_pow]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [h,mul_sum]
  rw [sum_comm]
  unfold shiftedMoment
  apply sum_congr rfl
  intro j hj
  have hjk : j < n := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans_lt k.isLt
  calc
    (∑ i, w i*((k.val.choose j : ℚ)*(-b)^(k.val-j)*r i^j)) =
        ((k.val.choose j : ℚ)*(-b)^(k.val-j)) * ∑ i, w i*r i^j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [show (∑ i, w i*r i^j) = nativeTargetMoment j from hexact ⟨j,hjk⟩]

private theorem polynomial_exact {n : ℕ} (mom z w : Fin n → ℚ)
    (hexact : ∀ k : Fin n, (∑ i, w i*z i^k.val) = mom k)
    (P : ℚ[X]) (hP : P.natDegree < n) :
    (∑ i, w i*P.eval (z i)) = momentFunctional mom P := by
  simp_rw [eval_eq_sum_range' hP,mul_sum]
  rw [sum_comm]
  change _ = ∑ k : Fin n, P.coeff k.val * mom k
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑ i, w i * (P.coeff k * z i^k)) n]
  apply sum_congr rfl
  intro k _
  calc
    (∑ i, w i*(P.coeff k*z i^k.val)) =
        P.coeff k*(∑ i, w i*z i^k.val) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hexact k]

/-- Translation preserves the unique interpolatory weights. -/
private theorem shifted_weight_eq {n : ℕ} (r : Fin n → ℚ) (hr : Function.Injective r) (b : ℚ) (i : Fin n) :
    weight (fun k : Fin n => nativeTargetMoment k.val) r i =
    weight (fun k : Fin n => shiftedMoment b k.val) (fun j => r j-b) i := by
  let w := weight (fun k : Fin n => nativeTargetMoment k.val) r
  let z := fun j => r j-b
  let μ := fun k : Fin n => shiftedMoment b k.val
  have hzi : Function.Injective z := by
    intro i j h
    apply hr
    have hh : r i-b = r j-b := h
    linarith only [hh]
  have hexact : ∀ k : Fin n, (∑ j, w j*z j^k.val) = μ k :=
    translated_exact r w b (exact_moments _ r hr)
  let Q := Lagrange.basis univ z i
  have hdeg := Lagrange.degree_basis hzi.injOn (mem_univ i)
  have hQ : Q.natDegree < n := by
    have he : Q.natDegree = n-1 := natDegree_eq_of_degree_eq_some (by simpa using hdeg)
    have := i.isLt
    omega
  have he := polynomial_exact μ z w hexact Q hQ
  change w i = momentFunctional μ Q
  rw [← he,sum_eq_single i]
  · rw [show Q.eval (z i)=1 from Lagrange.eval_basis_self hzi.injOn (mem_univ i),mul_one]
  · intro j _ hji
    rw [show Q.eval (z j)=0 from Lagrange.eval_basis_of_ne hji.symm (mem_univ j),mul_zero]
  · intro hi
    exact (hi (mem_univ i)).elim


end NativeCircleShiftedMoments

open Filter Finset Set
open scoped Topology
open D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation
open PrimeLocalCircle NativeMomentPopulations NativeCircleGaussTarget
open NativeCircleWeightContinuity NativeCircleInterpolation NativeCircleWeightPopulation
open NativeCircleSplitDensity NativeCircleSplitWeightLocal NativeCircleShiftedMoments

namespace NativeMomentSplitOnset

/-- At every order, for each split prime there is an exact positive native
population whose address count is coprime to that prime. -/
theorem split_prime_population (p d : ℕ) (hp : p.Prime) (hsplit : p%4=1) :
    ∃ N ∈ addressCounts d, 0 < N ∧ ¬p∣N := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have h5 : 5 ≤ p := by have := hp.two_le; omega
  let n := d+1
  let mom (j : Fin n) := nativeTargetMoment j.val
  let momR (j : Fin n) : ℝ := mom j
  let R := localRationals p hp
  obtain ⟨x,hx,hpos⟩ := positive_target_weights n
  have good (i : Fin n) : ∀ᶠ y : Fin n → ℝ in 𝓝 x,
      interior (y i) ∧ 0 < weight momR y i := by
    have hi : ContinuousAt (fun y : Fin n → ℝ => y i) x := (continuous_apply i).continuousAt
    exact (hi.eventually (interior_open.mem_nhds (hpos i).1)).and
      ((continuousAt_weight momR x hx i).eventually (Ioi_mem_nhds (hpos i).2))
  have hgood : ∀ᶠ y : Fin n → ℝ in 𝓝 x, ∀ i,
      interior (y i) ∧ 0 < weight momR y i :=
    Filter.eventually_all.2 good
  obtain ⟨ε,hε,hnear⟩ := Metric.eventually_nhds_iff.mp hgood
  have hr (i : Fin n) : 0 < x i ∧ x i < 1 := interior_subset_unit (hpos i).1
  obtain ⟨b,hb,hbNear,hbVal⟩ := approximate_negative_valuation p h5 hsplit 1 (by decide)
    (hr 0).1 (hr 0).2 hε
  let μ (i : Fin n) := shiftedMoment b i.val
  let S : ℕ := ∏ i, (μ i).den
  have hS : 0 < S := prod_pos fun i _ => (μ i).pos
  have hS0 : (S : ℚ) ≠ 0 := by exact_mod_cast hS.ne'
  have hμ (i : Fin n) : (S:ℚ)*μ i ∈ R := by
    have hd : (μ i).den ∣ S := Finset.dvd_prod_of_mem (fun i => (μ i).den) (mem_univ i)
    obtain ⟨m,hm⟩ := hd
    rw [hm,Nat.cast_mul,mul_comm ((μ i).den : ℚ),mul_assoc]
    have hmul : ((μ i).den : ℚ)*μ i = ((μ i).num : ℚ) := by
      have hden : ((μ i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (μ i).den_nz
      exact mul_comm _ _ |>.trans ((div_eq_iff hden).mp (Rat.num_div_den (μ i))).symm
    rw [hmul]
    exact mul_mem (natCast_mem R m) (intCast_mem R (μ i).num)
  let a (i : Fin n) := if i=0 then 1 else (padicValRat p (S:ℚ)).natAbs+i.val+2
  have hbig (i : Fin n) (hi : i ≠ 0) : 1 < a i := by
    simp only [a,ite_eq_right hi]
    omega
  have hPay (i : Fin n) (hi : i ≠ 0) : padicValRat p (S:ℚ) ≤ (a i : ℤ) := by
    simp only [a,ite_eq_right hi,Nat.cast_add,Nat.cast_ofNat]
    omega
  have hap (i : Fin n) : ∃ r : ℚ,
      Native r ∧ |(r:ℝ)-x i| < ε ∧ padicValRat p r = -(a i : ℤ) ∧ (i=0 → r=b) := by
    by_cases hi : i=0
    · subst i
      refine ⟨b,hb,hbNear,?_,fun _ => rfl⟩
      simpa only [a,ite_eq_left rfl] using hbVal
    · obtain ⟨r,hn,hd,hv⟩ := approximate_negative_valuation p h5 hsplit (a i)
        (Nat.zero_lt_of_lt (hbig i hi)) (hr i).1 (hr i).2 hε
      exact ⟨r,hn,hd,hv,fun h => (hi h).elim⟩
  choose r hrNative hrNear hrVal hrZero using hap
  have hr0 : r 0 = b := hrZero 0 rfl
  have haInj : Function.Injective a := by
    intro i j h
    by_cases hi : i=0
    · subst i
      by_contra hj
      have hv := hbig j (Ne.symm hj)
      have h0 : a 0 = 1 := by simp [a]
      omega
    · by_cases hj : j=0
      · subst j
        have hv := hbig i hi
        have h0 : a 0 = 1 := by simp [a]
        omega
      · apply Fin.ext
        simp only [a,ite_eq_right hi,ite_eq_right hj] at h
        omega
  have hrInj : Function.Injective r := by
    intro i j h
    apply haInj
    have he := congrArg (padicValRat p) h
    rw [hrVal i,hrVal j] at he
    exact_mod_cast neg_inj.mp he
  let z (i : Fin n) := r i-b
  have hz0 : z 0 = 0 := by simp only [z,hr0,sub_self]
  have hval (i : Fin n) (hi : i ≠ 0) :
      z i ≠ 0 ∧ padicValRat p (z i) = -(a i : ℤ) := by
    have hi0 : r i ≠ 0 := by
      intro h
      have he := hrVal i
      rw [h,padicValRat.zero] at he
      have := hbig i hi
      omega
    have hb0 : b ≠ 0 := by
      intro h
      rw [h,padicValRat.zero] at hbVal
      norm_num at hbVal
    have hne : r i-b ≠ 0 := sub_ne_zero.mpr (fun he => hi (hrInj (he.trans hr0.symm)))
    refine ⟨hne,?_⟩
    change padicValRat p (r i-b) = _
    rw [sub_eq_add_neg, padicValRat.add_eq_of_lt
      (by simpa only [sub_eq_add_neg] using hne) hi0 (neg_ne_zero.mpr hb0)
      (by rw [padicValRat.neg,hbVal,hrVal i]; have := hbig i hi; omega), hrVal i]
  have hzNeg (i : Fin n) (hi : i ≠ 0) :
      z i ≠ 0 ∧ padicValRat p (z i) < 0 := by
    obtain ⟨hzero,hv⟩ := hval i hi
    refine ⟨hzero,?_⟩
    rw [hv]
    have := hbig i hi
    omega
  have hdiff (i j : Fin n) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
      padicValRat p (z i) ≠ padicValRat p (z j) := by
    rw [(hval i hi).2,(hval j hj).2]
    intro h
    exact hij (haInj (by exact_mod_cast neg_inj.mp h))
  have hweights := shifted_weights_local z μ hz0 (shiftedMoment_zero b) hzNeg hdiff
    (S:ℚ) hS0 (fun i hi => by rw [(hval i hi).2]; have := hPay i hi; omega) (fun i _ => hμ i)
  let rR (i : Fin n) : ℝ := r i
  let w := weight mom r
  have hrR : dist rR x < ε := (dist_pi_lt_iff hε).mpr (fun i => by
    rw [Real.dist_eq]
    exact hrNear i)
  have hwLocal (i : Fin n) : w i ∈ R := by
    change weight mom r i ∈ R
    rw [shifted_weight_eq r hrInj b i]
    exact hweights i
  have hrInterior (i : Fin n) : InteriorNative (r i) := by
    refine ⟨hrNative i,?_⟩
    have hh := (hnear hrR i).1
    change (8*(r i : ℝ)-4)^2<7 at hh
    exact_mod_cast hh
  have hwPos (i : Fin n) : 0 < w i := by
    have hh := (hnear hrR i).2
    change 0 < weight (fun j => (mom j : ℝ)) (fun j => (r j : ℝ)) i at hh
    rw [← weight_cast mom r i] at hh
    exact_mod_cast hh
  have hexact (k : ℕ) (hk : k ≤ d) : (∑ i, w i*r i^k) = nativeTargetMoment k :=
    exact_moments mom r hrInj ⟨k,Nat.lt_succ_iff.mpr hk⟩
  exact population_of_positive_local_weights p hp r w hrInterior hwPos hwLocal hexact


end NativeMomentSplitOnset

end

end D5.S3.Quantum.AURICOmega.NativeClock

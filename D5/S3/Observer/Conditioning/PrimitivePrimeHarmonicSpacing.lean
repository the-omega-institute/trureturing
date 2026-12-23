/- GID: D5/S3/Observer/Conditioning/PrimitivePrimeHarmonicSpacing
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/PrimitivePrimeHarmonicSpacing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The first nonzero order and three aligned readings recover the primitive prime, exponent, harmonic spacing and projected phase, including a vanished fundamental. -/
import D5.S3.Observer.Conditioning.PrimeTripleHarmonicIdentification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.PrimitivePrimeHarmonicSpacing
open D5.S3.Observer.Conditioning.PrimeTripleHarmonicIdentification
structure Install where
  signal : Resonance
  spacing : ℕ
  positive : 0 < spacing
  primitive : Nat.Coprime signal.exponent spacing

/-- The folded coefficient at an absolute harmonic order. -/
def sample (s : Install) (j : ℕ) : ℝ :=
  if s.spacing ∣ j then primeRead 0 s.signal (j/s.spacing) else 0

/-- The first possible detected order, with doubling in a zero fundamental installation. -/
def stride (s : Install) := if Real.cos s.signal.phase = 0 then 2 else 1
def firstIndex (s : Install) := stride s * s.spacing

def doubled (s : Resonance) : Resonance where
  prime := s.prime
  isPrime := s.isPrime
  exponent := 2*s.exponent
  positive := by have := s.positive; omega
  phase := 2*s.phase

def effective (s : Install) := if Real.cos s.signal.phase = 0 then doubled s.signal else s.signal

private theorem rpos (s : Resonance) : 0 < radius s := by
  have h : 0 < (s.prime : ℝ) := by exact_mod_cast s.isPrime.pos
  unfold radius radiusSq
  positivity

private theorem nonzeroGain (s : Resonance) : gain s ≠ 0 :=
  (Real.log_pos (show 1 < (s.prime : ℝ) by exact_mod_cast s.isPrime.one_lt)).ne'

private theorem radiusDouble (s : Resonance) : radius (doubled s) = (radius s)^2 := by
  have h : 0 ≤ (1 : ℝ)/(s.prime : ℝ)^s.exponent := by positivity
  change Real.sqrt (1/(s.prime:ℝ)^(2*s.exponent)) =
    (Real.sqrt (1/(s.prime:ℝ)^s.exponent))^2
  rw [Real.sq_sqrt h,Nat.mul_comm 2 s.exponent,pow_mul]
  rw [show (1 : ℝ)/((s.prime:ℝ)^s.exponent)^2 = (1/((s.prime:ℝ)^s.exponent))^2 by simp]
  exact Real.sqrt_sq h

private theorem sampled (s : Install) (k : ℕ) : sample s (k*s.spacing) = primeRead 0 s.signal k := by
  have pos := s.positive
  simp [sample,Nat.mul_div_cancel _ pos]

private theorem first_nonzero (s : Install) : 0 < firstIndex s ∧ sample s (firstIndex s) ≠ 0 ∧
    ∀ j : ℕ, 0 < j → j < firstIndex s → sample s j = 0 := by
  have pos := s.positive
  by_cases zero : Real.cos s.signal.phase = 0
  · have index : firstIndex s = 2*s.spacing := by simp [firstIndex,stride,zero]
    rw [index,sampled]
    refine ⟨by omega,?_,?_⟩
    · simp [primeRead,Real.cos_two_mul,zero,nonzeroGain,(rpos s.signal).ne']
    · intro j hj hsmall
      by_cases dvd : s.spacing ∣ j
      · obtain ⟨m,rfl⟩ := dvd
        have hm : m=1 := by
          by_contra hn
          have : m = 0 ∨ 2 ≤ m := by omega
          rcases this with hz | htwo
          · simp [hz] at hj
          · have bigger := Nat.mul_le_mul_left s.spacing htwo
            omega
        subst m
        simp [sample,pos.ne',primeRead,zero]
      · simp [sample,dvd]
  · have index : firstIndex s = s.spacing := by simp [firstIndex,stride,zero]
    rw [index]
    refine ⟨pos,?_,?_⟩
    · simpa [sample,pos.ne',primeRead,nonzeroGain,(rpos s.signal).ne'] using zero
    · intro j hj hsmall
      have nd : ¬ s.spacing ∣ j := fun dv => (not_le_of_gt hsmall) (Nat.le_of_dvd hj dv)
      simp [sample,nd]

private theorem measured_effective (s : Install) (k : ℕ) :
    sample s (k*firstIndex s) = primeRead 0 (effective s) k := by
  by_cases zero : Real.cos s.signal.phase=0
  · have index : firstIndex s = 2*s.spacing := by simp [firstIndex,stride,zero]
    have eff : effective s = doubled s.signal := by simp [effective,zero]
    rw [index,←Nat.mul_assoc,sampled,eff]
    unfold primeRead
    rw [radiusDouble,←pow_mul,Nat.mul_comm k 2]
    change _ = gain s.signal * radius s.signal ^ (2*k) * Real.cos ((k:ℝ)*(2*s.signal.phase-0))
    congr 1
    congr 1
    push_cast
    ring
  · simp [firstIndex,stride,effective,zero,sampled]

private theorem correction (s : Install) :
    (effective s).exponent.gcd (firstIndex s) = stride s ∧
    (effective s).exponent = stride s * s.signal.exponent := by
  by_cases zero : Real.cos s.signal.phase=0 <;>
    simp [effective,stride,firstIndex,zero,doubled,Nat.gcd_mul_left,s.primitive.gcd_eq_one]
private theorem primitiveRecovery (s t : Install)
    (sameK : firstIndex s = firstIndex t)
    (names : identified 0 (effective s) = identified 0 (effective t)) :
    s.signal.prime=t.signal.prime ∧ s.signal.exponent=t.signal.exponent ∧
      s.spacing=t.spacing ∧ Real.cos s.signal.phase=Real.cos t.signal.phase := by
  obtain ⟨hp,hA,hc⟩ : (effective s).prime=(effective t).prime ∧
      (effective s).exponent=(effective t).exponent ∧
      Real.cos (effective s).phase = Real.cos (effective t).phase := by
    simpa [identified] using names
  have hs := correction s
  have ht := correction t
  have hstride : stride s = stride t := by
    rw [←hs.1,hA,sameK,ht.1]
  have he : s.signal.exponent=t.signal.exponent := by
    rw [hs.2,ht.2,←hstride] at hA
    exact Nat.eq_of_mul_eq_mul_left (by unfold stride; split <;> decide) hA
  have hq : s.spacing=t.spacing := by
    change stride s*s.spacing=stride t*t.spacing at sameK
    rw [←hstride] at sameK
    exact Nat.eq_of_mul_eq_mul_left (by unfold stride; split <;> decide) sameK
  by_cases zs : Real.cos s.signal.phase=0 <;> by_cases zt : Real.cos t.signal.phase=0
  · exact ⟨by simpa [effective,zs,zt,doubled] using hp,he,hq,zs.trans zt.symm⟩
  · simp [stride,zs,zt] at hstride
  · simp [stride,zs,zt] at hstride
  · exact ⟨by simpa [effective,zs,zt] using hp,he,hq,by simpa [effective,zs,zt] using hc⟩

/-- A report gives the first positive detected order along with its three aligned harmonics. -/
abbrev Report := ℕ × (Fin 3 → ℝ)

def record (s : Install) : Report :=
  (firstIndex s,fun i => sample s ((i.val+1)*firstIndex s))

/-- Identity of the primitive resonance and its observable relative phase. -/
def key (s : Install) := (s.signal.prime,s.signal.exponent,s.spacing,Real.cos s.signal.phase)

private theorem record_equivalence
    (three : ∀ s t : Resonance, (∀ n : ℕ, 1≤n → n≤3 → primeRead 0 s n=primeRead 0 t n) ↔
      identified 0 s = identified 0 t) (s t : Install) :
    record s = record t ↔ key s = key t := by
  constructor
  · intro measured
    have first := congrArg Prod.fst measured
    have values := congrArg Prod.snd measured
    have align (n : ℕ) (lo : 1≤n) (hi : n≤3) :
        primeRead 0 (effective s) n = primeRead 0 (effective t) n := by
      let i : Fin 3 := ⟨n-1,by omega⟩
      have index : i.val+1 = n := by dsimp [i];omega
      have h := congrFun values i
      change sample s ((i.val+1)*firstIndex s) = sample t ((i.val+1)*firstIndex t) at h
      simpa [index,measured_effective] using h
    have chosen := primitiveRecovery s t first ((three _ _).mp align)
    simpa [key] using chosen
  · intro same
    obtain ⟨p,A,q,c⟩ : s.signal.prime=t.signal.prime ∧ s.signal.exponent=t.signal.exponent ∧
      s.spacing=t.spacing ∧ Real.cos s.signal.phase = Real.cos t.signal.phase := by simpa [key] using same
    have hk : firstIndex s = firstIndex t := by simp [firstIndex,stride,c,q]
    have names : identified 0 (effective s) = identified 0 (effective t) := by
      by_cases zt : Real.cos t.signal.phase=0
      · have zs := c.trans zt
        simp [identified,effective,zs,zt,doubled,p,A,Real.cos_two_mul]
      · simp [identified,effective,zt,p,A,c]
    have aligned := (three _ _).mpr names
    refine Prod.ext hk (funext fun i => ?_)
    change sample s ((i.val+1)*firstIndex s) = sample t ((i.val+1)*firstIndex t)
    rw [measured_effective,measured_effective]
    apply aligned <;> omega
/-- Rotate the instrument origin, expressed in radians relative to the given signal. -/
def atOrigin (offset : ℝ) (s : Install) : Install :=
  {s with signal := {s.signal with phase := s.signal.phase - offset}}

def read (offset : ℝ) (s : Install) : Report := record (atOrigin offset s)

private theorem first_dvd_of_detected (s : Install) (j : ℕ) (detected : sample s j ≠ 0) :
    firstIndex s ∣ j := by
  by_cases supported : s.spacing ∣ j
  · obtain ⟨k, rfl⟩ := supported
    by_cases zero : Real.cos s.signal.phase = 0
    · have even : 2 ∣ k := by
        by_contra odd
        have hk : Odd k := Nat.not_even_iff_odd.mp (fun h => odd (even_iff_two_dvd.mp h))
        have trig := Polynomial.Chebyshev.T_real_cos s.signal.phase (k : ℤ)
        rw [zero, Polynomial.Chebyshev.T_eval_zero_of_odd ℝ ((Int.odd_coe_nat k).mpr hk)] at trig
        apply detected
        rw [Nat.mul_comm,sampled]
        simp [primeRead, show Real.cos ((k:ℝ)*s.signal.phase) = 0 by exact_mod_cast trig.symm]
      obtain ⟨t,rfl⟩ := even
      refine ⟨t, ?_⟩
      simp [firstIndex,stride,zero,Nat.mul_left_comm,Nat.mul_comm]
    · simp [firstIndex,stride,zero]
  · exact False.elim (detected (by simp [sample,supported]))

/-- The reported index is the first positive nonzero coefficient. Its three aligned readings
identify the original prime and coprime exponent and spacing, together with the relative cosine. -/
def spacingLaw (offset : ℝ) (observe : Install → Report) : Prop :=
  (∀ s : Install, let p := atOrigin offset s
    0 < (observe s).1 ∧ sample p (observe s).1 ≠ 0 ∧
      (∀ j : ℕ, 0 < j → j < (observe s).1 → sample p j = 0) ∧
      (∀ j : ℕ, sample p j ≠ 0 → (observe s).1 ∣ j) ∧
      (∀ i : Fin 3, (observe s).2 i = sample p ((i.val+1)*(observe s).1))) ∧
  (∀ s t : Install, observe s = observe t ↔ key (atOrigin offset s) = key (atOrigin offset t))

/-- Detecting the first nonzero harmonic permits blind reconstruction of the primitive
single-prime resonance from its first three aligned orders. -/
theorem primitive_prime_harmonic_spacing (offset : ℝ) : spacingLaw offset (read offset) := by
  refine ⟨?_, fun s t => record_equivalence (prime_triple_harmonic_identification 0).1
    (atOrigin offset s) (atOrigin offset t)⟩
  intro s
  have first := first_nonzero (atOrigin offset s)
  exact ⟨first.1,first.2.1,first.2.2,first_dvd_of_detected (atOrigin offset s),fun _ => rfl⟩

end D5.S3.Observer.Conditioning.PrimitivePrimeHarmonicSpacing

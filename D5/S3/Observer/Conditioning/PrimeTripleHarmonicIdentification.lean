/- GID: D5/S3/Observer/Conditioning/PrimeTripleHarmonicIdentification
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/PrimeTripleHarmonicIdentification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three harmonics of a folded prime resonance identify its prime, exponent and projected phase, and two genuine prime resonances can have identical first two readings. -/
import D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.PrimeTripleHarmonicIdentification
open D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse


open D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse

private theorem second_readout (B x R : ℝ) : m B x R 2 = B * (2 * x ^ 2 - R) := by
  change B * (2 * x * x - R * 1) = _
  ring

private theorem reciprocal_readout {B x R : ℝ} (h : Admissible B x R) :
    m B x R 3 = -2 * m B x R 1 ^ 3 * (B⁻¹) ^ 2 + 3 * m B x R 1 * m B x R 2 * B⁻¹ ∧
    m B x R 2 ≤ m B x R 1 ^ 2 * B⁻¹ := by
  have hB : B ≠ 0 := ne_of_gt h.1
  have hm1 : m B x R 1 = B * x := rfl
  rw [hm1, second_readout]
  constructor
  · change B * (2 * x * (2 * x * x - R * 1) - R * x) = _
    field_simp [hB]
    ring
  · calc
      B * (2 * x ^ 2 - R) ≤ B * x ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [h.2.2]) h.1.le
      _ = (B * x) ^ 2 * B⁻¹ := by
        field_simp [hB]

private theorem triple_nonzero {B x R C y S : ℝ} (h : Admissible B x R) (k : Admissible C y S)
    (h1 : m B x R 1 = m C y S 1) (h2 : m B x R 2 = m C y S 2)
    (h3 : m B x R 3 = m C y S 3) (nz : m B x R 1 ≠ 0) :
    B = C ∧ x = y ∧ R = S := by
  obtain ⟨hW, hV⟩ := reciprocal_readout h
  obtain ⟨kW, kV⟩ := reciprocal_readout k
  rw [← h1, ← h2, ← h3] at kW
  rw [← h1, ← h2] at kV
  let U := m B x R 1
  let V := m B x R 2
  let t := B⁻¹
  let t' := C⁻¹
  have hpoly : -2 * U ^ 3 * t ^ 2 + 3 * U * V * t =
      -2 * U ^ 3 * t' ^ 2 + 3 * U * V * t' := hW.symm.trans kW
  have ht : t = t' := by
    by_contra hne
    have hfactor : U * (t - t') * (2 * (U ^ 2 * (t + t')) - 3 * V) = 0 := by
      calc
        _ = (-2 * U ^ 3 * t' ^ 2 + 3 * U * V * t') -
            (-2 * U ^ 3 * t ^ 2 + 3 * U * V * t) := by ring
        _ = 0 := sub_eq_zero.mpr hpoly.symm
    have hroot : 2 * (U ^ 2 * (t + t')) = 3 * V :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left
        (mul_ne_zero nz (sub_ne_zero.mpr hne)))
    have hsum : 2 * V ≤ U ^ 2 * (t + t') := by
      rw [two_mul, mul_add]
      exact add_le_add hV kV
    have hpos : 0 < U ^ 2 * (t + t') :=
      mul_pos (sq_pos_of_ne_zero nz) (add_pos (inv_pos.mpr h.1) (inv_pos.mpr k.1))
    linarith only [hroot, hsum, hpos]
  have hBC : B = C := by
    simpa only [t, t', inv_inv] using congrArg (fun b : ℝ => b⁻¹) ht
  refine ⟨hBC, ?_⟩
  subst C
  change B * x = B * y at h1
  have hxy : x = y := mul_left_cancel₀ (ne_of_gt h.1) h1
  refine ⟨hxy, ?_⟩
  simp only [second_readout, hxy] at h2
  have hrad := mul_left_cancel₀ (ne_of_gt h.1) h2
  linarith only [hrad]

private theorem prime_log_over_power_injective {p q A B : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hA : 0 < A) (hB : 0 < B)
    (h : Real.log (p : ℝ) / (p : ℝ) ^ A = Real.log (q : ℝ) / (q : ℝ) ^ B) :
    p = q ∧ A = B := by
  have hp_gt_one : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hq_gt_one : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hp_pos : 0 < (p : ℝ) := zero_lt_one.trans hp_gt_one
  have hq_pos : 0 < (q : ℝ) := zero_lt_one.trans hq_gt_one
  have hp_den_pos : 0 < (p : ℝ) ^ A := zero_lt_one.trans (one_lt_pow₀ hp_gt_one hA.ne')
  have hq_den_pos : 0 < (q : ℝ) ^ B := zero_lt_one.trans (one_lt_pow₀ hq_gt_one hB.ne')
  have hcross := (div_eq_div_iff hp_den_pos.ne' hq_den_pos.ne').mp h
  have hlogs : Real.log ((p ^ (q ^ B) : ℕ) : ℝ) = Real.log ((q ^ (p ^ A) : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow, Real.log_pow, mul_comm] using hcross
  have hreal : ((p ^ (q ^ B) : ℕ) : ℝ) = ((q ^ (p ^ A) : ℕ) : ℝ) :=
    Real.log_injOn_pos
      (by simpa only [Set.mem_Ioi, Nat.cast_pow] using pow_pos hp_pos (q ^ B))
      (by simpa only [Set.mem_Ioi, Nat.cast_pow] using pow_pos hq_pos (p ^ A))
      hlogs
  have hpowers : p ^ (q ^ B) = q ^ (p ^ A) := by exact_mod_cast hreal
  have hdiv : p ∣ q ^ (p ^ A) := hpowers ▸ dvd_pow_self p (pow_ne_zero B hq.ne_zero)
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdiv)
  subst q
  have hinj : Function.Injective (fun n : ℕ => p ^ n) :=
    (pow_right_strictMono₀ hp.one_lt).injective
  exact ⟨rfl, hinj (hinj hpowers.symm)⟩

private theorem angles_ratio {t : ℝ} (l : 3/2 < t) (u : t < 2) :
    ∃ c d : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ d ∧ d ≤ 1 ∧
      c/2=t*d/3 ∧ (2*c^2-1)/4=t*(2*d^2-1)/9 := by
  let Z := (1/4-t/9)*t/(2*(t-1))
  have tpos : 0<t := by linarith
  have dpos : 0 < 2*(t-1) := by linarith
  have zpos : 0 < Z := div_pos (mul_pos (by linarith) tpos) dpos
  have eq : Z*(2*(t-1))=(1/4-t/9)*t := (div_mul_cancel₀ _ dpos.ne')
  have lowPoly : 9/4 ≤ 2*t^2-t := by nlinarith [mul_nonneg (show 0 ≤ t-3/2 by linarith) (show 0 ≤ t+1 by linarith)]
  have hiPoly : 1/2 ≤ t^2/9+t/4 := by nlinarith [mul_nonneg (show 0 ≤ t-3/2 by linarith) (show 0 ≤ t+3/2 by linarith)]
  have zHi : Z ≤ 1/4 := (div_le_iff₀ dpos).2 (by nlinarith)
  have zHi' : Z ≤ t^2/9 := (div_le_iff₀ dpos).2 (by nlinarith [mul_nonneg tpos.le (sub_nonneg.mpr lowPoly)])
  let z := Real.sqrt Z
  have zz : z^2=Z := Real.sq_sqrt zpos.le
  have zp : 0 ≤ z := Real.sqrt_nonneg _
  have zc : 2*z ≤ 1 := by nlinarith
  have zd : 3*z/t ≤ 1 := (div_le_iff₀ tpos).2 (by nlinarith [sq_nonneg (3*z-t), mul_self_nonneg (3*z+t)])
  refine ⟨2*z,3*z/t,by positivity,zc,by positivity,zd,?_,?_⟩
  · field_simp
  · have raw : (2*z^2-1/4+t/9)*t=2*z^2 := by
      rw [zz]
      nlinarith only [eq]
    have split := (eq_div_iff tpos.ne').2 raw
    calc
      (2*(2*z)^2-1)/4 = 2*z^2-1/4 := by ring
      _ = 2*z^2/t-t/9 := by linarith only [split]
      _ = t*(2*(3*z/t)^2-1)/9 := by field_simp; ring

private theorem two_prime_collision : ∃ θ φ : ℝ, ∀ n : ℕ, 1≤n → n≤2 →
    Real.log 2 * (1/2 : ℝ)^n * Real.cos ((n:ℝ)*θ) =
    Real.log 3 * (1/3 : ℝ)^n * Real.cos ((n:ℝ)*φ) := by
  let b := Real.log 2
  have bp : 0<b := Real.log_pos (by norm_num)
  let t := Real.log 3/b
  have h8 : Real.log ((2:ℝ)^3)<Real.log ((3:ℝ)^2) := Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 3<Real.log ((2:ℝ)^2) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at h8
  rw [Real.log_pow] at h4
  have lo : 3/2<t := (lt_div_iff₀ bp).2 (by dsimp [b]; norm_num at h8 ⊢; linarith)
  have hi : t<2 := (div_lt_iff₀ bp).2 (by simpa [b] using h4)
  obtain ⟨c,d,cl,ch,dl,dh,h1,h2⟩ := angles_ratio lo hi
  have bt : Real.log 3 = b*t := by dsimp [t]; field_simp
  refine ⟨Real.arccos c,Real.arccos d,?_⟩
  intro n low high
  have cc := Real.cos_arccos (by linarith : -1 ≤ c) ch
  have dd := Real.cos_arccos (by linarith : -1 ≤ d) dh
  interval_cases n <;> norm_num [Real.cos_two_mul,cc,dd,bt] <;> change b*_ * _ = _ <;> nlinarith

/-- A prime resonance with its positive integer numerator exponent and installation angle.
The common harmonic spacing is known and suppressed. -/
structure Resonance where
  prime : ℕ
  isPrime : prime.Prime
  exponent : ℕ
  positive : 0 < exponent
  phase : ℝ

def gain (s : Resonance) : ℝ := Real.log s.prime
def radiusSq (s : Resonance) : ℝ := 1/(s.prime : ℝ)^s.exponent
def radius (s : Resonance) : ℝ := Real.sqrt (radiusSq s)
def projection (offset : ℝ) (s : Resonance) : ℝ := radius s * Real.cos (s.phase - offset)
def primeRead (offset : ℝ) (s : Resonance) (n : ℕ) : ℝ :=
  gain s * radius s ^ n * Real.cos ((n : ℝ)*(s.phase-offset))

private theorem radiusSq_pos (s : Resonance) : 0 < radiusSq s := by
  have pos : 0 < (s.prime : ℝ) := by exact_mod_cast s.isPrime.pos
  unfold radiusSq
  positivity

private theorem radius_square (s : Resonance) : (radius s)^2 = radiusSq s :=
  Real.sq_sqrt (radiusSq_pos s).le

private theorem gain_pos (s : Resonance) : 0 < gain s :=
  Real.log_pos (by exact_mod_cast s.isPrime.one_lt)

private theorem feasible (a : ℝ) (s : Resonance) : Admissible (gain s) (projection a s) (radiusSq s) := by
  refine ⟨gain_pos s,radiusSq_pos s,?_⟩
  have h := Real.sin_sq_add_cos_sq (s.phase-a)
  have hcos : Real.cos (s.phase-a)^2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin (s.phase-a))]
  unfold projection
  rw [mul_pow,radius_square]
  calc
    _ ≤ radiusSq s*1 := mul_le_mul_of_nonneg_left hcos (radiusSq_pos s).le
    _ = _ := mul_one _

private theorem first_three (a : ℝ) (s : Resonance) :
    ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      primeRead a s n = m (gain s) (projection a s) (radiusSq s) n := by
  intro n low hi
  interval_cases n <;> simp [primeRead,projection,m,u,Real.cos_two_mul,Real.cos_three_mul,← radius_square] <;> ring

/-- The integer prime and exponent and the observed cosine of the relative phase. -/
def identified (offset : ℝ) (s : Resonance) : ℕ × ℕ × ℝ :=
  (s.prime,s.exponent,Real.cos (s.phase-offset))

private theorem identifying
    (generic : ∀ {B x R C y S : ℝ}, Admissible B x R → Admissible C y S →
      m B x R 1 = m C y S 1 → m B x R 2 = m C y S 2 →
      m B x R 3 = m C y S 3 → m B x R 1 ≠ 0 → B=C ∧ x=y ∧ R=S)
    (arithmetic : ∀ {p q A B : ℕ}, p.Prime → q.Prime → 0<A → 0<B →
      Real.log (p:ℝ)/(p:ℝ)^A = Real.log (q:ℝ)/(q:ℝ)^B → p=q ∧ A=B)
    (a : ℝ) (s t : Resonance) :
    (∀ n : ℕ, 1≤n → n≤3 → primeRead a s n=primeRead a t n) ↔ identified a s=identified a t := by
  constructor
  · intro obs
    have alg (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 3) :
        m (gain s) (projection a s) (radiusSq s) n = m (gain t) (projection a t) (radiusSq t) n :=
      (first_three a s n lo hi).symm.trans ((obs n lo hi).trans (first_three a t n lo hi))
    have first := alg 1 (by norm_num) (by norm_num)
    have second := alg 2 (by norm_num) (by norm_num)
    have third := alg 3 (by norm_num) (by norm_num)
    have weight : gain s * radiusSq s = gain t * radiusSq t := by
      by_cases zero : m (gain s) (projection a s) (radiusSq s) 1 = 0
      · have zeroT := first.symm.trans zero
        change gain s * projection a s = 0 at zero
        change gain t * projection a t = 0 at zeroT
        have xs := (mul_eq_zero.mp zero).resolve_left (gain_pos s).ne'
        have xt := (mul_eq_zero.mp zeroT).resolve_left (gain_pos t).ne'
        simpa [m,u,xs,xt] using second
      · obtain ⟨hB,_,hR⟩ := generic (feasible a s) (feasible a t) first second third zero
        rw [hB,hR]
    have ratio : Real.log (s.prime:ℝ)/(s.prime:ℝ)^s.exponent =
        Real.log (t.prime:ℝ)/(t.prime:ℝ)^t.exponent := by
      simpa [gain,radiusSq,div_eq_mul_inv] using weight
    obtain ⟨hp,hA⟩ := arithmetic s.isPrime t.isPrime s.positive t.positive ratio
    have gg : gain s = gain t := by simp [gain,hp]
    have rr : radius s = radius t := by simp [radius,radiusSq,hp,hA]
    have gp : gain t ≠ 0 := (gain_pos t).ne'
    have rp : radius t ≠ 0 := (Real.sqrt_pos.2 (radiusSq_pos t)).ne'
    change gain s * (radius s * Real.cos (s.phase-a)) = gain t * (radius t * Real.cos (t.phase-a)) at first
    rw [gg,rr] at first
    exact Prod.ext hp (Prod.ext hA (mul_left_cancel₀ rp (mul_left_cancel₀ gp first)))
  · intro names n lo hi
    obtain ⟨hp,hA,hc⟩ : s.prime = t.prime ∧ s.exponent = t.exponent ∧
      Real.cos (s.phase-a) = Real.cos (t.phase-a) := by simpa [identified] using names
    rw [first_three a s n lo hi,first_three a t n lo hi]
    simp [gain,projection,radius,radiusSq,hp,hA,hc]

private def atTwo (a : ℝ) : Resonance := ⟨2,by decide,2,by decide,a⟩
private def atThree (a : ℝ) : Resonance := ⟨3,by decide,2,by decide,a⟩

private theorem collide
    (collision : ∃ θ φ : ℝ, ∀ n : ℕ, 1 ≤ n → n ≤ 2 →
      Real.log 2 * (1/2 : ℝ)^n * Real.cos ((n:ℝ)*θ) =
      Real.log 3 * (1/3 : ℝ)^n * Real.cos ((n:ℝ)*φ)) (a : ℝ) :
    ∃ s t : Resonance, s.prime=2 ∧ t.prime=3 ∧ s.exponent=2 ∧ t.exponent=2 ∧
      ∀ n : ℕ, 1≤n → n≤2 → primeRead a s n=primeRead a t n := by
  obtain ⟨θ,φ,h⟩ := collision
  refine ⟨atTwo (θ+a),atThree (φ+a),rfl,rfl,rfl,rfl,?_⟩
  intro n lo hi
  have r2 : radius (atTwo (θ+a)) = 1/2 := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ)<1/2)).2
    norm_num [atTwo,radiusSq]
  have r3 : radius (atThree (φ+a)) = 1/3 := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ)<1/3)).2
    norm_num [atThree,radiusSq]
  unfold primeRead
  rw [r2,r3]
  simpa [atTwo,atThree,gain] using h n lo hi

/-- Identifiability from the first three orders at a common installation offset,
together with a two-order collision inside the positive prime resonance family. -/
def primeLaw (a : ℝ) (observe : Resonance → ℕ → ℝ) : Prop :=
  (∀ s t : Resonance, (∀ n : ℕ, 1≤n → n≤3 → observe s n=observe t n) ↔ identified a s=identified a t) ∧
  ∃ s t : Resonance, s.prime=2 ∧ t.prime=3 ∧ s.exponent=2 ∧ t.exponent=2 ∧
    ∀ n : ℕ, 1≤n → n≤2 → observe s n=observe t n

/-- Three unnormalized folded cosine readings recover the resonant prime, integer
exponent and projected phase at every installation angle. Two orders can agree for different primes. -/
theorem prime_triple_harmonic_identification (offset : ℝ) : primeLaw offset (primeRead offset) := by
  exact ⟨identifying (@triple_nonzero) (@prime_log_over_power_injective) offset,collide two_prime_collision offset⟩

end D5.S3.Observer.Conditioning.PrimeTripleHarmonicIdentification

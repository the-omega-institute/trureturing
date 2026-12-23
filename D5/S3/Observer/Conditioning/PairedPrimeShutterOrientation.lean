/- GID: D5/S3/Observer/Conditioning/PairedPrimeShutterOrientation
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/PairedPrimeShutterOrientation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two physical folded shutter origins recover signed prime direction for every spacing precisely when their separation in turns is irrational. -/
import D5.S3.Observer.Conditioning.PrimitivePrimeHarmonicSpacing
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.PairedPrimeShutterOrientation
open D5.S3.Observer.Conditioning.PrimeTripleHarmonicIdentification
open D5.S3.Observer.Conditioning.PrimitivePrimeHarmonicSpacing (Install)


noncomputable def pairRead (d t L : ℝ) : ℝ × ℝ :=
  (L * Real.cos t, L * Real.cos (t - d))

private theorem pair_identify {d t u L M : ℝ} (hd : Real.sin d ≠ 0) (hl : 0 < L) (hm : 0 < M)
    (he : pairRead d t L = pairRead d u M) :
    L = M ∧ Real.cos t = Real.cos u ∧ Real.sin t = Real.sin u := by
  have hcos : L * Real.cos t = M * Real.cos u := congrArg Prod.fst he
  have hsecond : L * Real.cos (t - d) = M * Real.cos (u - d) := congrArg Prod.snd he
  have hsin : L * Real.sin t = M * Real.sin u := by
    rw [Real.cos_sub, Real.cos_sub] at hsecond
    apply mul_right_cancel₀ hd
    linear_combination hsecond - Real.cos d * hcos
  have norm_sq (a x : ℝ) : (a * Real.cos x) ^ 2 + (a * Real.sin x) ^ 2 = a ^ 2 := by
    calc
      (a * Real.cos x) ^ 2 + (a * Real.sin x) ^ 2 =
          a ^ 2 * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
      _ = a ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hsq : L ^ 2 = M ^ 2 := by
    rw [← norm_sq L t, ← norm_sq M u, hcos, hsin]
  have hfactor : (L - M) * (L + M) = 0 := by nlinarith [hsq]
  have hLM : L = M := by
    rcases mul_eq_zero.mp hfactor with h | h <;> linarith
  subst M
  exact ⟨rfl, mul_left_cancel₀ (ne_of_gt hl) hcos, mul_left_cancel₀ (ne_of_gt hl) hsin⟩

private theorem pair_nonzero {d t L : ℝ} (hd : Real.sin d ≠ 0) (hl : L ≠ 0) :
    pairRead d t L ≠ (0, 0) := by
  intro he
  have hcos : L * Real.cos t = 0 := congrArg Prod.fst he
  have hsecond : L * Real.cos (t - d) = 0 := congrArg Prod.snd he
  have hsin : L * Real.sin t = 0 := by
    rw [Real.cos_sub] at hsecond
    apply mul_right_cancel₀ hd
    linear_combination hsecond - Real.cos d * hcos
  have hc : Real.cos t = 0 := (mul_eq_zero.mp hcos).resolve_left hl
  have hs : Real.sin t = 0 := (mul_eq_zero.mp hsin).resolve_left hl
  simpa [hc, hs] using Real.sin_sq_add_cos_sq t

noncomputable def shift (Δ : ℝ) (q : ℕ) : ℝ := 2 * Real.pi * (q : ℝ) * Δ

private theorem irrational_shift {Δ : ℝ} (h : Irrational Δ) {q : ℕ} (hq : 0 < q) :
    Real.sin (shift Δ q) ≠ 0 := by
  intro hsin
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
  have hirr : Irrational (2 * ((q : ℝ) * Δ)) :=
    (h.natCast_mul hq.ne').natCast_mul (m := 2) (by decide)
  apply hirr.ne_int m
  apply mul_right_cancel₀ Real.pi_ne_zero
  calc
    (2 * ((q : ℝ) * Δ)) * Real.pi = shift Δ q := by
      unfold shift
      ring
    _ = (m : ℝ) * Real.pi := hm.symm

private theorem rational_shift {Δ : ℝ} (h : ¬ Irrational Δ) :
    ∃ q : ℕ, 0 < q ∧ ∃ m : ℤ, shift Δ q = 2 * (m : ℝ) * Real.pi := by
  obtain ⟨r, rfl⟩ := exists_rat_of_not_irrational h
  refine ⟨r.den, r.den_pos, r.num, ?_⟩
  have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have hnum : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
    rw [Rat.cast_def, mul_comm, div_mul_cancel₀ _ hden]
  calc
    shift (r : ℝ) r.den = 2 * ((r.den : ℝ) * (r : ℝ)) * Real.pi := by
      unfold shift
      ring
    _ = 2 * (r.num : ℝ) * Real.pi := by rw [hnum]

private theorem periodic_mirror {d : ℝ} {m : ℤ} (h : d = 2 * (m : ℝ) * Real.pi)
    (n : ℕ) (t : ℝ) : Real.cos ((n : ℝ) * (-t - d)) = Real.cos ((n : ℝ) * (t - d)) := by
  have hperiod : (n : ℝ) * d = ↑((n : ℤ) * m) * (2 * Real.pi) := by
    rw [h, Int.cast_mul, Int.cast_natCast]
    ring
  simp only [mul_sub, hperiod, Real.cos_sub_int_mul_two_pi, mul_neg, Real.cos_neg]

def useSecond (d : ℝ) (a b : ℝ) : Prop :=
  a < 0 ∧ b = a * Real.cos (2 * d)

private theorem choice_iff {d t L : ℝ} (hd : Real.sin (2 * d) ≠ 0) (hl : 0 < L) :
    useSecond d (L * Real.cos (2 * t)) (L * Real.cos (2 * t - 2 * d)) ↔ Real.cos t = 0 := by
  unfold useSecond
  constructor
  · rintro ⟨hneg, heq⟩
    rw [Real.cos_sub] at heq
    have hprod : (L * Real.sin (2 * d)) * Real.sin (2 * t) = 0 := by
      linear_combination heq
    have hsin := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hl.ne' hd)
    rw [Real.sin_two_mul] at hsin
    rcases mul_eq_zero.mp hsin with h | hcos
    · have hsin_zero := (mul_eq_zero.mp h).resolve_left (by norm_num)
      have hcos_sq : Real.cos t ^ 2 = 1 := by
        simpa [hsin_zero] using Real.sin_sq_add_cos_sq t
      rw [Real.cos_two_mul, hcos_sq] at hneg
      norm_num at hneg
      linarith
    · exact hcos
  · intro hcos
    have hsin : Real.sin (2 * t) = 0 := by simp [Real.sin_two_mul, hcos]
    have hcos_double : Real.cos (2 * t) = -1 := by norm_num [Real.cos_two_mul, hcos]
    constructor
    · simp [hcos_double, hl]
    · rw [Real.cos_sub, hsin, zero_mul, add_zero, mul_assoc]

open scoped Classical in
private theorem direction_identify {d t u : ℝ} (hd : Real.sin d ≠ 0)
    (hc : Real.cos (2 * t) = Real.cos (2 * u)) (hs : Real.sin (2 * t) = Real.sin (2 * u))
    (hp : (if Real.cos t = 0 then Real.cos (t - d) else Real.cos t) =
      (if Real.cos u = 0 then Real.cos (u - d) else Real.cos u)) :
    Real.cos t = Real.cos u ∧ Real.sin t = Real.sin u := by
  simp only [Real.cos_two_mul] at hc
  have hcos_sq : Real.cos t ^ 2 = Real.cos u ^ 2 := by linarith only [hc]
  have hzero : Real.cos t = 0 ↔ Real.cos u = 0 := by
    calc
      Real.cos t = 0 ↔ Real.cos t ^ 2 = 0 := by simp
      _ ↔ Real.cos u ^ 2 = 0 := by rw [hcos_sq]
      _ ↔ Real.cos u = 0 := by simp
  by_cases ht : Real.cos t = 0
  · have hu := hzero.mp ht
    refine ⟨ht.trans hu.symm, mul_right_cancel₀ hd ?_⟩
    simpa [ht, hu, Real.cos_sub] using hp
  · have hu := mt hzero.mpr ht
    have hcos : Real.cos t = Real.cos u := by simpa [ht, hu] using hp
    simp only [Real.sin_two_mul, ← hcos] at hs
    exact ⟨hcos, mul_left_cancel₀ (by norm_num) (mul_right_cancel₀ ht hs)⟩

private theorem gpos (s : Resonance) : 0 < gain s :=
  Real.log_pos (by exact_mod_cast s.isPrime.one_lt)

private theorem rpos (s : Resonance) : 0 < radius s := by
  have h : 0 < (s.prime : ℝ) := by exact_mod_cast s.isPrime.pos
  unfold radius radiusSq
  positivity

def mass (s : Resonance) : ℝ := gain s * radius s ^ 2

private def axial (s : Resonance) : Resonance := { s with phase := Real.pi/2 }

private theorem mass_identifies {s t : Resonance} (h : mass s = mass t) :
    s.prime=t.prime ∧ s.exponent=t.exponent := by
  have equal : ∀ n : ℕ, 1 ≤ n → n ≤ 3 → primeRead 0 (axial s) n = primeRead 0 (axial t) n := by
    intro n low hi
    interval_cases n
    · simp [primeRead,axial]
    · simpa [primeRead,axial,Real.cos_two_mul,mass,gain,radius,radiusSq] using congrArg Neg.neg h
    · simp [primeRead,axial,Real.cos_three_mul]
  have names := ((prime_triple_harmonic_identification 0).1 (axial s) (axial t)).mp equal
  exact ⟨congrArg Prod.fst names, congrArg (fun x => x.2.1) names⟩

/-- Joint signed coefficient at harmonic n of the active spacing. -/
def aligned (Δ : ℝ) (s : Install) (n : ℕ) : ℝ × ℝ :=
  pairRead (n*shift Δ s.spacing) (n*s.signal.phase) (gain s.signal * radius s.signal ^ n)

/-- At absolute index j the pair vanishes outside the multiples of the spacing. -/
def coefficient (Δ : ℝ) (s : Install) (j : ℕ) : ℝ × ℝ :=
  if s.spacing ∣ j then aligned Δ s (j/s.spacing) else (0,0)

abbrev Report := ℕ × (ℝ × ℝ) × ℝ

/-- The first nonzero index in the irrational case, the two doubled-order readings,
and one fundamental reading chosen using just that doubled-order data. -/
def read (Δ : ℝ) (s : Install) : Report := by
  classical
  let z := aligned Δ s 2
  let w := aligned Δ s 1
  exact (s.spacing,z,if useSecond (shift Δ s.spacing) z.1 z.2 then w.2 else w.1)

def key (s : Install) : ℕ × ℕ × ℕ × ℝ × ℝ :=
  (s.spacing,s.signal.prime,s.signal.exponent,Real.cos s.signal.phase,Real.sin s.signal.phase)

private theorem first_hit {Δ : ℝ} (h : Irrational Δ) (s : Install)
    (irr : ∀ {v : ℝ}, Irrational v → ∀ {n : ℕ}, 0<n → Real.sin (shift v n) ≠ 0)
    (nz : ∀ {d t L : ℝ}, Real.sin d ≠ 0 → L ≠ 0 → pairRead d t L ≠ (0,0)) :
    coefficient Δ s s.spacing ≠ (0,0) ∧
    ∀ j : ℕ, 0 < j → j < s.spacing → coefficient Δ s j = (0,0) := by
  constructor
  · simpa [coefficient,aligned,Nat.div_self s.positive] using
      nz (t:=s.signal.phase) (irr h s.positive) (mul_ne_zero (gpos s.signal).ne' (rpos s.signal).ne')
  · intro j hj small
    have nodiv : ¬s.spacing ∣ j := fun dv => (not_le_of_gt small) (Nat.le_of_dvd hj dv)
    simp [coefficient,nodiv]

private theorem second_shift {Δ : ℝ} (h : Irrational Δ) (s : Install)
    (irr : ∀ {v : ℝ}, Irrational v → ∀ {n : ℕ}, 0<n → Real.sin (shift v n) ≠ 0) :
    Real.sin (2*shift Δ s.spacing) ≠ 0 := by
  have p : 0<2*s.spacing := Nat.mul_pos (by decide) s.positive
  have eq : shift Δ (2*s.spacing) = 2*shift Δ s.spacing := by unfold shift; push_cast; ring
  simpa only [eq] using irr h p

private theorem selected_formula {Δ : ℝ} (s : Install)
    (hd : Real.sin (2*shift Δ s.spacing) ≠ 0)
    (ci : ∀ {d t L : ℝ}, Real.sin (2*d) ≠ 0 → 0<L →
      (useSecond d (L*Real.cos (2*t)) (L*Real.cos (2*t-2*d)) ↔ Real.cos t=0)) :
    (read Δ s).2.2 = gain s.signal * radius s.signal *
      (if Real.cos s.signal.phase=0 then Real.cos (s.signal.phase-shift Δ s.spacing)
       else Real.cos s.signal.phase) := by
  classical
  have pm : 0 < mass s.signal := mul_pos (gpos _) (pow_pos (rpos _) _)
  have choose := ci (t:=s.signal.phase) hd pm
  simp only [read,aligned,pairRead,Nat.cast_ofNat,Nat.cast_one,one_mul,pow_one]
  change (if useSecond _ (mass _ * _) (mass _ * _) then _ else _) = _
  rw [choose]
  split <;> rfl

private theorem report_implies {Δ : ℝ} {s t : Install}
    (d1 : Real.sin (shift Δ s.spacing) ≠ 0)
    (d2 : Real.sin (2*shift Δ s.spacing) ≠ 0)
    (pairEq : ∀ {d x y L M : ℝ}, Real.sin d ≠ 0 → 0<L → 0<M →
      pairRead d x L = pairRead d y M →
      L=M ∧ Real.cos x=Real.cos y ∧ Real.sin x=Real.sin y)
    (ci : ∀ {d x L : ℝ}, Real.sin (2*d) ≠ 0 → 0<L →
      (useSecond d (L*Real.cos (2*x)) (L*Real.cos (2*x-2*d)) ↔ Real.cos x=0))
    (du : ∀ {d x y : ℝ}, Real.sin d ≠ 0 →
      Real.cos (2*x)=Real.cos (2*y) → Real.sin (2*x)=Real.sin (2*y) →
      (if Real.cos x=0 then Real.cos (x-d) else Real.cos x)=
      (if Real.cos y=0 then Real.cos (y-d) else Real.cos y) →
      Real.cos x=Real.cos y ∧ Real.sin x=Real.sin y)
    (hr : read Δ s=read Δ t) : key s=key t := by
  have q : s.spacing=t.spacing := congrArg Prod.fst hr
  have zz := congrArg (fun x : Report => x.2.1) hr
  change pairRead (2*shift Δ s.spacing) (2*s.signal.phase) (mass s.signal)=
      pairRead (2*shift Δ t.spacing) (2*t.signal.phase) (mass t.signal) at zz
  rw [←q] at zz
  obtain ⟨ma,dc,ds⟩ := pairEq d2 (mul_pos (gpos _) (pow_pos (rpos _) _))
    (mul_pos (gpos _) (pow_pos (rpos _) _)) zz
  obtain ⟨p,e⟩ := mass_identifies ma
  have gr : gain s.signal*radius s.signal = gain t.signal*radius t.signal := by
    simp [gain,radius,radiusSq,p,e]
  have hh := congrArg (fun x : Report => x.2.2) hr
  have d2t : Real.sin (2*shift Δ t.spacing) ≠ 0 := q ▸ d2
  rw [selected_formula s d2 ci,selected_formula t d2t ci,←q,gr] at hh
  have hdir := du d1 dc ds (mul_left_cancel₀ (mul_ne_zero (gpos _).ne' (rpos _).ne') hh)
  exact Prod.ext q (Prod.ext p (Prod.ext e (Prod.ext hdir.1 hdir.2)))

private theorem key_implies {Δ : ℝ} {s t : Install} (h : key s=key t) : read Δ s=read Δ t := by
  classical
  obtain ⟨q,p,e,c,v⟩ : s.spacing=t.spacing ∧ s.signal.prime=t.signal.prime ∧
      s.signal.exponent=t.signal.exponent ∧ Real.cos s.signal.phase=Real.cos t.signal.phase ∧
      Real.sin s.signal.phase=Real.sin t.signal.phase := by simpa [key] using h
  simp [read,aligned,pairRead,gain,radius,radiusSq,q,p,e,Real.cos_sub,Real.cos_two_mul,
    Real.sin_two_mul,c,v]

private def fixture (q : ℕ) (hq : 0 < q) (θ : ℝ) : Install :=
  ⟨⟨2,by decide,1,by decide,θ⟩,q,hq,by simp⟩

private theorem mirror_collision {Δ : ℝ} (h : ¬Irrational Δ)
    (rat : ∀ {v : ℝ}, ¬Irrational v → ∃ q : ℕ, 0<q ∧ ∃ m : ℤ, shift v q=2*(m:ℝ)*Real.pi)
    (mirror : ∀ {d : ℝ} {m : ℤ}, d=2*(m:ℝ)*Real.pi → ∀ (n : ℕ) (x : ℝ),
      Real.cos ((n:ℝ)*(-x-d))=Real.cos ((n:ℝ)*(x-d))) :
    ∃ s t : Install, key s ≠ key t ∧ ∀ j : ℕ, coefficient Δ s j=coefficient Δ t j := by
  obtain ⟨q,hq,m,hd⟩ := rat h
  let θ := Real.pi/2
  refine ⟨fixture q hq θ,fixture q hq (-θ),?_,?_⟩
  · intro heq
    have hs := congrArg (fun x : ℕ × ℕ × ℕ × ℝ × ℝ => x.2.2.2.2) heq
    change Real.sin (Real.pi/2)=Real.sin (-(Real.pi/2)) at hs
    norm_num at hs
  · intro j
    by_cases divides : q ∣ j
    · have eqn := (mirror hd (j/q) θ).symm
      simp only [mul_sub] at eqn
      simp only [coefficient,fixture,divides,ite_true,aligned,pairRead,gain,radius,radiusSq]
      rw [eqn]
      simp
    · simp [coefficient,fixture,divides]

/-- The irrational branch certifies the first hit and exactly which signed data the
adaptive report retains. The rational branch gives a collision of the complete paired spectra. -/
def orientationLaw (Δ : ℝ) (observe : Install → Report) : Prop :=
  (Irrational Δ →
    (∀ s : Install, 0 < (observe s).1 ∧ coefficient Δ s (observe s).1 ≠ (0,0) ∧
      ∀ j : ℕ, 0 < j → j < (observe s).1 → coefficient Δ s j = (0,0)) ∧
    (∀ s t : Install, observe s=observe t ↔ key s=key t) ∧
    (∀ s : Install, let k := (observe s).1
      let z := (observe s).2.1
      let w := coefficient Δ s k
      z = coefficient Δ s (2*k) ∧
        (useSecond (shift Δ k) z.1 z.2 → (observe s).2.2 = w.2) ∧
        (¬useSecond (shift Δ k) z.1 z.2 → (observe s).2.2 = w.1))) ∧
  (¬Irrational Δ → ∃ s t : Install, key s ≠ key t ∧
    ∀ j : ℕ, coefficient Δ s j = coefficient Δ t j)

/-- Two shutter origins separated by an irrational number of turns detect every primitive
spacing at the fundamental and recover the two signed phase coordinates. Rationally separated
origins admit two distinct phase directions with every paired coefficient identical. -/
theorem paired_prime_shutter_orientation (Δ : ℝ) : orientationLaw Δ (read Δ) := by
  constructor
  · intro ir
    constructor
    · intro s
      exact ⟨s.positive,first_hit ir s (@irrational_shift) (@pair_nonzero)⟩
    · constructor
      · intro s t
        exact ⟨report_implies (irrational_shift ir s.positive)
        (second_shift ir s (@irrational_shift)) (@pair_identify) (@choice_iff) (@direction_identify),
          key_implies⟩
      · intro s
        classical
        have first : coefficient Δ s s.spacing = aligned Δ s 1 := by
          simp [coefficient, Nat.div_self s.positive]
        have second : coefficient Δ s (2*s.spacing) = aligned Δ s 2 := by
          simp [coefficient, Nat.mul_div_cancel _ s.positive]
        simp only [read, first, second]
        exact ⟨True.intro, fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · intro rat
    exact mirror_collision rat (@rational_shift) (@periodic_mirror)

end D5.S3.Observer.Conditioning.PairedPrimeShutterOrientation

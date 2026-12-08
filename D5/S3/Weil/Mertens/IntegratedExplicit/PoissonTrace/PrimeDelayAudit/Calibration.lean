/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Calibration
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Calibration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual width-one clock gives an invertible triangular system through calibrated slope jumps. -/

import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Coefficients
import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonPrimePowers
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Analysis.Calculus.Deriv.Comp
import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Real

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

/-- At a positive multiple of a prime's log divided by the reference lag,
a prime-power corner occurs exactly at an integer multiple of that lag. -/
theorem prime_power_corner_iff {p j k : ℕ} (hp : p.Prime) (j0 : 0 < j) (k0 : 0 < k) :
    (∃ n : ℕ, IsPrimePow n ∧ (k:ℝ)*(log p/j) = log n) ↔ j ∣ k := by
  have pj : (0:ℝ) < j := by exact_mod_cast j0
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  constructor
  · rintro ⟨n,hn,corner⟩
    have nn : (0:ℝ) < n := by exact_mod_cast hn.pos
    have e : (k:ℝ)*log p = (j:ℝ)*log n := by field_simp [pj.ne'] at corner ⊢; linarith
    have h := congrArg Real.exp e
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log pp, Real.exp_log nn] at h
    exact Nat.exponent_dvd_of_prime_pow_eq_pow hp (by exact_mod_cast h)
  · rintro ⟨m,rfl⟩
    have m0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at k0)
    refine ⟨p^m, (isPrimePow_nat_iff _).2 ⟨p,m,hp,m0,rfl⟩, ?_⟩
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_pow]
    field_simp

theorem prime_power_corner_position {p j m : ℕ} (j0 : 0 < j) :
    ((j*m:ℕ):ℝ)*(log p/j) = log ((p^m:ℕ):ℝ) := by
  have jp : (0:ℝ) < j := by exact_mod_cast j0
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_pow]
  field_simp

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

open Set Finset

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

/-- A right-minus-left derivative jump, with both one-sided derivatives present. -/
def HasJump (f : ℝ → ℝ) (s jump : ℝ) : Prop :=
  ∃ l r : ℝ, HasDerivWithinAt f l (Iic s) s ∧
    HasDerivWithinAt f r (Ici s) s ∧ r-l = jump

theorem HasJump.differentiable {f : ℝ → ℝ} {s : ℝ} (d : DifferentiableAt ℝ f s) :
    HasJump f s 0 :=
  ⟨deriv f s, deriv f s, d.hasDerivAt.hasDerivWithinAt,
    d.hasDerivAt.hasDerivWithinAt, sub_self _⟩

theorem HasJump.value {f : ℝ → ℝ} {s j : ℝ} (h : HasJump f s j) :
    derivWithin f (Ici s) s - derivWithin f (Iic s) s = j := by
  obtain ⟨l,r,hl,hr,e⟩ := h
  rw [hl.derivWithin (uniqueDiffWithinAt_Iic _), hr.derivWithin (uniqueDiffWithinAt_Ici _), e]

theorem HasJump.add {f g : ℝ → ℝ} {s a b : ℝ} (hf : HasJump f s a) (hg : HasJump g s b) :
    HasJump (fun t => f t + g t) s (a+b) := by
  obtain ⟨fl,fr,hfl,hfr,ha⟩ := hf
  obtain ⟨gl,gr,hgl,hgr,hb⟩ := hg
  exact ⟨fl+gl,fr+gr,hfl.add hgl,hfr.add hgr,by rw [← ha, ← hb]; ring⟩

theorem HasJump.const_mul {f : ℝ → ℝ} {s j : ℝ} (h : HasJump f s j) (a : ℝ) :
    HasJump (fun t => a * f t) s (a*j) := by
  obtain ⟨l,r,hl,hr,e⟩ := h
  refine ⟨a*l,a*r,hl.const_mul a,hr.const_mul a,?_⟩
  rw [← e, mul_sub]

theorem HasJump.rescale {f : ℝ → ℝ} {a s j : ℝ} (a0 : 0 ≤ a) (h : HasJump f (a*s) j) :
    HasJump (fun t => f (a*t)) s (a*j) := by
  obtain ⟨l,r,hl,hr,e⟩ := h
  have g : HasDerivAt (fun t : ℝ => a*t) a s := by simpa using (hasDerivAt_id s).const_mul a
  have left : MapsTo (fun t => a*t) (Iic s) (Iic (a*s)) :=
    fun _ h => mul_le_mul_of_nonneg_left h a0
  have right : MapsTo (fun t => a*t) (Ici s) (Ici (a*s)) :=
    fun _ h => mul_le_mul_of_nonneg_left h a0
  refine ⟨l*a,r*a,hl.comp s g.hasDerivWithinAt left,
    hr.comp s g.hasDerivWithinAt right,?_⟩
  rw [← e]
  ring

theorem HasJump.smooth_measurement {f gain background : ℝ → ℝ} {s j : ℝ}
    (hf : HasJump f s j) (hg : DifferentiableAt ℝ gain s)
    (hb : DifferentiableAt ℝ background s) :
    HasJump (fun t => gain t * f t + background t) s (gain s*j) := by
  obtain ⟨l,r,hl,hr,e⟩ := hf
  have mul : HasJump (fun t => gain t * f t) s (gain s*j) := by
    refine ⟨_,_,hg.hasDerivAt.hasDerivWithinAt.mul hl,hg.hasDerivAt.hasDerivWithinAt.mul hr,?_⟩
    rw [← e]
    ring
  simpa using mul.add (HasJump.differentiable hb)

theorem HasJump.sum {I : Type*} (indices : Finset I) {f : I → ℝ → ℝ} {jump : I → ℝ}
    {s : ℝ} (h : ∀ i ∈ indices, HasJump (f i) s (jump i)) :
    HasJump (fun t => ∑ i ∈ indices, f i t) s (∑ i ∈ indices, jump i) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    simpa using HasJump.differentiable (f := fun _ : ℝ => 0) (differentiableAt_const (c := 0))
  | @insert i is absent ih =>
    simp only [sum_insert absent]
    exact (h i (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

open Real Set Finset
open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace
open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods
open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth
open scoped ArithmeticFunction

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

private theorem width_one_mass_pos : 0 < actualTrace 1 0 := by
  have e : actualTrace 1 0 = ∑' i, actualWeight 1 i := by
    simp only [actualTrace, actualWeight, actualFrequency, mul_zero, Real.cos_zero, mul_one]
  rw [e]
  exact (actualWeight_pos zero_lt_one 0).trans_le
    ((actualWeight_summable zero_lt_one).le_tsum 0 (fun i _ => (actualWeight_pos zero_lt_one i).le))

private theorem actual_trace_corner {p : ℕ} (hp : IsPrimePow p) :
    HasJump (actualTrace 1) (log p) (Λ p / sqrt p) := by
  obtain ⟨hl,hr,h⟩ := (ActualPoissonPrimePowers.classify zero_lt_one).2.2 hp
  exact ⟨_,_,hl.hasDerivWithinAt,hr.hasDerivWithinAt,h⟩

private noncomputable abbrev widthOne := WidthOneCalibration.clockVisibility

private theorem width_one_scale {f : ℝ → ℝ} {s jump : ℝ} (h : HasJump f s jump) :
    HasJump (fun t => f t / actualTrace 1 0) s (jump/actualTrace 1 0) := by
  simpa only [div_eq_mul_inv, mul_comm] using h.const_mul (actualTrace 1 0)⁻¹

noncomputable def referenceJump (p j : ℕ) : ℝ := (j:ℝ) * (log p / sqrt p) / actualTrace 1 0

theorem referenceJump_pos {p j : ℕ} (hp : p.Prime) (j0 : 0 < j) :
    0 < referenceJump p j := by
  have p1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have jR : (0:ℝ) < j := by exact_mod_cast j0
  exact div_pos (mul_pos jR (div_pos (Real.log_pos p1) (Real.sqrt_pos.mpr (lt_trans zero_lt_one p1)))) width_one_mass_pos

private theorem width_one_prime_corner {p j m : ℕ} (hp : p.Prime) (j0 : 0 < j)
    (m0 : 0 < m) :
    HasJump (fun t => widthOne (((j*m:ℕ):ℝ) * t)) (log p/j)
      (referenceJump p j * ((m:ℝ)*(1/sqrt p)^(m-1))) := by
  have prime_pow : IsPrimePow (p^m) := (isPrimePow_nat_iff _).2 ⟨p,m,hp,m0,rfl⟩
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have he := actual_trace_corner prime_pow
  have corner := prime_power_corner_position (p := p) (m := m) j0
  rw [← corner] at he
  have lift := width_one_scale (he.rescale (by positivity))
  have sqrt_power (n : ℕ) : sqrt ((p:ℝ)^n) = (sqrt p)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hp0.le _), ih, pow_succ]
  rw [ArithmeticFunction.vonMangoldt_apply_pow m0.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, sqrt_power] at lift
  change HasJump (fun t => actualTrace 1 (((j*m:ℕ):ℝ)*t) / actualTrace 1 0) _ _
  unfold referenceJump
  convert lift using 1
  have factor : (sqrt (p:ℝ))^m = sqrt p * (sqrt p)^(m-1) := by
    rw [← pow_succ', Nat.sub_add_cancel m0]
  rw [factor, Nat.cast_mul, one_div, inv_pow]
  have sqrt0 := (Real.sqrt_pos.mpr hp0).ne'
  have mass0 := width_one_mass_pos.ne'
  field_simp

private theorem width_one_off_corner {p j k : ℕ} (hp : p.Prime) (j0 : 0 < j)
    (k0 : 0 < k) (notmultiple : ¬ j ∣ k) :
    HasJump (fun t => widthOne ((k:ℝ) * t)) (log p/j) 0 := by
  have p1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have jr : (0:ℝ) < j := by exact_mod_cast j0
  have kr : (0:ℝ) < k := by exact_mod_cast k0
  have tpos : 0 < (k:ℝ)*(log p/j) := mul_pos kr (div_pos (Real.log_pos p1) jr)
  have differentiable := ((ActualPoissonPrimePowers.classify zero_lt_one).2.1 tpos).2
    (fun n hn eq => notmultiple ((prime_power_corner_iff hp j0 k0).1 ⟨n,hn,eq⟩))
  have h := (HasJump.differentiable differentiable).rescale kr.le
  simpa only [widthOne, WidthOneCalibration.clockVisibility, mul_zero, zero_div] using width_one_scale h

theorem width_one_lag_jump {p j k : ℕ} (hp : p.Prime) (j0 : 0 < j) (k0 : 0 < k) :
    HasJump (fun t => widthOne ((k:ℝ)*t)) (log p/j)
      (if j ∣ k then referenceJump p j * ((k/j:ℕ)*(1/sqrt p)^(k/j-1)) else 0) := by
  by_cases h : j ∣ k
  · rw [ite_eq_left h]
    obtain ⟨m,rfl⟩ := h
    have m0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at k0)
    rw [Nat.mul_div_cancel_left _ j0]
    exact width_one_prime_corner hp j0 m0
  · rw [ite_eq_right h]
    exact width_one_off_corner hp j0 k0 h

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

open Real Finset
open Set (Ici Iic)
open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

noncomputable def pooledTrace (n : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, a k * WidthOneCalibration.clockVisibility ((k:ℝ)*t)

noncomputable def firstSlopeGap (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  derivWithin f (Ici s) s - derivWithin f (Iic s) s

theorem finite_reading_eq {j n : ℕ} (j0 : 0 < j) (q : ℝ) {a : ℕ → ℝ}
    (support : ∀ k, n < k → a k = 0) :
    (∑ k ∈ Finset.Icc 1 n, if j ∣ k then a k * ((k/j : ℕ)*q^(k/j-1)) else 0) =
      normalizedJump q a j := by
  unfold normalizedJump
  have finite : (∑' m : ℕ, coefficient q m * a (j*(m+1))) =
      ∑ m ∈ range (n/j), coefficient q m * a (j*(m+1)) := by
    apply tsum_eq_sum
    intro m hm
    have hn : n < j * (m+1) := by
      have hdiv : n/j < m+1 := by
        have : n/j ≤ m := Nat.le_of_not_gt (fun h => hm (mem_range.mpr h))
        omega
      simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul j0).mp hdiv
    simp [support _ hn]
  rw [finite]
  have filter_eq : (∑ k ∈ Finset.Icc 1 n, if j ∣ k then a k*((k/j : ℕ)*q^(k/j-1)) else 0) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => j ∣ k), a k*((k/j : ℕ)*q^(k/j-1)) := by
    rw [sum_filter]
  rw [filter_eq]
  symm
  apply sum_bij (fun m _ => j*(m+1))
  · intro m hm
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos j0 (by omega), ?_⟩, dvd_mul_right _ _⟩
    have b : m+1 ≤ n/j := Nat.succ_le_of_lt (mem_range.mp hm)
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le j0).mp b
  · intro m _ k _ eq
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left j0 eq)
  · intro k hk
    obtain ⟨inrange, r, rfl⟩ := mem_filter.mp hk
    have r0 : 0 < r := by
      by_contra! hh
      have : r = 0 := by omega
      simp [this] at inrange
    have mlt : r-1 < n/j := by
      have leN : j * r ≤ n := (mem_Icc.mp inrange).2
      have b : r ≤ n/j := (Nat.le_div_iff_mul_le j0).2 (by simpa [Nat.mul_comm] using leN)
      omega
    refine ⟨r-1, mem_range.mpr mlt, ?_⟩
    rw [Nat.sub_add_cancel r0]
  · intro m _
    rw [Nat.mul_div_cancel_left _ j0]
    unfold coefficient
    push_cast
    ring

/-- The normalized ratio is the finite lag reading of the actual width-one
zero clock, with the same differentiable gain and independent backgrounds. -/
theorem actual_pooled_prime_reading {p j n : ℕ} (hp : p.Prime) (j0 : 0 < j)
    {a : ℕ → ℝ} (support : ∀ k, n < k → a k = 0)
    {gain pooledBackground referenceBackground : ℝ → ℝ}
    (hg : DifferentiableAt ℝ gain (log p/j))
    (hb : DifferentiableAt ℝ pooledBackground (log p/j))
    (hr : DifferentiableAt ℝ referenceBackground (log p/j))
    (nonzero : gain (log p/j) ≠ 0) :
    let pooled := fun t => gain t * pooledTrace n a t + pooledBackground t
    let reference := fun t => gain t * WidthOneCalibration.clockVisibility ((j:ℝ)*t) + referenceBackground t
    firstSlopeGap reference (log p/j) ≠ 0 ∧
      firstSlopeGap pooled (log p/j) / firstSlopeGap reference (log p/j) =
        normalizedJump (1/sqrt p) a j := by
  let q := 1/sqrt (p:ℝ)
  have raw := HasJump.sum (Finset.Icc 1 n) (fun k hk =>
    (width_one_lag_jump hp j0 ((mem_Icc.mp hk).1)).const_mul (a k))
  have sum_coeff :
      (∑ k ∈ Finset.Icc 1 n, a k * (if j ∣ k then referenceJump p j * ((k/j:ℕ)*q^(k/j-1)) else 0)) =
      referenceJump p j * normalizedJump q a j := by
    rw [← finite_reading_eq j0 q support, mul_sum]
    apply sum_congr rfl
    intro k _
    by_cases h : j ∣ k
    · simp only [h, ite_true]
      ring
    · simp [h]
  have hP : HasJump (pooledTrace n a) (log p/j)
      (referenceJump p j * normalizedJump q a j) := by
    rw [← sum_coeff]
    exact raw
  have hR : HasJump (fun t => WidthOneCalibration.clockVisibility ((j:ℝ)*t))
      (log p/j) (referenceJump p j) := by
    have h := width_one_lag_jump hp j0 j0
    rw [ite_eq_left (dvd_refl j), Nat.div_self j0] at h
    simpa using h
  have pv := (hP.smooth_measurement hg hb).value
  have rv := (hR.smooth_measurement hg hr).value
  dsimp only [firstSlopeGap]
  rw [pv,rv]
  have refnz := (referenceJump_pos hp j0).ne'
  refine ⟨mul_ne_zero nonzero refnz, ?_⟩
  field_simp
  rfl

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

open Matrix

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

/-- The calibrated reading at lag i collects only positive multiples of i. -/
def lagMatrix {R : Type} [Zero R] (coefficient : ℕ → R) (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => if i.val + 1 ∣ j.val + 1 then coefficient ((j.val + 1) / (i.val + 1)) else 0

theorem lagMatrix_upper {R : Type} [Zero R] (coefficient : ℕ → R) (n : ℕ) :
    (lagMatrix coefficient n).IsUpperTriangular := by
  intro i j lower
  change j.val < i.val at lower
  change (if i.val + 1 ∣ j.val + 1 then coefficient ((j.val + 1) / (i.val + 1)) else 0) = 0
  have noDivisibility : ¬ i.val + 1 ∣ j.val + 1 := by
    intro d
    have bound := Nat.le_of_dvd (Nat.succ_pos j.val) d
    omega
  rw [ite_eq_right noDivisibility]

theorem lagMatrix_diagonal {R : Type} [Zero R] (coefficient : ℕ → R) (n : ℕ) (i : Fin n) :
    lagMatrix coefficient n i i = coefficient 1 := by
  simp [lagMatrix, Nat.div_self (Nat.succ_pos i.val)]

theorem finite_lag_recovery {R : Type} [Field R] (coefficient : ℕ → R)
    (head : coefficient 1 = 1) (n : ℕ) (readings : Fin n → R) :
    ∃! input : Fin n → R, (lagMatrix coefficient n).mulVec input = readings := by
  classical
  let T := lagMatrix coefficient n
  have hdet : T.det = 1 := by
    rw [det_of_isUpperTriangular (lagMatrix_upper coefficient n)]
    simp [lagMatrix_diagonal, head]
  have unit : IsUnit T.det := by rw [hdet]; exact isUnit_one
  refine ⟨T⁻¹ *ᵥ readings, ?_, ?_⟩
  · change T *ᵥ (T⁻¹ *ᵥ readings) = readings
    rw [Matrix.mulVec_mulVec, mul_nonsing_inv T unit, one_mulVec]
  · intro x hx
    change T *ᵥ x = readings at hx
    rw [← hx, Matrix.mulVec_mulVec, nonsing_inv_mul T unit, one_mulVec]

def primeCoefficient (q : ℝ) (m : ℕ) : ℝ := m * q ^ (m - 1)

theorem normalized_prime_reads_unique (q : ℝ) (n : ℕ) (y : Fin n → ℝ) :
    ∃! input : Fin n → ℝ, (lagMatrix (primeCoefficient q) n).mulVec input = y :=
  finite_lag_recovery (primeCoefficient q) (by simp [primeCoefficient]) n y

open Finset

noncomputable def extendLags {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k-1 < n then if k = 0 then 0 else x ⟨k-1,h⟩ else 0

private theorem extendLags_support {n : ℕ} (x : Fin n → ℝ) {k : ℕ} (past : n < k) :
    extendLags x k = 0 := by
  have outside : ¬ k-1 < n := by omega
  simp [extendLags, outside]

private theorem extendLags_succ {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    extendLags x (k.val+1) = x k := by
  simp [extendLags, k.isLt]

/-- The triangular matrix is exactly the calibrated series on finite inputs. -/
theorem lag_matrix_normalized {n : ℕ} (q : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    ((lagMatrix (primeCoefficient q) n).mulVec x) i =
      normalizedJump q (extendLags x) (i.val+1) := by
  rw [← finite_reading_eq (Nat.succ_pos _) q (fun _ h => extendLags_support x h)]
  unfold mulVec dotProduct
  apply sum_bij (fun k _ => k.val+1)
  · intro k _
    exact mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩
  · intro a _ b _ eq
    exact Fin.ext (Nat.succ.inj eq)
  · intro k hk
    have pos : 1 ≤ k := (mem_Icc.mp hk).1
    have klt : k-1 < n := by
      have leN := (mem_Icc.mp hk).2
      omega
    exact ⟨⟨k-1,klt⟩, mem_univ _, Nat.sub_add_cancel pos⟩
  · intro k _
    rw [extendLags_succ]
    let m := (k.val+1)/(i.val+1)
    change (if i.val+1 ∣ k.val+1 then (m:ℝ)*q^(m-1) else 0)*x k =
      if i.val+1 ∣ k.val+1 then x k*((m:ℝ)*q^(m-1)) else 0
    by_cases hd : i.val+1 ∣ k.val+1
    · simp only [hd, ite_true, mul_comm (x k)]
    · simp [hd]

/-- Every finite vector of normalized jump readings has a unique finite input.
This is the upper-triangular inverse used by the actual prime-power scans. -/
theorem recover_normalized_readings {n : ℕ} (q : ℝ) (readings : Fin n → ℝ) :
    ∃! x : Fin n → ℝ, ∀ j : Fin n,
      normalizedJump q (extendLags x) (j.val+1) = readings j := by
  obtain ⟨x, eq, unique⟩ := normalized_prime_reads_unique q n readings
  refine ⟨x, fun j => (lag_matrix_normalized q x j).symm.trans (congrFun eq j), ?_⟩
  intro y hy
  apply unique
  exact funext fun j => (lag_matrix_normalized q y j).trans (hy j)

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

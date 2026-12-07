/- GID: D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/PrimeMass
   generality: I
   mirror-B: D5/B/S3/Arith/ContinuedFractions/PrimeDigitProducts/PrimeMass
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Prime interval estimates and a lower bound for pair-event masses. -/

import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.Excursions
import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.GaussMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Prime interval estimates and a lower bound for pair-event masses
-/


section

open Filter Finset Topology
open scoped BigOperators

namespace PrimeDigitProducts

open Real

/-- An eventual Chebyshev lower bound with a fixed constant. -/
private theorem eventually_primeCounting_ge :
    ∀ᶠ x : ℝ in atTop,
      (log 2 / 2) * x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hconst : Tendsto (fun x : ℝ => (2 * log 2) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlog : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hsmall : Tendsto (fun x : ℝ => (2 * log 2 + log x) / x) atTop (𝓝 0) := by
    simpa only [add_div, zero_add] using hconst.add hlog
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    hsmall.eventually_lt_const (show 0 < log 2 / 2 by positivity)] with x hx hsmallx
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 2).trans_le hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx : log (x + 2) ≤ log 2 + log x := by
    rw [← log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
    exact log_le_log (by positivity) (by linarith)
  have hb := (div_lt_iff₀ hx0).mp hsmallx
  refine le_trans (div_le_div_of_nonneg_right ?_ (log_nonneg hx1.le)) (Chebyshev.pi_ge' hx1)
  linarith

/-- A fixed-ratio prime interval contains order (x / log x) primes.
This uses the elementary Chebyshev bounds from pinned Mathlib. -/
private theorem eventually_primeCounting_interval_sixteen :
    ∀ᶠ x : ℝ in atTop, log 2 * x / log x ≤
      (Nat.primeCounting ⌊16 * x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hscale : Tendsto (fun x : ℝ => 16 * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    hscale.eventually eventually_primeCounting_ge, Chebyshev.eventually_primeCounting_le hlog2]
     with x hx hlo hhi
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 16).trans_le hx
  have hlogx : 0 < log x := log_pos ((by norm_num : (1 : ℝ) < 16).trans_le hx)
  have hlog16 : log 16 ≤ log x := log_le_log (by norm_num) hx
  have hlogmul : log (16 * x) ≤ 2 * log x := by
    rw [log_mul (by norm_num : (16 : ℝ) ≠ 0) hx0.ne']
    linarith
  have hlo' : 4 * log 2 * x / log x ≤ (Nat.primeCounting ⌊16 * x⌋₊ : ℝ) := by
    calc
      _ = (log 2 / 2) * (16 * x) / (2 * log x) := by field_simp; ring
      _ ≤ (log 2 / 2) * (16 * x) / log (16 * x) :=
        div_le_div_of_nonneg_left (by positivity) (log_pos (by linarith)) hlogmul
      _ ≤ _ := hlo
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  rw [hlog4] at hhi
  have halg : 4 * log 2 * x / log x - (2 * log 2 + log 2) * x / log x =
      log 2 * x / log x := by ring
  rw [← halg]
  exact sub_le_sub hlo' hhi

/-- The squared reciprocal mass in the same prime interval supplies a uniform lower
bound that can be applied at (x = t/q) in the two-product tail. -/
private theorem eventually_prime_square_mass_interval_sixteen :
    ∀ᶠ x : ℝ in atTop,
      log 2 / (256 * x * log x) ≤
        ∑ p ∈ Nat.primesLE ⌊16 * x⌋₊ \ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ^ 2 := by
  filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_primeCounting_interval_sixteen]
    with x hx hc
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 16).trans_le hx
  have hlogx : 0 < log x := log_pos ((by norm_num : (1 : ℝ) < 16).trans_le hx)
  have hflo : ⌊x⌋₊ ≤ ⌊16 * x⌋₊ := Nat.floor_le_floor (by linarith)
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊16 * x⌋₊ :=
    fun p hp => Nat.mem_primesLE.mpr
      ⟨(Nat.mem_primesLE.mp hp).1.trans hflo, (Nat.mem_primesLE.mp hp).2⟩
  let s := Nat.primesLE ⌊16 * x⌋₊ \ Nat.primesLE ⌊x⌋₊
  have hcard_nat : s.card + (Nat.primesLE ⌊x⌋₊).card = (Nat.primesLE ⌊16 * x⌋₊).card := by
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hcard : (s.card : ℝ) =
      (Nat.primeCounting ⌊16 * x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcard_nat
    exact eq_sub_of_add_eq (by exact_mod_cast hcard_nat)
  change _ ≤ ∑ p ∈ s, _
  calc
    _ = (log 2 * x / log x) * (1 / (16 * x) ^ 2) := by field_simp; ring
    _ ≤ (s.card : ℝ) * (1 / (16 * x) ^ 2) :=
      mul_le_mul_of_nonneg_right (by rwa [hcard]) (by positivity)
    _ = ∑ p ∈ s, (1 : ℝ) / (16 * x) ^ 2 := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hm := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hm.2.pos
      have hp_le : (p : ℝ) ≤ 16 * x :=
        (by exact_mod_cast hm.1 : (p : ℝ) ≤ (⌊16 * x⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)

/-- The shifted interval for the second prime has the exact product cutoffs. -/
private theorem mem_prime_interval_at_quotient {p q : ℕ} {t : ℝ} (ht : 0 ≤ t) (hq : 0 < q) :
    p ∈ Nat.primesLE ⌊16 * (t / q)⌋₊ \ Nat.primesLE ⌊t / q⌋₊ ↔
      p.Prime ∧ t < (q : ℝ) * p ∧ (q : ℝ) * p ≤ 16 * t := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hdiv : 0 ≤ t / (q : ℝ) := div_nonneg ht hq'.le
  have h16 : 0 ≤ 16 * (t / (q : ℝ)) := by positivity
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE,
    Nat.le_floor_iff hdiv, Nat.le_floor_iff h16]
  constructor
  · rintro ⟨⟨hup, hp⟩, hlow⟩
    have hlo : t / (q : ℝ) < p := lt_of_not_ge fun hp' => hlow ⟨hp', hp⟩
    rw [← mul_div_assoc] at hup
    exact ⟨hp, by simpa [mul_comm] using (div_lt_iff₀ hq').mp hlo,
      by simpa [mul_comm] using (le_div_iff₀ hq').mp hup⟩
  · rintro ⟨hp, hl, hu⟩
    rw [← mul_div_assoc]
    refine ⟨⟨(le_div_iff₀ hq').2 (by simpa [mul_comm] using hu), hp⟩, ?_⟩
    exact fun hlo => (not_le_of_gt ((div_lt_iff₀ hq').2 (by simpa [mul_comm] using hl))) hlo.1

/-- Sum the fixed-ratio lower bound over the first prime in each ordered pair.
Every pair in this sum has product in the interval `(t, 16*t]`. -/
private theorem eventually_prime_pair_square_mass :
    ∀ᶠ t : ℝ in atTop,
      (log 2 / (256 * t * log t)) * (∑ q ∈ Nat.primesLE ⌊√t⌋₊, (1 : ℝ) / q) ≤
        ∑ q ∈ Nat.primesLE ⌊√t⌋₊,
          ∑ p ∈ Nat.primesLE ⌊16 * (t / q)⌋₊ \ Nat.primesLE ⌊t / q⌋₊,
            (1 : ℝ) / ((q : ℝ) * p) ^ 2 := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp eventually_prime_square_mass_interval_sixteen
  filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_sqrt_atTop.eventually_ge_atTop Y,
    tendsto_sqrt_atTop.eventually_ge_atTop (16 : ℝ)] with t ht htY ht16
  have ht0 : 0 < t := zero_lt_two.trans_le ht
  have hlogt : 0 < log t := log_pos (one_lt_two.trans_le ht)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).pos
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_lt.le
  have hqle : (q : ℝ) ≤ √t :=
    (by exact_mod_cast Nat.le_of_mem_primesLE hq : (q : ℝ) ≤ (⌊√t⌋₊ : ℝ)).trans
      (Nat.floor_le (sqrt_nonneg t))
  have hsqrt : √t ≤ t / (q : ℝ) := by
    apply (le_div_iff₀ hq0).2
    calc
      √t * (q : ℝ) ≤ √t * √t := mul_le_mul_of_nonneg_left hqle (sqrt_nonneg t)
      _ = t := mul_self_sqrt ht0.le
  have hlarge : 1 < t / (q : ℝ) := (by norm_num : (1 : ℝ) < 16).trans_le (ht16.trans hsqrt)
  have hlq : 0 < log (t / (q : ℝ)) := log_pos hlarge
  have hlogq : log (t / (q : ℝ)) ≤ log t :=
    log_le_log (by positivity) (div_le_self ht0.le hq1)
  have hrow := hY _ (htY.trans hsqrt)
  calc
    _ = (1 / (q : ℝ) ^ 2) * (log 2 / (256 * (t / q) * log t)) := by
      field_simp
      <;> ring
    _ ≤ (1 / (q : ℝ) ^ 2) * (log 2 / (256 * (t / q) * log (t / q))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (log_nonneg (by norm_num))
        (by positivity) (mul_le_mul_of_nonneg_left hlogq (by positivity))
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hrow (by positivity)).trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_pow, one_div_mul_one_div]

end PrimeDigitProducts

end


section

open Filter MeasureTheory Real
open scoped BigOperators

namespace PrimeDigitProducts

/-- A lower bound by the total mass of disjoint prime-pair cylinders transfers a
divergent arithmetic minorant to the event probabilities. -/
theorem not_summable_mass_of_prime_pair_cylinders
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} {t : ℕ → ℝ} {C : ℝ}
    (ht : Tendsto t atTop atTop) (hC : 0 ≤ C)
    (hcyl : ∀ᶠ j in atTop,
      C * (∑ q ∈ Nat.primesLE ⌊√(t j)⌋₊,
        ∑ p ∈ Nat.primesLE ⌊16 * (t j / q)⌋₊ \ Nat.primesLE ⌊t j / q⌋₊,
          (1 : ℝ) / ((q : ℝ) * p) ^ 2) ≤ μ.real (E j))
    (hdiv : ¬ Summable (fun j =>
      C * ((log 2 / (256 * t j * log (t j))) *
        (∑ q ∈ Nat.primesLE ⌊√(t j)⌋₊, (1 : ℝ) / q)))) :
    ¬ Summable (fun j => μ.real (E j)) := by
  let lower : ℕ → ℝ := fun j =>
    C * ((log 2 / (256 * t j * log (t j))) *
      (∑ q ∈ Nat.primesLE ⌊√(t j)⌋₊, (1 : ℝ) / q))
  have htail : ∀ᶠ j in atTop, 0 ≤ lower j ∧ lower j ≤ μ.real (E j) := by
    filter_upwards [ht.eventually_ge_atTop (2 : ℝ),
      ht.eventually eventually_prime_pair_square_mass, hcyl] with j hj hprime hc
    have ht0 : 0 ≤ t j := zero_le_two.trans hj
    have hlog : 0 ≤ log (t j) := log_nonneg (one_le_two.trans hj)
    refine ⟨?_, (mul_le_mul_of_nonneg_left hprime hC).trans hc⟩
    change 0 ≤ C * ((log 2 / (256 * t j * log (t j))) * _)
    exact mul_nonneg hC (mul_nonneg
      (div_nonneg (log_nonneg one_le_two) (mul_nonneg (mul_nonneg (by norm_num) ht0) hlog))
      (Finset.sum_nonneg fun _ _ => by positivity))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 htail
  intro hmass
  apply hdiv
  change Summable lower
  apply (summable_nat_add_iff J).1
  exact ((summable_nat_add_iff J).2 hmass).of_nonneg_of_le
    (fun j => (hJ (j + J) (by omega)).1)
    (fun j => (hJ (j + J) (by omega)).2)

#check @not_summable_mass_of_prime_pair_cylinders

end PrimeDigitProducts

end


section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal

namespace PrimeDigitProducts

private theorem firstProduct_on_prime_cylinder {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    {x : ℝ} (hx : x ∈ GaussGeometry.cylinder [a, b]) :
    x ∈ Ioo 0 1 ∧ adjacentProduct 0 x = a * b := by
  have hm := (GaussGeometry.mem_cylinder_iff [a, b]
    (by simp [ha.pos, hb.pos]) x).mp hx
  have h₀ : ⌊x⁻¹⌋₊ = a := hm.2.1
  have h₁ : ⌊(gauss x)⁻¹⌋₊ = b := hm.2.2.2.1
  refine ⟨hm.1, ?_⟩
  unfold adjacentProduct selectedDigit
  simp [h₀, h₁, ha, hb]

private theorem cylinder_real_le [IsFiniteMeasure unitLebesgue] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    (1 / 8 : ℝ) * (1 / ((a : ℝ) * b) ^ 2) ≤
      unitLebesgue.real (GaussGeometry.cylinder [a, b]) := by
  have hw : ∀ c ∈ [a, b], 0 < c := by simp [ha, hb]
  have hsub : GaussGeometry.cylinder [a, b] ⊆ Ioo 0 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact GaussGeometry.wordBranch_mem_open _ hw hy
  rw [Measure.real, unitLebesgue, Measure.restrict_apply (GaussGeometry.measurable_cylinder hw),
    inter_eq_left.mpr hsub, GaussGeometry.cylinder_two_volume ha hb,
    ENNReal.toReal_ofReal (by positivity)]
  have hab : (1 : ℝ) ≤ (a : ℝ) * b := by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast ha) (by exact_mod_cast hb)
  have haba : (a : ℝ) ≤ (a : ℝ) * b := by
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    simpa using mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg a : 0 ≤ (a : ℝ))
  have hq : (a : ℝ) * b + 1 ≤ 2 * ((a : ℝ) * b) := by linarith
  have hr : (a : ℝ) * b + 1 + a ≤ 4 * ((a : ℝ) * b) := by linarith
  rw [div_mul_div_comm, one_mul, one_div]
  apply inv_anti₀ (by positivity)
  calc
    _ ≤ (2 * ((a : ℝ) * b)) * (4 * ((a : ℝ) * b)) := by gcongr
    _ = _ := by ring

/-- The literal exceedance contains the disjoint cylinders from the
prime interval argument. The endpoint uses a strict threshold. -/
theorem firstProductExceedance_prime_pair_lower {t : ℝ} (ht : 0 ≤ t) :
    (1 / 8 : ℝ) *
      (∑ q ∈ Nat.primesLE ⌊√t⌋₊,
        ∑ p ∈ Nat.primesLE ⌊16 * (t / q)⌋₊ \ Nat.primesLE ⌊t / q⌋₊,
          (1 : ℝ) / ((q : ℝ) * p) ^ 2) ≤ unitLebesgue.real (firstProductExceedance t) := by
  classical
  let : IsFiniteMeasure unitLebesgue :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; norm_num)
  let F := (Nat.primesLE ⌊√t⌋₊).sigma (fun q =>
    Nat.primesLE ⌊16 * (t / q)⌋₊ \ Nat.primesLE ⌊t / q⌋₊)
  let C (v : Sigma (fun _ : ℕ => ℕ)) := GaussGeometry.cylinder [v.1, v.2]
  have hprime (v : ↑F) : v.val.1.Prime ∧ v.val.2.Prime := by
    have hv := Finset.mem_sigma.mp v.property
    exact ⟨Nat.prime_of_mem_primesLE hv.1,
      Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hv.2).1⟩
  have hmeas (v : ↑F) : MeasurableSet (C v.val) :=
    GaussGeometry.measurable_cylinder (by
      simp [(hprime v).1.pos, (hprime v).2.pos])
  have hdis : Pairwise (Disjoint on fun v : ↑F => C v.val) := by
    intro u v huv
    apply disjoint_left.mpr
    intro x hx hy
    have hu := (GaussGeometry.mem_cylinder_iff [u.val.1, u.val.2] (by
      simp [(hprime u).1.pos, (hprime u).2.pos]) x).mp hx
    have hv := (GaussGeometry.mem_cylinder_iff [v.val.1, v.val.2] (by
      simp [(hprime v).1.pos, (hprime v).2.pos]) x).mp hy
    have h₀ := hu.2.1.symm.trans hv.2.1
    have h₁ := hu.2.2.2.1.symm.trans hv.2.2.2.1
    apply huv
    apply Subtype.ext
    exact Sigma.ext h₀ (heq_of_eq h₁)
  have hsub : (⋃ v : ↑F, C v.val) ⊆ firstProductExceedance t := by
    intro x hx
    obtain ⟨⟨⟨q, p⟩, hv⟩, hx⟩ := mem_iUnion.mp hx
    have hpr := hprime ⟨⟨q, p⟩, hv⟩
    have he := firstProduct_on_prime_cylinder hpr.1 hpr.2 hx
    have hb := ((mem_prime_interval_at_quotient ht hpr.1.pos).mp
      (Finset.mem_sigma.mp hv).2)
    refine ⟨he.1, ?_⟩
    rw [he.2, Nat.cast_mul]
    exact hb.2.1
  calc
    _ = ∑ v ∈ F, (1 / 8 : ℝ) * (1 / ((v.1 : ℝ) * v.2) ^ 2) := by
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum]
      exact Finset.sum_sigma' _ _ _
    _ = ∑ v : ↑F, (1 / 8 : ℝ) * (1 / ((v.val.1 : ℝ) * v.val.2) ^ 2) := by
      exact (Finset.sum_coe_sort F (fun v => (1 / 8 : ℝ) * (1 / ((v.1 : ℝ) * v.2) ^ 2))).symm
    _ ≤ ∑ v : ↑F, unitLebesgue.real (C v.val) :=
      Finset.sum_le_sum (fun v _ => cylinder_real_le (hprime v).1.pos (hprime v).2.pos)
    _ = unitLebesgue.real (⋃ v : ↑F, C v.val) := (measureReal_iUnion_fintype hdis hmeas).symm
    _ ≤ _ := measureReal_mono hsub

end PrimeDigitProducts

end

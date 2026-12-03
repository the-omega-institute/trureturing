/- GID: D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence
   generality: I
   mirror-B: D5/B/S1/Dynamics/Recurrence/VasilyevRandomDivergence
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=none
   digest: A supercritical Bernoulli set almost surely gives a divergent up-down orbit. -/

import D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! Positive log drift for the up-down map of an independent Bernoulli set. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped unitInterval ENNReal Topology

namespace D5.S1.Dynamics.Recurrence.VasilyevRandomDivergence

/-! ## Ceiling steps and returns -/

open D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation (P U D T)

private def step (up : Bool) (x : ℕ) : ℕ :=
  if up then U x else D x

private def ups (w : ℕ → Bool) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ups w i n + if w (i+n) then 1 else 0

private def run (w : ℕ → Bool) (i x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => step (w (i+n)) (run w i x n)

private theorem step_eq (b : Bool) (x : ℕ) :
    2 * step b x = (if b then 3 else 1) * x + x % 2 := by
  cases b <;> simp [step, U, D] <;> omega

private theorem step_pos (b : Bool) {x : ℕ} (hx : 0 < x) : 0 < step b x := by
  cases b <;> simp [step, U, D] <;> omega

private theorem run_pos (w : ℕ → Bool) (i : ℕ) {x : ℕ} (hx : 0 < x) (n : ℕ) :
    0 < run w i x n := by
  induction n with
  | zero => exact hx
  | succ n ih => exact step_pos _ ih

private theorem run_add (w : ℕ → Bool) (i x m n : ℕ) :
    run w i x (m+n) = run w (i+m) (run w i x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, run, run, ih, Nat.add_assoc]

private theorem iterate_equation (w : ℕ → Bool) (i x n : ℕ) :
    ∃ R : ℕ, 2^n * run w i x n = 3^(ups w i n) * x + R ∧ R ≤ 3^n - 2^n := by
  induction n with
  | zero => exact ⟨0, by simp [run, ups]⟩
  | succ n ih =>
    obtain ⟨R, hR, hb⟩ := ih
    let c : ℕ := if w (i+n) then 3 else 1
    have hc : c ≤ 3 := by dsimp [c]; split <;> omega
    have hcEq : 3^(ups w i (n+1)) = 3^(ups w i n) * c := by
      rw [ups, pow_add]
      congr 1
      dsimp [c]
      split <;> rfl
    refine ⟨c * R + 2^n * (run w i x n % 2), ?_, ?_⟩
    · rw [pow_succ, mul_assoc, run, step_eq, ← show c = _ from rfl,
        mul_add, mul_left_comm (2^n) c, hR, hcEq]
      ring
    · have h23 : (2:ℕ)^n ≤ 3^n := Nat.pow_le_pow_left (by decide) _
      have h1 : c * R ≤ 3 * (3^n - 2^n) := Nat.mul_le_mul hc hb
      have h2 : 2^n * (run w i x n % 2) ≤ 2^n := by
        simpa using Nat.mul_le_mul_left (2^n) (show run w i x n % 2 ≤ 1 by omega)
      rw [pow_succ, pow_succ]
      omega

private theorem return_constraints (w : ℕ → Bool) (i : ℕ) {x n : ℕ}
    (hx : 0 < x) (hn : 0 < n) (hr : run w i x n = x) :
    3^(ups w i n) < 2^n ∧ x < 3^n := by
  obtain ⟨R, he, hb⟩ := iterate_equation w i x n
  rw [hr] at he
  have hle : 3^(ups w i n) ≤ 2^n :=
    Nat.le_of_mul_le_mul_right (by omega : 3^(ups w i n) * x ≤ 2^n * x) hx
  have hne : 3^(ups w i n) ≠ 2^n := by
    intro h
    have hodd : Odd ((3:ℕ)^(ups w i n)) := (by decide : Odd (3:ℕ)).pow
    have heven : Even ((2:ℕ)^n) := by
      cases n with
      | zero => omega
      | succ n => exact even_two.mul_left _
    exact (Nat.not_odd_iff_even.mpr heven) (h ▸ hodd)
  have hlt := lt_of_le_of_ne hle hne
  refine ⟨hlt, ?_⟩
  have hmul : (2^n - 3^(ups w i n)) * x = R := by
    rw [Nat.sub_mul]
    omega
  have hxR : x ≤ R := by
    rw [← hmul]
    simpa using Nat.mul_le_mul_right x (show 1 ≤ 2^n - 3^(ups w i n) by omega)
  have hp : 0 < (2:ℕ)^n := by positivity
  omega


/-! ## Deferred revelation at the first repeat -/

private noncomputable def coin (p : I) : Measure Bool := bernoulliMeasure true false p

private noncomputable def law (p : I) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => coin p)

private instance (p : I) : IsProbabilityMeasure (coin p) :=
  inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false p))

private instance (p : I) : IsProbabilityMeasure (law p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => coin p)))

private def siteMap (s : ℕ → Bool) (x : ℕ) : ℕ := step (s x) x

private def siteOrbit (s : ℕ → Bool) (x : ℕ) (n : ℕ) : ℕ := (siteMap s)^[n] x

private theorem siteOrbit_succ (s : ℕ → Bool) (x n : ℕ) :
    siteOrbit s x (n+1) = step (s (siteOrbit s x n)) (siteOrbit s x n) :=
  Function.iterate_succ_apply' _ _ _

private def firstRepeat (v : ℕ → ℕ) (n : ℕ) : Prop :=
  Function.Injective (fun j : Fin n => v j) ∧ ∃ i < n, v i = v n

private theorem firstRepeat_unique {v : ℕ → ℕ} {m n : ℕ}
    (hm : firstRepeat v m) (hn : firstRepeat v n) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · obtain ⟨i, hi, e⟩ := hm.2
    have he := hn.1 (a₁ := ⟨i, hi.trans h⟩) (a₂ := ⟨m, h⟩) e
    exact (hi.ne (congrArg Fin.val he)).elim
  · exact h
  · obtain ⟨i, hi, e⟩ := hn.2
    have he := hm.1 (a₁ := ⟨i, hi.trans h⟩) (a₂ := ⟨n, h⟩) e
    exact (hi.ne (congrArg Fin.val he)).elim

private theorem exists_firstRepeat {v : ℕ → ℕ} (h : ¬ Function.Injective v) :
    ∃ n, firstRepeat v n := by
  classical
  have hex : ∃ n, ∃ i < n, v i = v n := by
    by_contra! hnone
    apply h
    intro i j hij
    exact (lt_trichotomy i j).resolve_left (fun hi => hnone j i hi hij)
      |>.resolve_right (fun hj => hnone i j hj hij.symm)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro i j hij
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨i, hlt, hij⟩) j.isLt).elim
  · exact heq
  · exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨j, hgt, hij.symm⟩) i.isLt).elim

private abbrev Word (n : ℕ) := Fin n → Bool

private def extend {n : ℕ} (w : Word n) (j : ℕ) : Bool :=
  if h : j < n then w ⟨j,h⟩ else false

private abbrev StoppingWord (x : ℕ) :=
  {a : Σ n, Word n // firstRepeat (run (extend a.2) 0 x) a.1}

private instance (x : ℕ) : Countable (StoppingWord x) := by infer_instance

private def timeCylinder {x : ℕ} (a : StoppingWord x) : Set (ℕ → Bool) :=
  {s | ∀ j : Fin a.val.1, s j = a.val.2 j}

private def siteCylinder {x : ℕ} (a : StoppingWord x) : Set (ℕ → Bool) :=
  {s | ∀ j : Fin a.val.1, s (run (extend a.val.2) 0 x j) = a.val.2 j}

private theorem time_prefix {x : ℕ} {a : StoppingWord x} {s : ℕ → Bool}
    (hs : s ∈ timeCylinder a) {k : ℕ} (hk : k ≤ a.val.1) :
    run s 0 x k = run (extend a.val.2) 0 x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run, run, ih (by omega), Nat.zero_add, hs ⟨k, by omega⟩]
    simp [extend, show k < a.val.1 by omega]

private theorem site_prefix {x : ℕ} {a : StoppingWord x} {s : ℕ → Bool}
    (hs : s ∈ siteCylinder a) {k : ℕ} (hk : k ≤ a.val.1) :
    siteOrbit s x k = run (extend a.val.2) 0 x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [siteOrbit_succ, run, ih (by omega), Nat.zero_add, hs ⟨k, by omega⟩]
    simp [extend, show k < a.val.1 by omega]

private theorem firstRepeat_congr {n : ℕ} {u v : ℕ → ℕ}
    (h : ∀ k ≤ n, u k = v k) (hv : firstRepeat v n) : firstRepeat u n := by
  constructor
  · intro i j hij
    apply hv.1
    change v i = v j
    rw [← h i i.isLt.le, ← h j j.isLt.le]
    exact hij
  · obtain ⟨i, hi, he⟩ := hv.2
    exact ⟨i, hi, by rw [h i hi.le, h n le_rfl, he]⟩

private theorem word_of_repeat {s : ℕ → Bool} {x n : ℕ}
    (h : firstRepeat (run s 0 x) n) :
    ∃ a : StoppingWord x, a.val.1 = n ∧ s ∈ timeCylinder a := by
  let w : Word n := fun j => s j
  have he (k : ℕ) (hk : k ≤ n) : run (extend w) 0 x k = run s 0 x k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [run, ih (by omega), extend, w, show k < n by omega]
  exact ⟨⟨⟨n, w⟩, firstRepeat_congr he h⟩, rfl, fun _ => rfl⟩

private theorem siteOrbit_as_run (s : ℕ → Bool) (x n : ℕ) :
    siteOrbit s x n = run (fun k => s (siteOrbit s x k)) 0 x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [siteOrbit_succ, run, Nat.zero_add, ← ih]

private theorem time_repeat_union (x : ℕ) :
    {s | ¬ Function.Injective (run s 0 x)} = ⋃ a : StoppingWord x, timeCylinder a := by
  ext s
  constructor
  · intro hs
    obtain ⟨n, hn⟩ := exists_firstRepeat hs
    obtain ⟨a, _, ha⟩ := word_of_repeat hn
    exact mem_iUnion.mpr ⟨a, ha⟩
  · intro hs hi
    obtain ⟨a, ha⟩ := mem_iUnion.mp hs
    obtain ⟨i, hi', he⟩ := (firstRepeat_congr (fun _ hk => time_prefix ha hk) a.2).2
    exact hi'.ne (hi he)

private theorem site_repeat_union (x : ℕ) :
    {s | ¬ Function.Injective (siteOrbit s x)} = ⋃ a : StoppingWord x, siteCylinder a := by
  ext s
  constructor
  · intro hs
    obtain ⟨n, hn⟩ := exists_firstRepeat hs
    let w : ℕ → Bool := fun k => s (siteOrbit s x k)
    have he (k : ℕ) : siteOrbit s x k = run w 0 x k := siteOrbit_as_run s x k
    obtain ⟨a, _, ha⟩ := word_of_repeat (firstRepeat_congr (fun k _ => (he k).symm) hn)
    refine mem_iUnion.mpr ⟨a, fun j => ?_⟩
    have hj := time_prefix ha j.isLt.le
    rw [← hj, ← he]
    exact ha j
  · intro hs hi
    obtain ⟨a, ha⟩ := mem_iUnion.mp hs
    obtain ⟨i, hi', he⟩ := (firstRepeat_congr (fun _ hk => site_prefix ha hk) a.2).2
    exact hi'.ne (hi he)

private theorem cylinder_injective {x : ℕ} (site : Bool) {a b : StoppingWord x} {s : ℕ → Bool}
    (ha : s ∈ (if site then siteCylinder a else timeCylinder a))
    (hb : s ∈ (if site then siteCylinder b else timeCylinder b)) : a = b := by
  have aux {n : ℕ} (w v : Word n) (h : ∀ j, w j = v j) : w = v := funext h
  obtain ⟨⟨m,u⟩, hu⟩ := a
  obtain ⟨⟨n,v⟩, hv⟩ := b
  cases site
  · simp only [Bool.false_eq_true, ↓reduceIte] at ha hb
    have e := firstRepeat_unique
      (firstRepeat_congr (fun _ h => time_prefix ha h) hu)
      (firstRepeat_congr (fun _ h => time_prefix hb h) hv)
    change m = n at e
    subst n
    have : u = v := aux u v fun j => (ha j).symm.trans (hb j)
    subst v
    rfl
  · simp only [↓reduceIte] at ha hb
    have e := firstRepeat_unique
      (firstRepeat_congr (fun _ h => site_prefix ha h) hu)
      (firstRepeat_congr (fun _ h => site_prefix hb h) hv)
    change m = n at e
    subst n
    have : u = v := aux u v fun j =>
      calc
        u j = s (run (extend u) 0 x j) := (ha j).symm
        _ = s (siteOrbit s x j) := congrArg s (site_prefix ha j.isLt.le).symm
        _ = s (run (extend v) 0 x j) := congrArg s (site_prefix hb j.isLt.le)
        _ = v j := hb j
    subst v
    rfl

private theorem cylinder_formula (p : I) {n : ℕ} (k : Fin n → ℕ) (hk : Function.Injective k)
    (w : Word n) :
    law p {s | ∀ j, s (k j) = w j} = ∏ j, coin p {w j} := by
  classical
  let t (i : ℕ) : Set Bool := {b | ∃ j, k j = i ∧ w j = b}
  have ht (j : Fin n) : t (k j) = {w j} := by
    ext b
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp [hk hi]
    · intro h
      exact ⟨j, rfl, (mem_singleton_iff.mp h).symm⟩
  have hset : {s | ∀ j, s (k j) = w j} =
      Set.pi ((Finset.univ : Finset (Fin n)).image k : Set ℕ) t := by
    ext s
    constructor
    · intro hs i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      simpa [ht] using hs j
    · intro hs j
      have := hs (k j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      simpa [ht] using this
  rw [hset, law, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_image hk.injOn]
  exact Finset.prod_congr rfl fun j _ => by rw [ht]

private theorem measurable_cylinder {n : ℕ} (k : Fin n → ℕ) (w : Word n) :
    MeasurableSet {s : ℕ → Bool | ∀ j, s (k j) = w j} := by
  have h (j : Fin n) : Measurable fun s : ℕ → Bool => s (k j) := measurable_pi_apply (k j)
  have he : {s : ℕ → Bool | ∀ j, s (k j) = w j} =
      ⋂ j, (fun s : ℕ → Bool => s (k j)) ⁻¹' {w j} := by
    ext s
    simp
  rw [he]
  exact MeasurableSet.iInter fun j => h j (measurableSet_singleton (w j))

private theorem repeat_probability (p : I) (x : ℕ) :
    law p {s | ¬ Function.Injective (siteOrbit s x)} =
    law p {s | ¬ Function.Injective (run s 0 x)} := by
  rw [site_repeat_union, time_repeat_union, measure_iUnion, measure_iUnion]
  · congr with a
    exact (cylinder_formula p _ a.2.1 _).trans
      (cylinder_formula p Fin.val Fin.val_injective _).symm
  · intro a b hab
    exact Set.disjoint_left.mpr fun s ha hb => hab (cylinder_injective false ha hb)
  · intro a
    exact measurable_cylinder Fin.val _
  · intro a b hab
    exact Set.disjoint_left.mpr fun s ha hb => hab (cylinder_injective true ha hb)
  · intro a
    exact measurable_cylinder (fun j => run (extend a.val.2) 0 x j) _


/-! ## Exponential moments of time blocks -/

private noncomputable def increment (b : Bool) : ℝ :=
  (if b then Real.log 3 else 0) - Real.log 2

private noncomputable def logGain (s : ℕ → Bool) (i n : ℕ) : ℝ :=
  (ups s i n : ℝ) * Real.log 3 - (n : ℝ) * Real.log 2

private noncomputable def weight (d t : ℝ) (b : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t * (increment b - d)))

private noncomputable def moment (p : I) (d t : ℝ) : ℝ :=
  (p : ℝ) * Real.exp (-t * (increment true - d)) +
  (1 - (p : ℝ)) * Real.exp (-t * (increment false - d))

private theorem contracting_moment (p : I) (hp : Real.log 2 / Real.log 3 < (p : ℝ)) :
    ∃ d t : ℝ, 0 < d ∧ 0 < t ∧ moment p d t < 1 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp' := (div_lt_iff₀ hlog).mp hp
  let d := ((p : ℝ) * Real.log 3 - Real.log 2) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let v := -d
  have hv : v < 0 := neg_neg_of_pos hd
  have hderiv : HasDerivAt (moment p d) v 0 := by
    have expDeriv (b : Bool) :
        HasDerivAt (fun t : ℝ => Real.exp (-t * (increment b - d)))
          (-(increment b - d)) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).neg.mul_const (increment b - d)).exp)
    have h := ((expDeriv true).const_mul (p : ℝ)).add
      ((expDeriv false).const_mul (1 - (p : ℝ)))
    change HasDerivAt (moment p d) _ 0 at h
    convert h using 1
    dsimp [v, d, increment]
    ring
  have hneg := hderiv.tendsto_slope_zero_right.eventually (eventually_lt_nhds hv)
  obtain ⟨t, ht, ht'⟩ := (hneg.and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  have h0 : moment p d 0 = 1 := by simp [moment]
  have hh : t⁻¹ * (moment p d t - 1) < 0 := by simpa [h0] using ht
  exact ⟨d, t, hd, ht', by
    have ht0 : 0 < t⁻¹ := inv_pos.mpr ht'
    nlinarith⟩

private theorem weight_lintegral (p : I) (d t : ℝ) :
    ∫⁻ b, weight d t b ∂coin p = ENNReal.ofReal (moment p d t) := by
  have hp : 0 ≤ (p : ℝ) := p.2.1
  have hp' : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  rw [coin, bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  rw [moment, ENNReal.ofReal_add (mul_nonneg hp (Real.exp_pos _).le)
    (mul_nonneg hp' (Real.exp_pos _).le), ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hp']
  change (↑(unitInterval.toNNReal p) : ℝ≥0∞) * weight d t true +
    (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞) * weight d t false = _
  rw [ENNReal.ofReal_eq_coe_nnreal hp, ENNReal.ofReal_eq_coe_nnreal hp']
  rfl

private theorem weight_product (s : ℕ → Bool) (i n : ℕ) (d t : ℝ) :
    (∏ j ∈ range n, weight d t (s (i+j))) =
      ENNReal.ofReal (Real.exp (-t * (logGain s i n - d * n))) := by
  induction n with
  | zero => simp [logGain, ups]
  | succ n ih =>
    rw [prod_range_succ, ih, weight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    rw [logGain, logGain, ups, Nat.cast_add, Nat.cast_succ]
    cases s (i+n) <;> simp [increment] <;> ring

private theorem block_moment (p : I) (d t : ℝ) (i n : ℕ) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (-t * (logGain s i n - d * n))) ∂law p =
      (ENNReal.ofReal (moment p d t)) ^ n := by
  have hm (j : ℕ) : Measurable fun s : ℕ → Bool => weight d t (s (i+j)) :=
    (Measurable.of_discrete (f := weight d t)).comp (measurable_pi_apply (i+j))
  have hind : iIndepFun (fun j (s : ℕ → Bool) => weight d t (s j)) (law p) :=
    iIndepFun_infinitePi (fun _ => Measurable.of_discrete)
  simp_rw [← weight_product]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
    (hind.precomp (fun _ _ h => Nat.add_left_cancel h)) hm]
  have hsingle (j : ℕ) :
      ∫⁻ s, weight d t (s (i+j)) ∂law p = ENNReal.ofReal (moment p d t) := by
    rw [← lintegral_map Measurable.of_discrete (measurable_pi_apply (i+j)),
      law, Measure.infinitePi_map_eval, weight_lintegral]
  simp [hsingle]

private theorem moment_tail (p : I) (d t : ℝ) (i n : ℕ) (c : ℝ) :
    law p {s | c ≤ -t * (logGain s i n - d * n)} ≤
      ENNReal.ofReal (Real.exp (-c)) * (ENNReal.ofReal (moment p d t)) ^ n := by
  let f (s : ℕ → Bool) := ENNReal.ofReal (Real.exp (-t * (logGain s i n - d * n)))
  have hf : Measurable f := by
    simp only [f, ← weight_product]
    exact Finset.measurable_prod _ fun j _ =>
      (Measurable.of_discrete (f := weight d t)).comp (measurable_pi_apply (i+j))
  let e := ENNReal.ofReal (Real.exp c)
  have hle := mul_meas_ge_le_lintegral (μ := law p) hf e
  change e * law p {s | e ≤ f s} ≤ _ at hle
  rw [block_moment] at hle
  have hsub : {s | c ≤ -t * (logGain s i n - d * n)} ⊆ {s | e ≤ f s} :=
    fun _ h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)
  have hcancel : ENNReal.ofReal (Real.exp (-c)) * e = 1 := by
    dsimp [e]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp
  calc
    _ ≤ law p {s | e ≤ f s} := measure_mono hsub
    _ = ENNReal.ofReal (Real.exp (-c)) * (e * law p {s | e ≤ f s}) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ _ := mul_le_mul_right hle _


/-! ## Repeat probability and positive-site orbits -/

private theorem logGain_le_log_run (s : ℕ → Bool) (i : ℕ) {x : ℕ} (hx : 0 < x) (n : ℕ) :
    Real.log (x : ℝ) + logGain s i n ≤ Real.log (run s i x n : ℝ) := by
  obtain ⟨R, he, _⟩ := iterate_equation s i x n
  have hn := run_pos s i hx n
  have hnat : 3^(ups s i n) * x ≤ 2^n * run s i x n := by omega
  have hreal : (3:ℝ)^(ups s i n) * x ≤ (2:ℝ)^n * run s i x n := by exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity : 0 < (3:ℝ)^(ups s i n) * x) hreal
  rw [Real.log_mul (by positivity) (by positivity : (x : ℝ) ≠ 0),
    Real.log_mul (by positivity) (by positivity : (run s i x n : ℝ) ≠ 0),
    Real.log_pow, Real.log_pow] at hlog
  unfold logGain
  linarith

private theorem logGain_return (s : ℕ → Bool) (i : ℕ) {x n : ℕ}
    (hx : 0 < x) (hn : 0 < n) (hr : run s i x n = x) :
    logGain s i n < 0 ∧ Real.log (x : ℝ) < (n : ℝ) * Real.log 3 := by
  obtain ⟨ha, hb⟩ := return_constraints s i hx hn hr
  have ha' : (3:ℝ)^(ups s i n) < (2:ℝ)^n := by exact_mod_cast ha
  have hb' : (x:ℝ) < (3:ℝ)^n := by exact_mod_cast hb
  have h1 := Real.log_lt_log (by positivity : 0 < (3:ℝ)^(ups s i n)) ha'
  have h2 := Real.log_lt_log (by positivity : 0 < (x:ℝ)) hb'
  rw [Real.log_pow, Real.log_pow] at h1
  rw [Real.log_pow] at h2
  exact ⟨sub_neg.mpr h1, h2⟩

private theorem exp_decay {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℕ => ENNReal.ofReal (Real.exp (-a * (Real.log (x : ℝ) / 2)))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have harg : Tendsto (fun x : ℕ => -a * (Real.log (x : ℝ) / 2)) atTop atBot := by
    have h : Tendsto (fun x : ℝ => (-a / 2) * x) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (show -a / 2 < 0 by linarith)).mpr tendsto_id
    convert h.comp hlog using 1
    ext x
    simp only [Function.comp_apply]
    ring
  simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp harg)

private theorem repeat_bound (p : I) {d t : ℝ} (hd : 0 < d) (ht : 0 < t) {x : ℕ} (hx : 0 < x) :
    let K := Real.log (x : ℝ) / 2
    let B := t * d / Real.log 3
    let ρ := ENNReal.ofReal (moment p d t)
    let decay := ENNReal.ofReal (Real.exp (-(B*d)))
    law p {s | ¬ Function.Injective (run s 0 x)} ≤
      ENNReal.ofReal (Real.exp (-t*K)) * (∑' i : ℕ, ρ^i) +
        ENNReal.ofReal (Real.exp (-B*K)) * (∑' i : ℕ, decay^i) * (∑' n : ℕ, ρ^n) := by
  dsimp only
  let K := Real.log (x : ℝ) / 2
  let B := t * d / Real.log 3
  let ρ := ENNReal.ofReal (moment p d t)
  let decay := ENNReal.ofReal (Real.exp (-(B*d)))
  let badPrefix (i : ℕ) : Set (ℕ → Bool) := {s | t*K ≤ -t * (logGain s 0 i - d * i)}
  let block (i n : ℕ) : Set (ℕ → Bool) :=
    {s | B*K + (B*d) * i ≤ -t * (logGain s i n - d * n)}
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hB : 0 < B := by dsimp [B]; positivity
  have hsub : {s | ¬ Function.Injective (run s 0 x)} ⊆
      (⋃ i, badPrefix i) ∪ (⋃ i, ⋃ n, block i n) := by
    intro s hs
    obtain ⟨j, hj⟩ := exists_firstRepeat hs
    obtain ⟨i, hi, hr⟩ := hj.2
    by_cases hpref : s ∈ ⋃ k, badPrefix k
    · exact Or.inl hpref
    · right
      let n := j-i
      have hn : 0 < n := by dsimp [n]; omega
      have he : i+n = j := by dsimp [n]; omega
      have hret : run s i (run s 0 x i) n = run s 0 x i := by
        calc
          _ = run s 0 x (i+n) := by simpa only [Nat.zero_add] using (run_add s 0 x i n).symm
          _ = _ := he ▸ hr.symm
      obtain ⟨hbad, hsmall⟩ := logGain_return s i (run_pos s 0 hx i) hn hret
      have hpneg : ¬ t*K ≤ -t * (logGain s 0 i - d * i) :=
        fun hh => hpref (mem_iUnion.mpr ⟨i, hh⟩)
      have hgood : d * i - K < logGain s 0 i := by
        by_contra! h
        exact hpneg (by nlinarith [mul_le_mul_of_nonneg_left h ht.le])
      have hlong : K + d * i ≤ (n : ℝ) * Real.log 3 := by
        have hg := logGain_le_log_run s 0 hx i
        dsimp [K] at hgood ⊢
        linarith
      have hprod := mul_le_mul_of_nonneg_left hlong hB.le
      have hBl : B * Real.log 3 = t * d := div_mul_cancel₀ _ hlog.ne'
      have hBn : B * ((n : ℝ) * Real.log 3) = t * d * n := by
        rw [mul_comm (n : ℝ), ← mul_assoc, hBl]
      rw [hBn] at hprod
      apply mem_iUnion.mpr
      refine ⟨i, mem_iUnion.mpr ⟨n, ?_⟩⟩
      change B*K + (B*d) * i ≤ -t * (logGain s i n - d * n)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hbad.le]
  have hpref : law p (⋃ i, badPrefix i) ≤ ENNReal.ofReal (Real.exp (-t*K)) * ∑' i : ℕ, ρ^i := by
    rw [← ENNReal.tsum_mul_left]
    apply (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => ?_)
    simpa only [badPrefix, ρ, neg_mul] using moment_tail p d t 0 i (t*K)
  have hblock : law p (⋃ i, ⋃ n, block i n) ≤
      ENNReal.ofReal (Real.exp (-B*K)) * (∑' i : ℕ, decay^i) * ∑' n : ℕ, ρ^n := by
    have he : ENNReal.ofReal (Real.exp (-B*K)) * (∑' i : ℕ, decay^i) =
        ∑' i : ℕ, ENNReal.ofReal (Real.exp (-B*K)) * decay^i :=
      ENNReal.tsum_mul_left.symm
    rw [he, ← ENNReal.tsum_mul_right]
    apply (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => ?_)
    rw [← ENNReal.tsum_mul_left]
    apply (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_)
    have hcoeff : ENNReal.ofReal (Real.exp (-(B*K + (B*d) * i))) =
        ENNReal.ofReal (Real.exp (-B*K)) * decay^i := by
      rw [neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, neg_mul B K]
      apply congrArg (fun z => ENNReal.ofReal (Real.exp (-(B*K))) * z)
      dsimp [decay]
      rw [← neg_mul, mul_comm (-(B*d)), Real.exp_nat_mul,
        ENNReal.ofReal_pow (Real.exp_pos _).le]
    simpa only [hcoeff] using moment_tail p d t i n (B*K + (B*d) * i)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hpref hblock))

private theorem repeat_probability_tendsto_zero (p : I) (hp : Real.log 2 / Real.log 3 < (p : ℝ)) :
    Tendsto (fun x : ℕ => law p {s | ¬ Function.Injective (siteOrbit s x)}) atTop (𝓝 0) := by
  obtain ⟨d, t, hd, ht, hm⟩ := contracting_moment p hp
  let B := t * d / Real.log 3
  let ρ := ENNReal.ofReal (moment p d t)
  let decay := ENNReal.ofReal (Real.exp (-(B*d)))
  have hB : 0 < B := div_pos (mul_pos ht hd) (Real.log_pos (by norm_num))
  have hρ : ρ < 1 := by
    simpa only [ρ, ENNReal.ofReal_one] using ENNReal.ofReal_lt_one.mpr hm
  have hdecay : decay < 1 := by
    have h : Real.exp (-(B*d)) < 1 := by
      rw [← Real.exp_zero, Real.exp_lt_exp]
      exact neg_neg_of_pos (mul_pos hB hd)
    simpa only [decay, ENNReal.ofReal_one] using ENNReal.ofReal_lt_one.mpr h
  have hρ' := tsum_geometric_lt_top.mpr hρ
  have hdecay' := tsum_geometric_lt_top.mpr hdecay
  have hlim₁ := ENNReal.Tendsto.mul_const (exp_decay ht) (Or.inr hρ'.ne)
  have hlim₂ := ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.mul_const (exp_decay hB) (Or.inr hdecay'.ne)) (Or.inr hρ'.ne)
  have hlim := hlim₁.add hlim₂
  simp only [zero_mul, zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
  rw [repeat_probability]
  exact repeat_bound p hd ht hx

/-- The vertices of the up-down graph. -/
abbrev Positive := ↥P

/-- The product law of independently labeled positive vertices. -/
noncomputable def siteLaw (p : I) : Measure (Positive → Bool) :=
  Measure.infinitePi (fun _ : Positive => coin p)

private instance (p : I) : IsProbabilityMeasure (siteLaw p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : Positive => coin p)))

private def restrictSites (s : ℕ → Bool) (x : Positive) : Bool := s x.val

private theorem measurable_restrictSites : Measurable restrictSites :=
  Measurable.of_eval fun x => measurable_pi_apply x.val

private theorem map_restrictSites (p : I) : (law p).map restrictSites = siteLaw p :=
  Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective

private def upSites (s : Positive → Bool) : Set ℕ :=
  {x | ∃ hx : x ∈ P, s ⟨x, hx⟩ = true}

private theorem set_step (s : Positive → Bool) (x : Positive) :
    T (upSites s) x.val = step (s x) x.val := by
  classical
  have hm : x.val ∈ upSites s ↔ s x = true := by
    constructor
    · rintro ⟨hx, h⟩
      exact h
    · intro h
      exact ⟨x.property, h⟩
  unfold T step
  rw [if_congr hm rfl rfl]

/-- The restriction of Vasilyev's set map to the positive vertices. -/
noncomputable def positiveSiteMap (s : Positive → Bool) (x : Positive) : Positive :=
  ⟨T (upSites s) x.val, by rw [set_step]; exact step_pos _ x.property⟩

private theorem positiveOrbit_eq (s : ℕ → Bool) (x : Positive) (n : ℕ) :
    ((positiveSiteMap (restrictSites s))^[n] x).val = siteOrbit s x.val n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', siteOrbit_succ]
    change T (upSites (restrictSites s)) _ = _
    rw [set_step]
    change step (s _) _ = step (s (siteOrbit s x.val n)) (siteOrbit s x.val n)
    rw [ih]

private theorem measurable_positiveOrbit (x : Positive) (n : ℕ) :
    Measurable (fun s : Positive → Bool => ((positiveSiteMap s)^[n] x).val) := by
  have h (n : ℕ) : Measurable (fun s : Positive → Bool => (positiveSiteMap s)^[n] x) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      have hm : Measurable (fun sx : (Positive → Bool) × Positive =>
          positiveSiteMap sx.1 sx.2) := by
        apply measurable_from_prod_countable_left
        intro y
        have he (s : Positive → Bool) :
          positiveSiteMap s y = ⟨step (s y) y.val, step_pos _ y.property⟩ :=
        Subtype.ext (set_step s y)
        simp only [he]
        exact (Measurable.of_discrete (f := fun b : Bool =>
            (⟨step b y.val, step_pos b y.property⟩ : Positive))).comp (measurable_pi_apply y)
      exact hm.comp (measurable_id.prodMk ih)
  exact measurable_subtype_coe.comp (h n)

/-- For fixed supercritical Bernoulli parameter, divergence becomes probable at large starts. -/
theorem divergence_probability_tendsto_one (p : I) (hp : Real.log 2 / Real.log 3 < (p : ℝ)) :
    Tendsto (fun x : ℕ => siteLaw p {s |
      Tendsto (fun n => ((positiveSiteMap s)^[n] ⟨x+1, Nat.succ_pos x⟩).val) atTop atTop})
      atTop (𝓝 1) := by
  let event (x : ℕ) : Set (Positive → Bool) :=
    {s | Tendsto (fun n => ((positiveSiteMap s)^[n] ⟨x+1, Nat.succ_pos x⟩).val) atTop atTop}
  have hevent (x : ℕ) : MeasurableSet (event x) :=
    measurableSet_tendsto atTop (measurable_positiveOrbit ⟨x+1, Nat.succ_pos x⟩)
  have hle (x : ℕ) : siteLaw p (event x)ᶜ ≤
      law p {s | ¬ Function.Injective (siteOrbit s (x+1))} := by
    rw [← map_restrictSites, Measure.map_apply measurable_restrictSites (hevent x).compl]
    apply measure_mono
    intro s hs hi
    apply hs
    change Tendsto (fun n => ((positiveSiteMap (restrictSites s))^[n]
      ⟨x+1, Nat.succ_pos x⟩).val) atTop atTop
    simpa only [positiveOrbit_eq] using hi.nat_tendsto_atTop
  have hzero : Tendsto (fun x => siteLaw p (event x)ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((repeat_probability_tendsto_zero p hp).comp (tendsto_add_atTop_nat 1))
      (fun _ => zero_le) hle
  have ht : Tendsto (fun x => 1 - siteLaw p (event x)ᶜ) atTop (𝓝 1) := by
    simpa only [tsub_zero, Function.comp_def] using
      ((ENNReal.continuous_sub_left (a := 1) ENNReal.one_ne_top).tendsto 0).comp hzero
  refine ht.congr fun x => ?_
  rw [← prob_compl_eq_one_sub (hevent x).compl, compl_compl]

/-- Vasilyev, arXiv:2611.20344v2, Question 7.8, including the all-up endpoint. -/
theorem result (p : I) (hp : Real.log 2 / Real.log 3 < (p : ℝ)) :
    siteLaw p {s | ∃ x : Positive,
      Tendsto (fun n => ((positiveSiteMap s)^[n] x).val) atTop atTop} = 1 := by
  apply le_antisymm prob_le_one
  refine le_of_tendsto_of_tendsto (divergence_probability_tendsto_one p hp)
    tendsto_const_nhds (Eventually.of_forall fun x =>
      measure_mono fun _ hs => ⟨⟨x + 1, Nat.succ_pos x⟩, hs⟩)

end D5.S1.Dynamics.Recurrence.VasilyevRandomDivergence

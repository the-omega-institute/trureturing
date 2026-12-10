/- GID: D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/OptimalDecoder
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/OptimalDecoder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An exact decoder attains the minimal extended mean of 4351/4032 independent frame draws. -/

import D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling.PrefixModel
import D5.S3.Arith.FibonacciAtomic.Dyadic.WhiteboxDyadicPrefixTail
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

noncomputable def optimalTail (d : ℕ) : ℝ := (remaining d : ℝ)/(radix : ℝ)^d

private theorem tail_shift (d : ℕ) :
    optimalTail (d+2) = (4/(64:ℝ)^2) * ((1:ℝ)/64)^d := by
  unfold optimalTail
  rw [remaining_eq, if_neg (by omega), if_neg (by omega)]
  change (4:ℝ)/64^(d+2) = _
  rw [pow_add, one_div, inv_pow, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div]

private theorem optimal_tail_summable : Summable optimalTail := by
  apply (summable_nat_add_iff 2).1
  simp_rw [tail_shift]
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)).mul_left _

/-- The exact lower envelope for unresolved-prefix probabilities sums
to the optimal mean in uniform 64-way frame draws. -/
private theorem optimal_mean_value : (∑' d : ℕ, optimalTail d) = (4351:ℝ)/4032 := by
  rw [← optimal_tail_summable.sum_add_tsum_nat_add 2]
  simp_rw [tail_shift]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)]
  norm_num [Finset.sum_range_succ, optimalTail, remaining_eq, radix]

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

open Filter
open scoped BigOperators Topology

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

structure Decoder where
  read : (d : ℕ) → Prefix d → Option (Fin 10)
  persistent : ∀ d p a i, read d p = some i → read (d+1) (appendAddress d (p,a)) = some i

noncomputable def probability {d : ℕ} (read : Prefix d → Option (Fin 10))
    (label : Option (Fin 10)) : ℝ :=
  (outputCount read label : ℝ)/(radix:ℝ)^d

noncomputable def targetMass (i : Fin 10) : ℝ :=
  (D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader.targetMass i : ℝ)

private theorem targetMass_ratio (i : Fin 10) :
    targetMass i = (multiplicity i : ℝ) / (denom : ℝ) := by
  simp [targetMass, denom, D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader.targetMass]

def IsExact (D : Decoder) : Prop :=
  ∀ i, Tendsto (fun d => probability (D.read d) (some i)) atTop (𝓝 (targetMass i))

noncomputable def attainingDecoder : Decoder := ⟨decode,decode_persistent⟩

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

open Filter
open scoped BigOperators Topology

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

private theorem vanishing_inverse :
    Tendsto (fun d : ℕ => 1/(radix:ℝ)^d) atTop (𝓝 0) := by
  simpa only [one_div, inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ (radix:ℝ)⁻¹)
      (by norm_num))

private theorem realizing_target : IsExact attainingDecoder := by
  intro i
  have lower (d : ℕ) :
      targetMass i - 1/(radix:ℝ)^d ≤ probability (attainingDecoder.read d) (some i) := by
    have h : radix^d*multiplicity i < denom*(resolved d i+1) :=
      Nat.lt_mul_div_succ _ (by decide)
    have h' : (radix:ℝ)^d * (multiplicity i:ℝ) <
        (denom:ℝ) * ((resolved d i:ℝ)+1) := by exact_mod_cast h
    change targetMass i - 1/(radix:ℝ)^d ≤ probability (decode d) (some i)
    rw [targetMass_ratio]
    unfold probability
    rw [attaining_resolved_count]
    have hd : 0 < (denom:ℝ) := by norm_num
    have hp : 0 < (radix:ℝ)^d := by positivity
    apply sub_le_iff_le_add.mpr
    rw [← add_div]
    apply (div_le_div_iff₀ hd hp).mpr
    exact (by simpa [mul_comm] using h'.le)
  have upper (d : ℕ) :
      probability (attainingDecoder.read d) (some i) ≤ targetMass i := by
    change probability (decode d) (some i) ≤ targetMass i
    rw [targetMass_ratio]
    unfold probability
    rw [attaining_resolved_count]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : 0 < (denom:ℝ))).mpr
    rw [mul_comm (multiplicity i : ℝ)]
    exact_mod_cast (Nat.div_mul_le_self (radix^d*multiplicity i) denom)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds lower upper
  simpa only [sub_zero] using tendsto_const_nhds.sub vanishing_inverse

noncomputable def remainingMass (D : Decoder) (d : ℕ) : ℝ := probability (D.read d) none

noncomputable section

open D5.S3.Arith.FibonacciAtomic.Dyadic.WhiteboxDyadicPrefixTail
open D5.S0.Tower.DBonacci.TerminalSampling (Tape fairTape)
open MeasureTheory
open scoped ENNReal

private def addressBits : (Fin 6 → Bool) ≃ Address :=
  (Equiv.arrowCongr (Equiv.refl (Fin 6)) (Fintype.equivOfCardEq (by decide) : Bool ≃ Fin 2)).trans
    (finFunctionFinEquiv.trans (finCongr (by decide)))

/-- Frame words and packed numerical prefix coordinates use the same final-digit split. -/
private def pack : (d : ℕ) → (Fin d → Address) ≃ Prefix d
  | 0 => Fintype.equivOfCardEq (by simp)
  | d+1 => (Fin.succFunEquiv Address d).trans
      (((pack d).prodCongr (Equiv.refl Address)).trans (appendAddress d))

/-- Take the complete blocks of six bits in order. -/
private def frames (n d : ℕ) (fits : d*6 ≤ n) (w : Fin n → Bool) : Fin d → Address :=
  fun i => addressBits fun j => w ⟨i.val*6+j.val, by omega⟩

private def framePrefix (n d : ℕ) (fits : d*6 ≤ n) (w : Fin n → Bool) : Prefix d :=
  pack d (frames n d fits w)

private theorem framePrefix_extend (n d : ℕ) (fits : (d+1)*6 ≤ n) (w : Fin n → Bool) :
    framePrefix n (d+1) fits w = appendAddress d
      (framePrefix n d (by omega) w, frames n (d+1) fits w (Fin.last d)) := by
  rfl

/-- At a complete-frame depth, packing all bits is a bijection. -/
private def exactPrefix (d : ℕ) : (Fin (d*6) → Bool) ≃ Prefix d :=
  (Equiv.arrowCongr (finProdFinEquiv.symm : Fin (d*6) ≃ Fin d × Fin 6) (Equiv.refl Bool)).trans
    ((Equiv.curry (Fin d) (Fin 6) Bool).trans
      ((Equiv.arrowCongr (Equiv.refl (Fin d)) addressBits).trans (pack d)))

private theorem exactPrefix_apply (d : ℕ) (w : Fin (d*6) → Bool) :
    exactPrefix d w = framePrefix (d*6) d le_rfl w := by
  unfold exactPrefix framePrefix
  apply congrArg (pack d)
  funext i
  apply congrArg addressBits
  funext j
  change w (finProdFinEquiv (i,j)) = w ⟨i.val*6+j.val, by omega⟩
  congr 1
  apply Fin.ext
  exact Nat.add_comm j.val (6*i.val) |>.trans (congrArg (· + j.val) (Nat.mul_comm 6 i.val))

/-- A partial frame has no effect until all six of its bits have been read. -/
private def observe (D : Decoder) (n : ℕ) (w : Fin n → Bool) : Option (Fin 10) :=
  D.read (n/6) (framePrefix n (n/6) (Nat.div_mul_le_self n 6) w)

private theorem persistentFrames (D : Decoder) {n d e : ℕ} (hde : d ≤ e)
    (fits : e*6 ≤ n) (w : Fin n → Bool) (i : Fin 10)
    (h : D.read d (framePrefix n d (by omega) w) = some i) :
    D.read e (framePrefix n e fits w) = some i := by
  induction e, hde using Nat.le_induction with
  | base => exact h
  | succ e le ih =>
    rw [framePrefix_extend]
    exact D.persistent e _ _ i (ih (by omega) h)

private theorem observe_persistent (D : Decoder) (n m : ℕ) (hnm : n ≤ m)
    (w : Fin m → Bool) (i : Fin 10)
    (h : observe D n (fun j => w ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩) = some i) :
    observe D m w = some i := by
  unfold observe at h ⊢
  exact persistentFrames D (Nat.div_le_div_right hnm) (Nat.div_mul_le_self m 6) w i h

private theorem observe_complete (D : Decoder) (d : ℕ) (w : Fin (d*6) → Bool) :
    observe D (d*6) w = D.read d (exactPrefix d w) := by
  rw [exactPrefix_apply]
  unfold observe
  have agree (e : ℕ) (fits : e*6 ≤ d*6) (same : e = d) :
      D.read e (framePrefix (d*6) e fits w) =
        D.read d (framePrefix (d*6) d le_rfl w) := by
    subst e
    rfl
  exact agree _ _ (Nat.mul_div_cancel _ (by decide))

private theorem complete_count (D : Decoder) (d : ℕ) (label : Option (Fin 10)) :
    (Finset.univ.filter fun w => observe D (d*6) w = label).card =
      outputCount (D.read d) label := by
  classical
  change (Finset.univ.filter fun w => observe D (d*6) w = label).card =
    Fintype.card {p // D.read d p = label}
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  exact (exactPrefix d).subtypeEquiv (fun w => by rw [observe_complete])

/-- The event of having returned the label at a given completed-frame count. -/
private def completed (D : Decoder) (d : ℕ) (label : Fin 10) : Set (ℕ → Bool) :=
  {t | observe D (d*6) (fun j => t j.val) = some label}

private theorem completed_mono (D : Decoder) (label : Fin 10) :
    Monotone (fun d => completed D d label) := by
  intro d e h t emit
  exact observe_persistent D (d*6) (e*6) (Nat.mul_le_mul_right 6 h)
    (fun j => t j.val) label emit

private theorem eventual_complete (D : Decoder) (t : ℕ → Bool) (label : Fin 10) :
    (∃ n, observe D n (fun j => t j.val) = some label) ↔
      t ∈ ⋃ d : ℕ, completed D d label := by
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n,emit⟩
    refine ⟨n,?_⟩
    exact observe_persistent D n (n*6) (by omega) (fun j => t j.val) label emit
  · rintro ⟨d,emit⟩
    exact ⟨d*6,emit⟩

private theorem completed_disjoint (D : Decoder) (i j : Fin 10) (ne : i ≠ j) :
    Disjoint (⋃ d : ℕ, completed D d i) (⋃ d : ℕ, completed D d j) := by
  rw [Set.disjoint_left]
  intro t hi hj
  obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hi
  obtain ⟨e,he⟩ := Set.mem_iUnion.mp hj
  have left := completed_mono D i (le_max_left d e) hd
  have right := completed_mono D j (le_max_right d e) he
  exact ne (Option.some.inj (left.symm.trans right))

open scoped BigOperators

private theorem frame_power_real (d : ℕ) : (2 : ℝ)^(d*6) = (radix : ℝ)^d := by
  rw [mul_comm d 6,pow_mul]
  norm_num [radix]

private theorem bit_floor_is_frame_count (d : ℕ) (i : Fin 10) :
    ⌊(2 : ℝ)^(d*6)*targetMass i⌋ = (resolved d i : ℤ) := by
  rw [frame_power_real,targetMass_ratio, ← mul_div_assoc, ← Nat.cast_pow, ← Nat.cast_mul,
    Int.floor_div_natCast, Int.floor_natCast]
  exact Int.ofNat_ediv_ofNat

private theorem cast_pending_count (d : ℕ) (bounds : (∑ i, resolved d i) ≤ radix^d) :
    (2 : ℝ)^(d*6) - (∑ i, (⌊(2 : ℝ)^(d*6)*targetMass i⌋ : ℤ)) = (remaining d : ℝ) := by
  simp only [Int.cast_sum, bit_floor_is_frame_count, Int.cast_natCast]
  simp only [frame_power_real, remaining, Nat.cast_sub bounds, Nat.cast_pow, Nat.cast_sum]

open scoped BigOperators Topology ENNReal

private theorem complete_event_measure (D : Decoder) (d : ℕ) (label : Option (Fin 10)) :
    MeasurableSet { t : Tape | observe D (d*6) (readPrefix (d*6) t) = label } ∧
      (fairTape { t : Tape | observe D (d*6) (readPrefix (d*6) t) = label }).toReal =
        probability (D.read d) label := by
  obtain ⟨measurable, measure⟩ := finite_event (d*6) (observe D (d*6)) label
  refine ⟨measurable,?_⟩
  have count : layerCount (d*6) (observe D (d*6)) label = outputCount (D.read d) label := by
    unfold layerCount
    classical
    trans (Finset.univ.filter fun w => observe D (d*6) w = label).card
    · apply congrArg Finset.card
      ext w
      simp
    · exact complete_count D d label
  rw [measure, count]
  simp [probability, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    div_eq_mul_inv, inv_pow, frame_power_real]

private theorem exact_completed_measure (D : Decoder) (hD : IsExact D) (i : Fin 10) :
    (fairTape (⋃ d, completed D d i)).toReal = targetMass i := by
  have raw := tendsto_measure_iUnion_atTop (μ := fairTape) (completed_mono D i)
  have finite : fairTape (⋃ d, completed D d i) ≠ ∞ := measure_ne_top _ _
  have real := (ENNReal.tendsto_toReal finite).comp raw
  have sequence : (fun d => (fairTape (completed D d i)).toReal) =
      (fun d => probability (D.read d) (some i)) := by
    funext d
    exact (complete_event_measure D d (some i)).2
  change Tendsto (fun d => (fairTape (completed D d i)).toReal) atTop
    (𝓝 (fairTape (⋃ d, completed D d i)).toReal) at real
  rw [sequence] at real
  exact tendsto_nhds_unique real (hD i)

private theorem target_unit_mass : ∑ i, targetMass i = 1 := by
  simp_rw [targetMass_ratio]
  rw [← Finset.sum_div, ← Nat.cast_sum, mass_count]
  norm_num [denom]

private theorem emits_full (D : Decoder) (hD : IsExact D) :
    ∀ᵐ t ∂fairTape, ∃ n i, observe D n (readPrefix n t) = some i := by
  let all : Set Tape := ⋃ i : Fin 10, ⋃ d, completed D d i
  have measurable (i : Fin 10) : MeasurableSet (⋃ d, completed D d i) :=
    MeasurableSet.iUnion fun d => (complete_event_measure D d (some i)).1
  have allMeasurable : MeasurableSet all := MeasurableSet.iUnion measurable
  have full : fairTape all = 1 := by
    rw [← ENNReal.toReal_eq_one_iff]
    unfold all
    rw [measure_iUnion (completed_disjoint D) measurable, tsum_fintype,
      ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
    simp_rw [exact_completed_measure D hD]
    exact target_unit_mass
  have ae : ∀ᵐ t ∂fairTape, t ∈ all := by
    rw [ae_iff]
    change fairTape allᶜ = 0
    rw [measure_compl allMeasurable (measure_ne_top _ _), full, measure_univ, tsub_self]
  filter_upwards [ae] with t ht
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
  obtain ⟨n, hn⟩ := (eventual_complete D t i).mpr hi
  exact ⟨n,i,hn⟩

private def asFairSampler (D : Decoder) (hD : IsExact D) : PrefixSampler (Fin 10) :=
  ⟨observe D, observe_persistent D, emits_full D hD⟩

private theorem fair_label_law (D : Decoder) (hD : IsExact D) (i : Fin 10) :
    law (asFairSampler D hD) i = targetMass i := by
  have same : emitted (asFairSampler D hD) i = ⋃ d, completed D d i := by
    ext t
    exact eventual_complete D t i
  rw [law,same]
  exact exact_completed_measure D hD i

/-- The frozen dyadic cylinder bound, read at the end of each complete frame. -/
private theorem optimal_tail_lower (D : Decoder) (hD : IsExact D) (d : ℕ) :
    optimalTail d ≤ remainingMass D d := by
  have nonnegative : 0 ≤ optimalTail d := by
    unfold optimalTail
    positivity
  let sampler := asFairSampler D hD
  have exactLaw : law sampler = targetMass := funext (fair_label_law D hD)
  have tail := cylinder_tail_lower sampler (d*6)
  rw [exactLaw] at tail
  have scale :
      D5.S3.Arith.FibonacciAtomic.DyadicSupportLines.residual targetMass (d*6) /
          (2 : ℝ)^(d*6) = optimalTail d := by
    unfold D5.S3.Arith.FibonacciAtomic.DyadicSupportLines.residual
    rw [cast_pending_count d (resolved_sum_le d), frame_power_real]
    rfl
  rw [scale] at tail
  have real := ENNReal.toReal_mono (measure_ne_top _ _) tail
  rw [ENNReal.toReal_ofReal nonnegative] at real
  change optimalTail d ≤
    (fairTape {t : Tape | observe D (d*6) (readPrefix (d*6) t) = none}).toReal at real
  rw [(complete_event_measure D d none).2] at real
  exact real

end

private theorem attaining_tail (d : ℕ) : remainingMass attainingDecoder d = optimalTail d := by
  unfold remainingMass probability optimalTail
  change (outputCount (decode d) none : ℝ)/(radix:ℝ)^d = _
  rw [attaining_remaining_count]

private theorem attaining_terminates :
    Tendsto (remainingMass attainingDecoder) atTop (𝓝 0) := by
  have eq : remainingMass attainingDecoder = optimalTail := funext attaining_tail
  rw [eq]
  exact optimal_tail_summable.tendsto_atTop_zero

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

open scoped ENNReal BigOperators

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

/-- The expected number of frames from the survival probabilities. The
extended value also describes exact decoders with infinite mean. -/
noncomputable def expectedFrames (D : Decoder) : ℝ≥0∞ :=
  ∑' d : ℕ, ENNReal.ofReal (remainingMass D d)

private theorem optimal_tail_nonnegative (d : ℕ) : 0 ≤ optimalTail d := by
  unfold optimalTail
  positivity

private theorem expectedFrames_minimum (D : Decoder) (exact : IsExact D) :
    ENNReal.ofReal (4351/4032) ≤ expectedFrames D := by
  rw [← optimal_mean_value,
    ENNReal.ofReal_tsum_of_nonneg optimal_tail_nonnegative optimal_tail_summable]
  exact ENNReal.tsum_le_tsum fun d => ENNReal.ofReal_le_ofReal (optimal_tail_lower D exact d)

private theorem expectedFrames_attained : expectedFrames attainingDecoder = ENNReal.ofReal (4351/4032) := by
  unfold expectedFrames
  simp_rw [attaining_tail]
  rw [← ENNReal.ofReal_tsum_of_nonneg optimal_tail_nonnegative optimal_tail_summable,
    optimal_mean_value]

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

/-- An exact almost-surely terminating decoder attains the minimum mean. -/
theorem optimal_exact_sampler :
    ∃ D : Decoder, IsExact D ∧
      Tendsto (remainingMass D) atTop (𝓝 0) ∧
      (∀ d, remainingMass D d = optimalTail d) ∧
      expectedFrames D = ENNReal.ofReal (4351/4032) ∧
      ∀ other : Decoder, IsExact other →
        (∀ d, remainingMass D d ≤ remainingMass other d) ∧
        expectedFrames D ≤ expectedFrames other := by
  refine ⟨attainingDecoder, realizing_target, attaining_terminates,
    attaining_tail, expectedFrames_attained, ?_⟩
  intro other exact
  refine ⟨fun d => (attaining_tail d).trans_le (optimal_tail_lower other exact d), ?_⟩
  rw [expectedFrames_attained]
  exact expectedFrames_minimum other exact

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

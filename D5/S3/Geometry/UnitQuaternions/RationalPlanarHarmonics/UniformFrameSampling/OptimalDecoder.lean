/- GID: D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/OptimalDecoder
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/OptimalDecoder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An exact decoder attains the minimal extended mean of 4351/4032 independent frame draws. -/

import D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling.PrefixModel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

noncomputable def optimalTail (d : ℕ) : ℝ := (remaining d : ℝ)/(radix : ℝ)^d

private theorem tail_shift (d : ℕ) :
    optimalTail (d+2) = (4/(64:ℝ)^2) * ((1:ℝ)/64)^d := by
  unfold optimalTail
  rw [remaining_after_two]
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
  norm_num [Finset.sum_range_succ, optimalTail, remaining_zero, remaining_one, radix]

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

noncomputable def targetMass (i : Fin 10) : ℝ := (multiplicity i : ℝ)/(denom:ℝ)

def IsExact (D : Decoder) : Prop :=
  ∀ i, Tendsto (fun d => probability (D.read d) (some i)) atTop (𝓝 (targetMass i))

noncomputable def attainingDecoder : Decoder := ⟨decode,decode_persistent⟩

private theorem prefix_mass_monotone (D : Decoder) (i : Fin 10) :
    Monotone (fun d => probability (D.read d) (some i)) := by
  apply monotone_nat_of_le_succ
  intro d
  have fiber : {p : Prefix d // D.read d p = some i} × Address ↪
      {p : Prefix (d+1) // D.read (d+1) p = some i} :=
    ⟨(fun t => ⟨appendAddress d (t.1.1,t.2), D.persistent d t.1.1 t.2 i t.1.2⟩),
      by
        rintro ⟨a,l⟩ ⟨b,r⟩ h
        have core := (appendAddress d).injective (congrArg Subtype.val h)
        have parent_eq := congrArg (fun pair : Prefix d × Address => pair.1) core
        have address := congrArg (fun pair : Prefix d × Address => pair.2) core
        exact Prod.ext (Subtype.ext parent_eq) address⟩
  have naturals := Fintype.card_le_of_embedding fiber
  simp only [Fintype.card_prod,Fintype.card_fin] at naturals
  change outputCount (D.read d) (some i) * radix ≤ outputCount (D.read (d+1)) (some i) at naturals
  have real : (outputCount (D.read d) (some i) : ℝ) * radix ≤
      (outputCount (D.read (d+1)) (some i) : ℝ) := by exact_mod_cast naturals
  have pos : 0 < (radix:ℝ)^d := by positivity
  have nz : (radix:ℝ) ≠ 0 := by norm_num [radix]
  unfold probability
  rw [pow_succ]
  calc
    _ = ((outputCount (D.read d) (some i) : ℝ) * radix)/((radix:ℝ)^d * radix) := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right real (by positivity)

private theorem exact_prefix_mass_le (D : Decoder) (hD : IsExact D) (d : ℕ) (i : Fin 10) :
    probability (D.read d) (some i) ≤ targetMass i := by
  apply ge_of_tendsto (hD i)
  exact eventually_atTop.2 ⟨d, fun n h => prefix_mass_monotone D i h⟩

private theorem exact_prefix_count_le (D : Decoder) (hD : IsExact D) (d : ℕ) (i : Fin 10) :
    outputCount (D.read d) (some i) ≤ resolved d i := by
  have bound := exact_prefix_mass_le D hD d i
  unfold probability targetMass at bound
  have hd : 0 < (denom:ℝ) := by norm_num [denom]
  have hp : 0 < (radix:ℝ)^d := by positivity
  have h := (div_le_div_iff₀ hp hd).mp bound
  unfold resolved
  apply (Nat.le_div_iff_mul_le (by decide : 0 < denom)).2
  exact_mod_cast (show _ ≤ (radix:ℝ)^d * multiplicity i from h.trans_eq (mul_comm _ _))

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
    unfold targetMass probability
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
    unfold probability targetMass
    rw [attaining_resolved_count]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : 0 < (denom:ℝ))).mpr
    rw [mul_comm (multiplicity i : ℝ)]
    exact_mod_cast (Nat.div_mul_le_self (radix^d*multiplicity i) denom)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds lower upper
  simpa only [sub_zero] using tendsto_const_nhds.sub vanishing_inverse

private theorem output_count_total {d : ℕ} (read : Prefix d → Option (Fin 10)) :
    (∑ i, outputCount read (some i)) + outputCount read none = radix^d := by
  have parts := Fintype.card_congr (Equiv.sigmaFiberEquiv read)
  rw [Fintype.card_sigma, Fintype.card_fin] at parts
  simpa [outputCount, Fintype.sum_option, add_comm] using parts

noncomputable def remainingMass (D : Decoder) (d : ℕ) : ℝ := probability (D.read d) none

private theorem optimal_tail_lower (D : Decoder) (hD : IsExact D) (d : ℕ) :
    optimalTail d ≤ remainingMass D d := by
  have sum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => exact_prefix_count_le D hD d i)
  have total := output_count_total (D.read d)
  have nat : remaining d ≤ outputCount (D.read d) none := by
    unfold remaining
    omega
  unfold remainingMass probability optimalTail
  exact div_le_div_of_nonneg_right (by exact_mod_cast nat) (by positivity)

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
      expectedFrames D = ENNReal.ofReal (4351/4032) ∧
      ∀ other : Decoder, IsExact other → expectedFrames D ≤ expectedFrames other := by
  refine ⟨attainingDecoder, realizing_target, attaining_terminates, expectedFrames_attained, ?_⟩
  intro other exact
  rw [expectedFrames_attained]
  exact expectedFrames_minimum other exact

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

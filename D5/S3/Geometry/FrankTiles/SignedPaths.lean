/- GID: D5/S3/Geometry/FrankTiles/SignedPaths
   generality: I
   mirror-B: D5/B/S3/Geometry/FrankTiles/SignedPaths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed digit paths and the Euclidean Frostman lower bound from prefix control. -/

import D5.S3.Geometry.FrankTiles.PrefixGeometry
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Signed digit paths and the Euclidean Frostman lower bound from prefix control. -/

section

set_option autoImplicit false

open scoped BigOperators Topology
open Filter

namespace FrankContact

open FrankAbsorption

noncomputable section

abbrev DigitStream := ℕ → Digit

/-- The two chronological words read from the first `n` edges. -/
def streamPrefix (n : ℕ) (w : DigitStream × DigitStream) : Prefix n :=
  (fun i => w.1 i, fun i => w.2 i)

private theorem prefixValue_stream_succ (k n : ℕ) (w : DigitStream) :
    prefixValue k (fun i : Fin (n + 1) => w i) =
      3 * prefixValue k (fun i : Fin n => w i) + digitValue k (w n) := by
  unfold prefixValue wordValue ternaryValue
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.rev_succ, Fin.rev_zero, Fin.val_last, Fin.val_castSucc, Fin.val_zero,
    Fin.val_succ, pow_zero, one_mul, pow_succ']
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The actual forward recurrence on consecutive initial segments. -/
theorem prefixEnd_stream_succ (k : ℕ) (s : ℤ) (n : ℕ) (w : DigitStream × DigitStream) :
    prefixEnd k s (streamPrefix (n + 1) w) =
      forwardDisplacement k (prefixEnd k s (streamPrefix n w)) (w.2 n) (w.1 n) := by
  simp only [prefixEnd, streamPrefix, prefixValue_stream_succ, forwardDisplacement, pow_succ]
  ring

/-- Infinite paths in the signed forward graph restricted to `states`.
Each successive state is reconstructed from the corresponding pair of words. -/
def SignedPath (k : ℕ) (s : ℤ) (states : Finset ℤ) :=
  {w : DigitStream × DigitStream // ∀ n : ℕ, prefixEnd k s (streamPrefix n w) ∈ states}

instance (k : ℕ) (s : ℤ) (states : Finset ℤ) : TopologicalSpace (SignedPath k s states) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

instance (k : ℕ) (s : ℤ) (states : Finset ℤ) : MeasurableSpace (SignedPath k s states) :=
  inferInstanceAs (MeasurableSpace (Subtype _))

instance (k : ℕ) (s : ℤ) (states : Finset ℤ) : BorelSpace (SignedPath k s states) :=
  inferInstanceAs (BorelSpace (Subtype _))

def pathPrefix {k : ℕ} {s : ℤ} {states : Finset ℤ} (n : ℕ)
    (w : SignedPath k s states) : Prefix n :=
  streamPrefix n w.val

private theorem pathPrefix_end_mem {k : ℕ} {s : ℤ} {states : Finset ℤ} (n : ℕ)
    (w : SignedPath k s states) : prefixEnd k s (pathPrefix n w) ∈ states :=
  w.property n

theorem continuous_streamPrefix (n : ℕ) :
    Continuous (streamPrefix n) := by
  exact (continuous_pi fun i : Fin n => (continuous_apply (i : ℕ)).comp continuous_fst).prodMk
    (continuous_pi fun i : Fin n => (continuous_apply (i : ℕ)).comp continuous_snd)

/-- A symbolic cylinder is a set of paths carrying a fixed pair of labels. -/
def pathCylinder (k : ℕ) (s : ℤ) (states : Finset ℤ) {n : ℕ} (p : Prefix n) :
    Set (SignedPath k s states) :=
  {w | pathPrefix n w = p}

theorem measurableSet_pathCylinder (k : ℕ) (s : ℤ) (states : Finset ℤ) {n : ℕ}
    (p : Prefix n) : MeasurableSet (pathCylinder k s states p) := by
  have h : Continuous (pathPrefix n : SignedPath k s states → Prefix n) :=
    (continuous_streamPrefix n).comp continuous_subtype_val
  exact h.measurable (measurableSet_singleton p)

def pathPoint {k : ℕ} {s : ℤ} {states : Finset ℤ} (w : SignedPath k s states) : ℝ :=
  expansion k w.val.1

private def term (k : ℕ) (w : DigitStream) (i : ℕ) : ℝ :=
  (digitValue k (w i) : ℝ) * (1 / 3 : ℝ) ^ (i + 1)

private theorem term_bound (k : ℕ) (w : DigitStream) (i : ℕ) :
    ‖term k w i‖ ≤ ((modulus k : ℝ) + 1) * (1 / 3 : ℝ) ^ (i + 1) := by
  have hMInt : 0 ≤ modulus k := by unfold modulus; omega
  have hM : 0 ≤ (modulus k : ℝ) := by exact_mod_cast hMInt
  obtain ⟨h₀, h₁, h₂⟩ := digitValue_alphabet k
  have h : ‖(digitValue k (w i) : ℝ)‖ ≤ (modulus k : ℝ) + 1 := by
    generalize w i = d
    fin_cases d
    · change ‖(digitValue k 0 : ℝ)‖ ≤ _
      rw [h₀]
      simpa using hM.trans (le_add_of_nonneg_right (zero_le_one' ℝ))
    · change ‖(digitValue k 1 : ℝ)‖ ≤ _
      rw [h₁, Real.norm_eq_abs, abs_of_nonneg hM]
      exact le_add_of_nonneg_right (zero_le_one' ℝ)
    · change ‖(digitValue k 2 : ℝ)‖ ≤ _
      rw [h₂]
      norm_num
      exact hMInt
  rw [term, norm_mul, Real.norm_eq_abs ((1 / 3 : ℝ) ^ (i + 1)),
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

private theorem summable_term_bound (k : ℕ) :
    Summable (fun i : ℕ => ((modulus k : ℝ) + 1) * (1 / 3 : ℝ) ^ (i + 1)) := by
  simp only [pow_succ', ← mul_assoc]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private theorem summable_term (k : ℕ) (w : DigitStream) : Summable (term k w) :=
  (summable_term_bound k).of_norm_bounded (term_bound k w)

theorem measurable_pathPoint (k : ℕ) (s : ℤ) (states : Finset ℤ) :
    Measurable (@pathPoint k s states) := by
  have h : Continuous (@pathPoint k s states) :=
    (continuous_expansion k).comp (continuous_fst.comp continuous_subtype_val)
  exact h.measurable

private theorem prefixValue_div_eq_sum (k : ℕ) (w : DigitStream) (n : ℕ) :
    (prefixValue k (fun i : Fin n => w i) : ℝ) / (3 : ℝ) ^ n =
      ∑ i ∈ Finset.range n, term k w i := by
  induction n with
  | zero => simp [prefixValue, wordValue, ternaryValue]
  | succ n ih =>
    rw [prefixValue_stream_succ, Finset.sum_range_succ, ← ih, term]
    push_cast
    rw [pow_succ, one_div_pow, pow_succ]
    field_simp

/-- Exact digit-series splitting at the given chronological prefix. -/
theorem expansion_eq_prefix_add_tail (k : ℕ) (w : DigitStream) (n : ℕ) :
    expansion k w = ((prefixValue k (fun i : Fin n => w i) : ℝ) +
      expansion k (fun i => w (i + n))) / (3 : ℝ) ^ n := by
  change (∑' i : ℕ, term k w i) = (_ + ∑' i : ℕ, term k (fun j => w (j + n)) i) / _
  rw [← (summable_term k w).sum_add_tsum_nat_add n, ← prefixValue_div_eq_sum, add_div]
  have hterm (i : ℕ) : term k w (i + n) = term k (fun j => w (j + n)) i / (3 : ℝ) ^ n := by
    rw [term, term, show i + n + 1 = i + 1 + n by omega, pow_add]
    simp [inv_pow, div_eq_mul_inv, mul_assoc]
  simp_rw [hterm, tsum_div_const]

private theorem tendsto_prefixValue_div (k : ℕ) (w : DigitStream) :
    Tendsto (fun n : ℕ => (prefixValue k (fun i : Fin n => w i) : ℝ) / (3 : ℝ) ^ n)
      atTop (𝓝 (expansion k w)) := by
  simp_rw [prefixValue_div_eq_sum]
  exact (summable_term k w).hasSum.tendsto_sum_nat

/-- The signed states lie in a finite set, so the scaled terminal displacement tends
to zero. The coded points of the two words therefore differ by the initial state. -/
theorem expansions_of_path_sub {k : ℕ} {s : ℤ} {states : Finset ℤ}
    (w : SignedPath k s states) :
    expansion k w.val.1 - expansion k w.val.2 = (s : ℝ) := by
  let C : ℝ := ∑ t ∈ states, |(t : ℝ)|
  have hbound (n : ℕ) : |(prefixEnd k s (pathPrefix n w) : ℝ)| ≤ C :=
    Finset.single_le_sum (f := fun t : ℤ => |(t : ℝ)|)
      (fun t _ => abs_nonneg (t : ℝ)) (pathPrefix_end_mem n w)
  have hlim : Tendsto (fun n : ℕ => C * (1 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).const_mul C
  have hz : Tendsto (fun n : ℕ => (prefixEnd k s (pathPrefix n w) : ℝ) / (3 : ℝ) ^ n)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall fun n => ?_) hlim
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ n),
      one_div_pow, one_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hbound n)
      (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n))
  have heq (n : ℕ) : (s : ℝ) +
      (prefixValue k (fun i : Fin n => w.val.2 i) : ℝ) / (3 : ℝ) ^ n -
      (prefixValue k (fun i : Fin n => w.val.1 i) : ℝ) / (3 : ℝ) ^ n =
      (prefixEnd k s (pathPrefix n w) : ℝ) / (3 : ℝ) ^ n := by
    simp only [prefixEnd, pathPrefix, streamPrefix]
    push_cast
    field_simp
  have hlim' := ((tendsto_prefixValue_div k w.val.2).const_add (s : ℝ)).sub
    (tendsto_prefixValue_div k w.val.1)
  simp_rw [heq] at hlim'
  have h := tendsto_nhds_unique hlim' hz
  linarith

/-- A path projects into the image of the actual terminal overlap at every length. -/
private theorem pathPoint_mem_prefixImage {k : ℕ} {s : ℤ} {states : Finset ℤ}
    (w : SignedPath k s states) (n : ℕ) :
    pathPoint w ∈ prefixImage k s (pathPrefix n w) := by
  let a := expansion k (fun i => w.val.1 (i + n))
  let b := expansion k (fun i => w.val.2 (i + n))
  have ha := expansion_eq_prefix_add_tail k w.val.1 n
  have hb := expansion_eq_prefix_add_tail k w.val.2 n
  change expansion k w.val.1 = (_ + a) / _ at ha
  change expansion k w.val.2 = (_ + b) / _ at hb
  have ht : a - b = (prefixEnd k s (pathPrefix n w) : ℝ) := by
    have hz := expansions_of_path_sub w
    rw [ha, hb] at hz
    have hpow : (0 : ℝ) < 3 ^ n := by positivity
    rw [← sub_div, div_eq_iff hpow.ne'] at hz
    simp only [prefixEnd, pathPrefix, streamPrefix]
    push_cast
    nlinarith only [hz]
  refine ⟨a, ⟨⟨_, rfl⟩, ?_⟩, ha.symm⟩
  exact ⟨fun i => w.val.2 (i + n), by linarith only [ht]⟩

theorem pathPoint_mem_overlap {k : ℕ} {s : ℤ} {states : Finset ℤ}
    (w : SignedPath k s states) : pathPoint w ∈ overlap k s :=
  prefixImage_subset_overlap k s _ (pathPoint_mem_prefixImage w 0)

/-- Labels whose symbolic cylinders have real images meeting the test set. -/
private def enteringPathCylinders (k : ℕ) (s : ℤ) (states : Finset ℤ) (n : ℕ) (U : Set ℝ) :
    Finset (Prefix n) := by
  classical
  exact Finset.univ.filter fun p =>
    ((@pathPoint k s states) '' pathCylinder k s states p ∩ U).Nonempty

@[simp] private theorem mem_enteringPathCylinders (k : ℕ) (s : ℤ) (states : Finset ℤ)
    (n : ℕ) (U : Set ℝ) (p : Prefix n) :
    p ∈ enteringPathCylinders k s states n U ↔
      ((@pathPoint k s states) '' pathCylinder k s states p ∩ U).Nonempty := by
  classical
  simp [enteringPathCylinders]

/-- The same multiplicity bound applies to the actual images of symbolic cylinders,
including any coincidences between images of distinct prefixes. -/
private theorem pathCylinder_images_card_le (k : ℕ) (s : ℤ) (states : Finset ℤ) (n : ℕ)
    (U : Set ℝ) (hU : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 1 / (3 : ℝ) ^ n) :
    (enteringPathCylinders k s states n U).card ≤
      (⌊1 + Metric.diam (tile k)⌋₊ + 1) * states.card := by
  classical
  refine (Finset.card_le_card ?_).trans (enteringPrefixes_card_le k s n states U hU)
  intro p hp
  rcases ((mem_enteringPathCylinders ..).mp hp) with ⟨x, ⟨w, hw, rfl⟩, hx⟩
  change pathPrefix n w = p at hw
  subst p
  exact (mem_enteringPrefixes ..).mpr
    ⟨pathPrefix_end_mem n w, ⟨pathPoint w, pathPoint_mem_prefixImage w n, hx⟩⟩

end

end FrankContact

end

section

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

namespace FrankContact

noncomputable section

/-- The Euclidean length at generation `n`. -/
def levelScale (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((1 / 3 : ℝ) ^ n)

/-- The symbolic measure control required at every labelled cylinder. -/
def PrefixControlled {k : ℕ} {s : ℤ} {states : Finset ℤ}
    (μ : Measure (SignedPath k s states)) (C d : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (p : Prefix n), μ (pathCylinder k s states p) ≤ (C : ℝ≥0∞) * levelScale n ^ (d : ℝ)

private theorem levelScale_eq (n : ℕ) : levelScale n = ENNReal.ofReal (1 / (3 : ℝ) ^ n) := by
  rw [levelScale, one_div_pow]

/-- Every set of diameter at most one generation receives at most the
multiplicity bound times the maximal cylinder mass at that generation. -/
private theorem map_pathPoint_level_bound {k : ℕ} {s : ℤ} {states : Finset ℤ}
    {μ : Measure (SignedPath k s states)} {C d : ℝ≥0} (hμ : PrefixControlled μ C d)
    (n : ℕ) (U : Set ℝ) (hU : ediam U ≤ levelScale n) :
    (μ.map (@pathPoint k s states)) U ≤
      (((⌊1 + Metric.diam (tile k)⌋₊ + 1) * states.card : ℕ) : ℝ≥0∞) *
        ((C : ℝ≥0∞) * levelScale n ^ (d : ℝ)) := by
  classical
  let E := enteringPathCylinders k s states n (closure U)
  have hdist : ∀ x ∈ closure U, ∀ y ∈ closure U, dist x y ≤ 1 / (3 : ℝ) ^ n := by
    intro x hx y hy
    have hd := edist_le_of_ediam_le hx hy ((Metric.ediam_closure U).trans_le hU)
    rw [edist_dist, levelScale_eq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hd
    exact hd
  have hcover : (@pathPoint k s states) ⁻¹' closure U ⊆
      ⋃ p ∈ E, pathCylinder k s states p := by
    intro w hw
    have hE : pathPrefix n w ∈ E :=
      (mem_enteringPathCylinders ..).mpr ⟨pathPoint w, ⟨w, rfl, rfl⟩, hw⟩
    exact mem_iUnion₂.mpr ⟨pathPrefix n w, hE, rfl⟩
  calc
    (μ.map (@pathPoint k s states)) U ≤ (μ.map (@pathPoint k s states)) (closure U) :=
      measure_mono subset_closure
    _ = μ ((@pathPoint k s states) ⁻¹' closure U) :=
      Measure.map_apply (measurable_pathPoint k s states) isClosed_closure.measurableSet
    _ ≤ μ (⋃ p ∈ E, pathCylinder k s states p) := measure_mono hcover
    _ ≤ ∑ p ∈ E, μ (pathCylinder k s states p) := measure_biUnion_finset_le E _
    _ ≤ ∑ _p ∈ E, (C : ℝ≥0∞) * levelScale n ^ (d : ℝ) :=
      Finset.sum_le_sum fun p _ => hμ n p
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_left (Nat.cast_le.mpr (pathCylinder_images_card_le k s states n _ hdist)) _

private theorem exists_levelScale (δ : ℝ≥0∞) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ n : ℕ, δ ≤ levelScale n ∧ levelScale n ≤ 3 * δ := by
  have htop : δ ≠ ∞ := ne_of_lt (hδ1.trans_lt ENNReal.one_lt_top)
  have hreal : δ.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hδ1
  obtain ⟨n, hlt, hle⟩ := exists_nat_pow_near_of_lt_one
    (ENNReal.toReal_pos hδ.ne' htop) hreal (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1)
  refine ⟨n, ?_, ?_⟩
  · simpa only [ENNReal.ofReal_toReal htop, levelScale] using ENNReal.ofReal_le_ofReal hle
  · rw [pow_succ] at hlt
    have h : (1 / 3 : ℝ) ^ n ≤ 3 * δ.toReal := by linarith
    simpa [levelScale, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_toReal htop]
      using ENNReal.ofReal_le_ofReal h

/-- The coded measure has the Frostman estimate on all sets of diameter at most one. -/
private theorem map_pathPoint_frostman {k : ℕ} {s : ℤ} {states : Finset ℤ}
    {μ : Measure (SignedPath k s states)} {C d : ℝ≥0} (hd : 0 < d)
    (hμ : PrefixControlled μ C d) (U : Set ℝ) (hU : ediam U ≤ 1) :
    (μ.map (@pathPoint k s states)) U ≤
      ((((⌊1 + Metric.diam (tile k)⌋₊ + 1) * states.card : ℕ) : ℝ≥0∞) *
        (C : ℝ≥0∞) * (3 : ℝ≥0∞) ^ (d : ℝ)) * ediam U ^ (d : ℝ) := by
  let M : ℝ≥0∞ := (((⌊1 + Metric.diam (tile k)⌋₊ + 1) * states.card : ℕ) : ℝ≥0∞)
  by_cases hzero : ediam U = 0
  · have hlevel : Tendsto levelScale atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
      have h' := (ENNReal.continuous_ofReal.tendsto 0).comp h
      rw [ENNReal.ofReal_zero] at h'
      exact h'
    have hfinite : M * (C : ℝ≥0∞) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
    have hlim : Tendsto (fun n => M * (C : ℝ≥0∞) * levelScale n ^ (d : ℝ)) atTop (𝓝 0) :=
      (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hfinite (by exact_mod_cast hd)).comp hlevel
    have hz : (μ.map (@pathPoint k s states)) U ≤ 0 := by
      apply ge_of_tendsto hlim
      exact Eventually.of_forall fun n => by
        simpa only [mul_assoc, M] using map_pathPoint_level_bound hμ n U (hzero ▸ bot_le)
    exact hz.trans bot_le
  · obtain ⟨n, hn, hn'⟩ := exists_levelScale (ediam U) (pos_iff_ne_zero.mpr hzero) hU
    calc
      _ ≤ M * ((C : ℝ≥0∞) * levelScale n ^ (d : ℝ)) :=
        map_pathPoint_level_bound hμ n U hn
      _ ≤ M * ((C : ℝ≥0∞) * (3 * ediam U) ^ (d : ℝ)) :=
        mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow hn' d.coe_nonneg) _) _
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ d.coe_nonneg]; simp [M, mul_assoc]

/-- A prefix-controlled path probability gives the Hausdorff lower bound for the
original signed overlap. All projection and geometric estimates are derived. -/
private theorem le_dimH_overlap_of_prefixControlled {k : ℕ} {s : ℤ} {states : Finset ℤ}
    {μ : Measure (SignedPath k s states)} [IsProbabilityMeasure μ] {C d : ℝ≥0}
    (hμ : PrefixControlled μ C d) : (d : ℝ≥0∞) ≤ dimH (overlap k s) := by
  by_cases hd : d = 0
  · simp [hd]
  have hd' : 0 < d := pos_iff_ne_zero.mpr hd
  let ν := μ.map (@pathPoint k s states)
  let M : ℝ≥0∞ := (((⌊1 + Metric.diam (tile k)⌋₊ + 1) * states.card : ℕ) : ℝ≥0∞)
  let A : ℝ≥0∞ := 1 + M * (C : ℝ≥0∞) * (3 : ℝ≥0∞) ^ (d : ℝ)
  have hA : A ≠ 0 := (lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < 1) le_self_add).ne'
  have hA' : A ≠ ∞ := by
    refine (ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top) ?_⟩)
    exact ENNReal.rpow_ne_top_of_nonneg d.coe_nonneg (by norm_num)
  have hnorm : A⁻¹ • ν ≤ μH[(d : ℝ)] := by
    apply Measure.le_hausdorffMeasure _ _ 1 (by simp)
    intro U hU
    rw [Measure.smul_apply, smul_eq_mul]
    calc
      _ ≤ A⁻¹ * ((M * (C : ℝ≥0∞) * (3 : ℝ≥0∞) ^ (d : ℝ)) * ediam U ^ (d : ℝ)) :=
        mul_le_mul_right (map_pathPoint_frostman hd' hμ U hU) _
      _ ≤ A⁻¹ * (A * ediam U ^ (d : ℝ)) :=
        mul_le_mul_right (mul_le_mul_left le_add_self _) _
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hA hA', one_mul]
  have hfull : 1 ≤ ν (overlap k s) := by
    have hp : (@pathPoint k s states) ⁻¹' overlap k s = univ :=
      eq_univ_of_forall pathPoint_mem_overlap
    simpa [ν, hp] using Measure.le_map_apply (μ := μ)
      (measurable_pathPoint k s states).aemeasurable (overlap k s)
  apply le_dimH_of_hausdorffMeasure_ne_zero
  apply ne_of_gt
  calc
    0 < A⁻¹ := ENNReal.inv_pos.mpr hA'
    _ ≤ (A⁻¹ • ν) (overlap k s) := by
      simpa [Measure.smul_apply, smul_eq_mul] using mul_le_mul_right hfull A⁻¹
    _ ≤ μH[(d : ℝ)] (overlap k s) := hnorm _

/-- Express the same dimension bound in terms of the exponential rate at which
symbolic cylinder probabilities decay. -/
theorem le_dimH_overlap_of_exponential_cylinders {k : ℕ} {s : ℤ} {states : Finset ℤ}
    {μ : Measure (SignedPath k s states)} [IsProbabilityMeasure μ] {C : ℝ≥0}
    (rate : ℝ) (hrate : 1 ≤ rate)
    (hμ : ∀ (n : ℕ) (p : Prefix n),
      μ (pathCylinder k s states p) ≤ (C : ℝ≥0∞) * (ENNReal.ofReal rate)⁻¹ ^ n) :
    ENNReal.ofReal (Real.log rate / Real.log 3) ≤ dimH (overlap k s) := by
  have hratep : 0 < rate := zero_lt_one.trans_le hrate
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let d : ℝ≥0 := ⟨Real.log rate / Real.log 3, div_nonneg (Real.log_nonneg hrate) hlog.le⟩
  have hbase : (1 / 3 : ℝ) ^ (d : ℝ) = rate⁻¹ := by
    calc
      _ = Real.exp (-Real.log rate) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
          Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
          Real.log_one, zero_sub]
        congr 1
        change -Real.log 3 * (Real.log rate / Real.log 3) = -Real.log rate
        field_simp
      _ = _ := by rw [Real.exp_neg, Real.exp_log hratep]
  have hscale (n : ℕ) : levelScale n ^ (d : ℝ) = (ENNReal.ofReal rate)⁻¹ ^ n := by
    rw [levelScale, ENNReal.ofReal_rpow_of_nonneg (by positivity) d.coe_nonneg,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 3), mul_comm (n : ℝ),
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 3), hbase,
      ENNReal.ofReal_pow (inv_nonneg.mpr hratep.le), ENNReal.ofReal_inv_of_pos hratep]
  have hcontrol : PrefixControlled μ C d := fun n p => by
    rw [hscale]
    exact hμ n p
  change ENNReal.ofReal (d : ℝ) ≤ _
  rw [ENNReal.ofReal_coe_nnreal]
  exact le_dimH_overlap_of_prefixControlled hcontrol

end

end FrankContact

end

/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw
   mirror-E: none(waiver:symbolic-path-mixing)
   anchors: []
   utility: none
   digest: Full-support phase laws on two tuples with equal products. -/

import D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw
import D5.S3.Fourier.WeightedIntegerRelations
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Full-support phase laws on two tuples with equal products. -/

open MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal ComplexConjugate

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.SharedProductPhaseLaw

open StretchedPhaseLaw (average average_perm_conj)
open D5.S3.Fourier.WeightedIntegerRelations (quarter)

noncomputable section

private def wholeCircle : PositiveCompacts Circle :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

private def haar : Measure Circle := Measure.haarMeasure wholeCircle

private instance : IsProbabilityMeasure haar :=
  ⟨Measure.haarMeasure_self (K₀ := wholeCircle)⟩

private instance : haar.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure wholeCircle

private def phaseProduct (d : ℕ) : (Fin d → Circle) →* Circle where
  toFun z := ∏ i, z i
  map_one' := by simp
  map_mul' x y := Finset.prod_mul_distrib

private abbrev ProductOneTorus (d : ℕ) := (phaseProduct d).ker

@[simp] private theorem phase_product_one {d : ℕ} (z : ProductOneTorus d) :
    (∏ i, z.val i) = 1 := z.property

private instance (d : ℕ) : CompactSpace (ProductOneTorus d) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {z : Fin d → Circle | (∏ i, z i) = 1}
  exact isClosed_eq (continuous_finsetProd _ fun i _ => continuous_apply i) continuous_const

private instance (d : ℕ) : MeasurableSpace (ProductOneTorus d) := borel _
private instance (d : ℕ) : BorelSpace (ProductOneTorus d) := ⟨rfl⟩

private def torusWhole (d : ℕ) : PositiveCompacts (ProductOneTorus d) :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

private def torusHaar (d : ℕ) : Measure (ProductOneTorus d) :=
  Measure.haarMeasure (torusWhole d)

private instance (d : ℕ) : IsProbabilityMeasure (torusHaar d) :=
  ⟨Measure.haarMeasure_self (K₀ := torusWhole d)⟩

private instance (d : ℕ) : (torusHaar d).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure (torusWhole d)

private theorem circle_pow_surjective {d : ℕ} (hd : 0 < d) :
    Function.Surjective (fun u : Circle => u ^ d) := by
  intro z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine ⟨Circle.exp (t / d), ?_⟩
  change Circle.exp (t / d) ^ d = Circle.exp t
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀]
  exact_mod_cast hd.ne'

private def rootPhase (d : ℕ) : Circle := Circle.exp (2 * Real.pi / d)

private theorem rootPhase_primitive {d : ℕ} (hd : 0 < d) :
    IsPrimitiveRoot (rootPhase d : ℂ) d := by
  convert Complex.isPrimitiveRoot_exp d hd.ne' using 2
  rw [rootPhase, Circle.coe_exp]
  push_cast
  congr 1
  ring

private def rootScale (d : ℕ) (hd : 0 < d) : Circle :=
  (circle_pow_surjective hd (∏ i : Fin d, rootPhase d ^ i.val)⁻¹).choose

private theorem rootScale_pow (d : ℕ) (hd : 0 < d) :
    rootScale d hd ^ d = (∏ i : Fin d, rootPhase d ^ i.val)⁻¹ :=
  (circle_pow_surjective hd _).choose_spec

/-- A single scalar translates the entire root word into the product-one torus. -/
private def normalizedRootWord (d : ℕ) (hd : 0 < d) : ProductOneTorus d :=
  ⟨fun i => rootScale d hd * rootPhase d ^ i.val, by
    change (∏ i : Fin d, rootScale d hd * rootPhase d ^ i.val) = 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      rootScale_pow, inv_mul_cancel]⟩

private theorem normalizedRootWord_sum {d : ℕ} (hd : 1 < d) :
    (∑ i : Fin d, ((normalizedRootWord d (by omega)).val i : ℂ)) = 0 := by
  change (∑ i : Fin d, ((rootScale d _ * rootPhase d ^ i.val : Circle) : ℂ)) = 0
  simp only [Circle.coe_mul, Circle.coe_pow, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  rw [(rootPhase_primitive (by omega : 0 < d)).geom_sum_eq_zero hd, mul_zero]

private def permutedWord {d : ℕ} (word : ProductOneTorus d)
    (σ : Equiv.Perm (Fin d)) : ProductOneTorus d :=
  ⟨word.val ∘ σ, by
    change (∏ i, word.val (σ i)) = 1
    rw [Equiv.prod_comp (σ : Fin d ≃ Fin d), phase_product_one]⟩

/-- The pushforward of the equally weighted permutations of the labels. -/
private def permutationLaw {d : ℕ} (word : ProductOneTorus d) : Measure (ProductOneTorus d) :=
  ∑ σ : Equiv.Perm (Fin d),
    (Fintype.card (Equiv.Perm (Fin d)) : ℝ≥0∞)⁻¹ • Measure.dirac (permutedWord word σ)

private instance {d : ℕ} (word : ProductOneTorus d) : IsProbabilityMeasure (permutationLaw word) := by
  constructor
  simp only [permutationLaw, Measure.finsetSum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by positivity) (by finiteness)

private theorem integral_permutationLaw {d : ℕ} (word : ProductOneTorus d)
    (f : ProductOneTorus d → ℂ) :
    ∫ z, f z ∂permutationLaw word =
      average (fun σ : Equiv.Perm (Fin d) => f (permutedWord word σ)) := by
  rw [permutationLaw, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, ← Finset.mul_sum, average, div_eq_inv_mul]
  · intro σ _
    exact (integrable_dirac (by simp)).smul_measure (by finiteness)

/-- The conjugate pair readout, written using division on the unit circle. -/
private def phaseDifference {d : ℕ} (i j : Fin d) (z : Fin d → Circle) : ℂ :=
  ((z i / z j : Circle) : ℂ)

private theorem phaseDifference_eq {d : ℕ} (i j : Fin d) (z : Fin d → Circle) :
    phaseDifference i j z = (z i : ℂ) * conj (z j : ℂ) := by
  rw [phaseDifference, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

private theorem continuous_phaseDifference {d : ℕ} (i j : Fin d) :
    Continuous (phaseDifference i j) :=
  continuous_subtype_val.comp ((continuous_apply i).div' (continuous_apply j))

private theorem permutation_mean {d : ℕ} (hd : 1 < d) {i j : Fin d} (hij : i ≠ j) :
    ∫ z, phaseDifference i j z.val ∂permutationLaw (normalizedRootWord d (by omega)) =
      -(1 / ((d : ℂ) - 1)) := by
  let word := normalizedRootWord d (by omega)
  have hunit (a : Fin d) : (word.val a : ℂ) * conj (word.val a : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  rw [integral_permutationLaw]
  simp only [phaseDifference_eq, permutedWord, Function.comp_apply]
  rw [average_perm_conj _ hunit hij, normalizedRootWord_sum hd]
  simp only [zero_mul, zero_sub, Fintype.card_fin]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [neg_div, neg_inj]
  simpa only [mul_one] using mul_div_mul_left (1 : ℂ) ((d : ℂ) - 1) hd0

private theorem torusHaar_mean {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ∫ z, phaseDifference i j z.val ∂torusHaar d = 0 := by
  let v : Fin d → Circle := Pi.mulSingle i quarter * Pi.mulSingle j quarter⁻¹
  let δ : ProductOneTorus d :=
    ⟨v, by
      change (∏ a, v a) = 1
      simp [v, Pi.mul_apply, Finset.prod_mul_distrib, Finset.prod_pi_mulSingle']⟩
  apply integral_eq_zero_of_mul_left_eq_neg (g := δ)
  intro z
  change (((δ.val i * z.val i) / (δ.val j * z.val j) : Circle) : ℂ) =
    -((z.val i / z.val j : Circle) : ℂ)
  have hδ : δ.val i / δ.val j = quarter ^ 2 := by
    simp [δ, v, Pi.mul_apply, Pi.mulSingle_eq_of_ne hij.symm, Pi.mulSingle_eq_of_ne hij, pow_two]
  rw [mul_div_mul_comm, hδ, Circle.coe_mul, Circle.coe_pow]
  change Complex.I ^ 2 * _ = _
  rw [Complex.I_sq, neg_one_mul]

/-- Real weight of the permutation part of the law. -/
private def permutationWeight (d : ℕ) : ℝ := ((d : ℝ) - 1) / (2 * d)

private theorem permutationWeight_nonneg {d : ℕ} (hd : 0 < d) :
    0 ≤ permutationWeight d := by
  have : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  unfold permutationWeight
  positivity

private theorem permutationWeight_lt_one {d : ℕ} (hd : 0 < d) :
    permutationWeight d < 1 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold permutationWeight
  rw [div_lt_iff₀ (by positivity)]
  linarith

private def productOneLaw (d : ℕ) (hd : 0 < d) : Measure (ProductOneTorus d) :=
  ENNReal.ofReal (1 - permutationWeight d) • torusHaar d +
    ENNReal.ofReal (permutationWeight d) • permutationLaw (normalizedRootWord d hd)

private instance productOneLaw_probability (d : ℕ) (hd : 0 < d) : IsProbabilityMeasure (productOneLaw d hd) := by
  constructor
  simp only [productOneLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (permutationWeight_lt_one hd).le)
    (permutationWeight_nonneg hd), sub_add_cancel, ENNReal.ofReal_one]

private instance (d : ℕ) (hd : 0 < d) : (productOneLaw d hd).IsOpenPosMeasure := by
  have : ((ENNReal.ofReal (1 - permutationWeight d)) • (torusHaar d)).IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul _ (ENNReal.ofReal_pos.mpr (sub_pos.mpr (permutationWeight_lt_one hd))).ne'
  exact (show ENNReal.ofReal (1 - permutationWeight d) • torusHaar d ≤ productOneLaw d hd
    from Measure.le_add_right le_rfl).isOpenPosMeasure

private theorem productOneLaw_mean {d : ℕ} (hd : 0 < d) {i j : Fin d} (hij : i ≠ j) :
    ∫ z, phaseDifference i j z.val ∂productOneLaw d hd = -(1 / (2 * (d : ℂ))) := by
  let f (z : ProductOneTorus d) := phaseDifference i j z.val
  have hf : Continuous f := (continuous_phaseDifference i j).comp continuous_subtype_val
  have hInt (μ : Measure (ProductOneTorus d)) [IsFiniteMeasure μ] : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ z, f z ∂productOneLaw d hd = _
  rw [productOneLaw, integral_add_measure
    ((hInt _).smul_measure ENNReal.ofReal_ne_top) ((hInt _).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure]
  have hcard : 1 < d := by
    simpa using (Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩ : 1 < Fintype.card (Fin d))
  rw [show ∫ z, f z ∂torusHaar d = 0 from torusHaar_mean hij,
    show ∫ z, f z ∂permutationLaw (normalizedRootWord d hd) = -(1 / ((d : ℂ) - 1))
      from permutation_mean hcard hij, smul_zero, zero_add,
    ENNReal.toReal_ofReal (permutationWeight_nonneg hd), Complex.real_smul]
  simp only [permutationWeight, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd1 : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hcard.ne')
  field_simp

private abbrev SharedPhaseSource (h k : ℕ) := Circle × ProductOneTorus h × ProductOneTorus k
abbrev SharedPhaseTarget (h k : ℕ) := (Fin h → Circle) × (Fin k → Circle)

/-- This map rotates both tuples by powers of the same circle phase. -/
private def sharedPhaseMap {h k : ℕ} (z : SharedPhaseSource h k) : SharedPhaseTarget h k :=
  (fun i => z.1 ^ k * z.2.1.val i, fun j => z.1 ^ h * z.2.2.val j)

private theorem continuous_sharedPhaseMap (h k : ℕ) :
    Continuous (sharedPhaseMap (h := h) (k := k)) := by
  have hu : Continuous (fun z : SharedPhaseSource h k => z.1) := continuous_fst
  have hx : Continuous (fun z : SharedPhaseSource h k => z.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hy : Continuous (fun z : SharedPhaseSource h k => z.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  unfold sharedPhaseMap
  exact (continuous_pi fun i => (hu.pow k).mul ((continuous_apply i).comp hx)).prodMk
    (continuous_pi fun j => (hu.pow h).mul ((continuous_apply j).comp hy))

def sharedProductSet (h k : ℕ) : Set (SharedPhaseTarget h k) :=
  {z | (∏ i, z.1 i) = ∏ j, z.2 j}

private theorem sharedPhaseMap_products {h k : ℕ} (z : SharedPhaseSource h k) :
    (∏ i, (sharedPhaseMap z).1 i) = z.1 ^ (h * k) ∧
    (∏ j, (sharedPhaseMap z).2 j) = z.1 ^ (h * k) := by
  constructor
  · change (∏ i, z.1 ^ k * z.2.1.val i) = _
    rw [Finset.prod_mul_distrib, phase_product_one, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  · change (∏ j, z.1 ^ h * z.2.2.val j) = _
    rw [Finset.prod_mul_distrib, phase_product_one, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul]

private theorem range_sharedPhaseMap {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    range (sharedPhaseMap (h := h) (k := k)) = sharedProductSet h k := by
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact (sharedPhaseMap_products z).1.trans (sharedPhaseMap_products z).2.symm
  · rintro ⟨x, y⟩ hxy
    change (∏ i, x i) = ∏ j, y j at hxy
    obtain ⟨u, hu⟩ := circle_pow_surjective (Nat.mul_pos hh hk) (∏ i, x i)
    change u ^ (h * k) = _ at hu
    let a : ProductOneTorus h :=
      ⟨fun i => (u ^ k)⁻¹ * x i, by
        change (∏ i, (u ^ k)⁻¹ * x i) = 1
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          inv_pow, ← pow_mul, Nat.mul_comm k h, hu, inv_mul_cancel]⟩
    let b : ProductOneTorus k :=
      ⟨fun j => (u ^ h)⁻¹ * y j, by
        change (∏ j, (u ^ h)⁻¹ * y j) = 1
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          inv_pow, ← pow_mul, hu, hxy, inv_mul_cancel]⟩
    refine ⟨(u, a, b), Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
    · change u ^ k * ((u ^ k)⁻¹ * x i) = x i
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    · change u ^ h * ((u ^ h)⁻¹ * y j) = y j
      rw [← mul_assoc, mul_inv_cancel, one_mul]

private def productOnePairLaw {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    Measure (ProductOneTorus h × ProductOneTorus k) :=
  (productOneLaw h hh).prod (productOneLaw k hk)

private instance {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    IsProbabilityMeasure (productOnePairLaw hh hk) := by
  unfold productOnePairLaw
  infer_instance

private instance {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    (productOnePairLaw hh hk).IsOpenPosMeasure := by
  unfold productOnePairLaw
  infer_instance

def sharedPhaseLaw {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    Measure (SharedPhaseTarget h k) :=
  (haar.prod (productOnePairLaw hh hk)).map sharedPhaseMap

instance sharedPhaseLaw_probability {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    IsProbabilityMeasure (sharedPhaseLaw hh hk) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_sharedPhaseMap h k).measurable.aemeasurable).2 inferInstance

/-- A continuous map from a compact space sends measure support to its image. -/
theorem support_map_of_compact {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Continuous f) :
    (μ.map f).support = f '' μ.support := by
  have hClosed : IsClosed (f '' μ.support) :=
    (Measure.isClosed_support.isCompact.image hf).isClosed
  apply Subset.antisymm
  · refine Measure.support_subset_of_isClosed hClosed ?_
    rw [mem_ae_iff, Measure.map_apply hf.measurable hClosed.measurableSet.compl]
    apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
    intro z hz hz'
    exact hz (mem_image_of_mem _ hz')
  · rintro _ ⟨z, hz, rfl⟩
    rw [Measure.mem_support_iff_forall] at hz ⊢
    intro U hU
    obtain ⟨V, hVU, hV, hzV⟩ := mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [Measure.map_apply hf.measurable hV.measurableSet]
    exact hz _ ((hV.preimage hf).mem_nhds hzV)

theorem sharedPhaseLaw_support {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    (sharedPhaseLaw hh hk).support = sharedProductSet h k := by
  rw [sharedPhaseLaw, support_map_of_compact _ (continuous_sharedPhaseMap h k),
    Measure.support_eq_univ, image_univ, range_sharedPhaseMap hh hk]

private theorem integral_sharedPhaseLaw {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (f : SharedPhaseTarget h k → ℂ) (hf : Continuous f) :
    ∫ z, f z ∂sharedPhaseLaw hh hk =
      ∫ xy, (∫ u, f (sharedPhaseMap (u, xy)) ∂haar) ∂productOnePairLaw hh hk := by
  rw [sharedPhaseLaw, integral_map (continuous_sharedPhaseMap h k).measurable.aemeasurable
    hf.measurable.aestronglyMeasurable]
  have hc := hf.comp (continuous_sharedPhaseMap h k)
  exact integral_prod_symm _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- Every nonzero signed circle character has zero Haar mean. -/
private theorem haar_zpow_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ u : Circle, ((u ^ n : Circle) : ℂ) ∂haar = 0 := by
  let δ := Circle.exp (Real.pi / n)
  have hδ : ((δ ^ n : Circle) : ℂ) = -1 := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [show δ ^ n = Circle.exp Real.pi by
      change Circle.exp (Real.pi / n) ^ n = Circle.exp Real.pi
      rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hn'],
      Circle.coe_exp, Complex.exp_pi_mul_I]
  exact integral_eq_zero_of_mul_left_eq_neg (g := δ) fun u => by
    rw [mul_zpow, Circle.coe_mul, hδ, neg_one_mul]

private theorem haar_zpow_mul_const (n : ℤ) (a : ℂ) :
    (∫ u : Circle, ((u ^ n : Circle) : ℂ) * a ∂haar) = if n = 0 then a else 0 := by
  by_cases hn : n = 0
  · simp [hn, integral_const, probReal_univ]
  · rw [integral_mul_const, haar_zpow_zero hn, zero_mul, ite_eq_right hn]

/-- The two types of ordered path gaps in circle coordinates. -/
def phasePair {d : ℕ} (same : Bool) (i j : Fin d) (z : Fin d → Circle) : ℂ :=
  if same then ((z i * z j : Circle) : ℂ) else phaseDifference i j z

private theorem continuous_phasePair {d : ℕ} (same : Bool) (i j : Fin d) :
    Continuous (phasePair same i j) := by
  cases same
  · exact continuous_phaseDifference i j
  · change Continuous (fun z : Fin d → Circle => ((z i * z j : Circle) : ℂ))
    exact continuous_subtype_val.comp ((continuous_apply i).mul (continuous_apply j))

private def gapHarmonic (same : Bool) (m : ℕ) : ℤ := if same then 2 * (m : ℤ) else 0

private theorem phasePair_rotate {d : ℕ} (same : Bool) (i j : Fin d) (u : Circle)
    (m : ℕ) (x : Fin d → Circle) :
    phasePair same i j (fun l => u ^ m * x l) =
      ((u ^ gapHarmonic same m : Circle) : ℂ) * phasePair same i j x := by
  cases same
  · simp [phasePair, gapHarmonic, phaseDifference, mul_div_mul_left_eq_div]
  · simp only [phasePair, gapHarmonic, ite_true, two_mul, zpow_add, zpow_natCast,
      Circle.coe_mul]
    ring

private theorem phasePair_rotate_conj {d : ℕ} (same : Bool) (i j : Fin d) (u : Circle)
    (m : ℕ) (x : Fin d → Circle) :
    conj (phasePair same i j (fun l => u ^ m * x l)) =
      ((u ^ (-gapHarmonic same m) : Circle) : ℂ) * conj (phasePair same i j x) := by
  rw [phasePair_rotate, map_mul, zpow_neg, Circle.coe_inv_eq_conj]

/-- Two rotating complex readouts factor when their shared-circle frequencies cannot cancel
except when both are zero. -/
private theorem sharedPhaseLaw_factor {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (f : (Fin h → Circle) → ℂ) (g : (Fin k → Circle) → ℂ)
    (hf : Continuous f) (hg : Continuous g) (m n : ℤ)
    (hrotF : ∀ (u : Circle) x, f (fun i => u ^ k * x i) = ((u ^ m : Circle) : ℂ) * f x)
    (hrotG : ∀ (u : Circle) y, g (fun j => u ^ h * y j) = ((u ^ n : Circle) : ℂ) * g y)
    (hres : m + n = 0 → m = 0 ∧ n = 0) :
    (∫ z, f z.1 * g z.2 ∂sharedPhaseLaw hh hk) =
      (if m = 0 then ∫ x, f x.val ∂productOneLaw h hh else 0) *
        (if n = 0 then ∫ y, g y.val ∂productOneLaw k hk else 0) := by
  have hc : Continuous (fun z : SharedPhaseTarget h k => f z.1 * g z.2) :=
    (hf.comp continuous_fst).mul (hg.comp continuous_snd)
  rw [integral_sharedPhaseLaw hh hk _ hc]
  have hpoint (u : Circle) (xy : ProductOneTorus h × ProductOneTorus k) :
      f (sharedPhaseMap (u, xy)).1 * g (sharedPhaseMap (u, xy)).2 =
        ((u ^ (m + n) : Circle) : ℂ) * (f xy.1.val * g xy.2.val) := by
    rw [sharedPhaseMap, hrotF, hrotG, zpow_add, Circle.coe_mul]
    ring
  simp_rw [hpoint, haar_zpow_mul_const]
  by_cases hz : m + n = 0
  · obtain ⟨hm, hn⟩ := hres hz
    simp only [hm, hn, zero_add, ite_true]
    exact integral_prod_mul (fun x : ProductOneTorus h => f x.val)
      (fun y : ProductOneTorus k => g y.val)
  · simp only [ite_eq_right hz, integral_zero]
    by_cases hm : m = 0
    · have hn : n ≠ 0 := by simpa [hm] using hz
      simp [hm, hn]
    · simp [hm]

/-- The expected complex value of a same-sign or opposite-sign gap. -/
def phasePairTarget {d : ℕ} (same : Bool) (i j : Fin d) : ℂ :=
  if same then 0 else if i = j then 1 else -(1 / (2 * (d : ℂ)))

private theorem base_phasePair_mean {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (same : Bool) (i j : Fin d) :
    (if gapHarmonic same m = 0 then
      ∫ x, phasePair same i j x.val ∂productOneLaw d hd else 0) =
      phasePairTarget same i j := by
  cases same
  · change (∫ x, phaseDifference i j x.val ∂productOneLaw d hd) = _
    by_cases hij : i = j
    · subst j
      simp [phasePairTarget, phaseDifference, integral_const, probReal_univ]
    · simpa [phasePairTarget, hij] using productOneLaw_mean hd hij
  · have hm' : (2 : ℤ) * (m : ℤ) ≠ 0 := by omega
    simp [phasePairTarget, gapHarmonic, hm']

private theorem sharedPhaseLaw_left_mean {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (same : Bool) (i j : Fin h) :
    (∫ z, phasePair same i j z.1 ∂sharedPhaseLaw hh hk) = phasePairTarget same i j := by
  have H := sharedPhaseLaw_factor hh hk (phasePair same i j) (fun _ => 1)
    (continuous_phasePair same i j) continuous_const (gapHarmonic same k) 0
    (fun u x => phasePair_rotate same i j u k x) (by simp)
    (by simp)
  simpa [integral_const, probReal_univ, base_phasePair_mean hh hk same i j] using H

private theorem sharedPhaseLaw_right_mean {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (same : Bool) (i j : Fin k) :
    (∫ z, phasePair same i j z.2 ∂sharedPhaseLaw hh hk) = phasePairTarget same i j := by
  have H := sharedPhaseLaw_factor hh hk (fun _ => 1) (phasePair same i j)
    continuous_const (continuous_phasePair same i j) 0 (gapHarmonic same h)
    (by simp) (fun u y => phasePair_rotate same i j u h y)
    (by simp)
  simpa [integral_const, probReal_univ, base_phasePair_mean hk hh same i j] using H

private theorem sharedPhaseLaw_pair_mul {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (sa sb : Bool) (i j : Fin h) (a b : Fin k) :
    (∫ z, phasePair sa i j z.1 * phasePair sb a b z.2 ∂sharedPhaseLaw hh hk) =
      phasePairTarget sa i j * phasePairTarget sb a b := by
  rw [sharedPhaseLaw_factor hh hk _ _ (continuous_phasePair sa i j) (continuous_phasePair sb a b)
    (gapHarmonic sa k) (gapHarmonic sb h)
    (fun u x => phasePair_rotate sa i j u k x) (fun u y => phasePair_rotate sb a b u h y)]
  · rw [base_phasePair_mean hh hk, base_phasePair_mean hk hh]
  · cases sa <;> cases sb <;> simp [gapHarmonic]
    all_goals omega

private theorem sharedPhaseLaw_pair_mul_conj {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (hne : h ≠ k)
    (sa sb : Bool) (i j : Fin h) (a b : Fin k) :
    (∫ z, phasePair sa i j z.1 * conj (phasePair sb a b z.2) ∂sharedPhaseLaw hh hk) =
      phasePairTarget sa i j * conj (phasePairTarget sb a b) := by
  have hg : Continuous (fun y => conj (phasePair sb a b y)) :=
    Complex.continuous_conj.comp (continuous_phasePair sb a b)
  rw [sharedPhaseLaw_factor hh hk _ _ (continuous_phasePair sa i j) hg
    (gapHarmonic sa k) (-gapHarmonic sb h)
    (fun u x => phasePair_rotate sa i j u k x) (fun u y => phasePair_rotate_conj sb a b u h y)]
  · rw [base_phasePair_mean hh hk]
    congr 1
    have H := congrArg (conj : ℂ → ℂ) (base_phasePair_mean hk hh sb a b)
    by_cases hz : gapHarmonic sb h = 0 <;> simpa [hz, ← integral_conj] using H
  · cases sa <;> cases sb <;> simp [gapHarmonic]
    all_goals omega

private theorem two_mul_re_mul_re (a b : ℂ) :
    2 * (a.re * b.re) = (a * b).re + (a * conj b).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem sharedPhaseLaw_real_left_mean {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (same : Bool) (i j : Fin h) :
    (∫ z, (phasePair same i j z.1).re ∂sharedPhaseLaw hh hk) = (phasePairTarget same i j).re := by
  have hf := (continuous_phasePair same i j).comp
    (continuous_fst : Continuous (Prod.fst : SharedPhaseTarget h k → _))
  rw [show (∫ z, (phasePair same i j z.1).re ∂sharedPhaseLaw hh hk) =
      (∫ z, phasePair same i j z.1 ∂sharedPhaseLaw hh hk).re from
    integral_re (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    sharedPhaseLaw_left_mean]

theorem sharedPhaseLaw_real_right_mean {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (same : Bool) (i j : Fin k) :
    (∫ z, (phasePair same i j z.2).re ∂sharedPhaseLaw hh hk) = (phasePairTarget same i j).re := by
  have hf := (continuous_phasePair same i j).comp
    (continuous_snd : Continuous (Prod.snd : SharedPhaseTarget h k → _))
  rw [show (∫ z, (phasePair same i j z.2).re ∂sharedPhaseLaw hh hk) =
      (∫ z, phasePair same i j z.2 ∂sharedPhaseLaw hh hk).re from
    integral_re (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    sharedPhaseLaw_right_mean]

/-- The ordered real gap moments factor under the same law for every pair of gaps. -/
theorem sharedPhaseLaw_real_pair_mul {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (hne : h ≠ k)
    (sa sb : Bool) (i j : Fin h) (a b : Fin k) :
    (∫ z, (phasePair sa i j z.1).re * (phasePair sb a b z.2).re ∂sharedPhaseLaw hh hk) =
      (phasePairTarget sa i j).re * (phasePairTarget sb a b).re := by
  let μ := sharedPhaseLaw hh hk
  let f (z : SharedPhaseTarget h k) := phasePair sa i j z.1
  let g (z : SharedPhaseTarget h k) := phasePair sb a b z.2
  have hf : Continuous f := (continuous_phasePair sa i j).comp continuous_fst
  have hg : Continuous g := (continuous_phasePair sb a b).comp continuous_snd
  have hI : Integrable (fun z => f z * g z) μ :=
    (hf.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ : Integrable (fun z => f z * conj (g z)) μ :=
    (hf.mul (Complex.continuous_conj.comp hg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfun : (fun z => 2 * ((f z).re * (g z).re)) =
      fun z => (f z * g z).re + (f z * conj (g z)).re :=
    funext fun z => two_mul_re_mul_re (f z) (g z)
  have h := calc
    2 * (∫ z, (f z).re * (g z).re ∂μ) =
        ∫ z, 2 * ((f z).re * (g z).re) ∂μ := (integral_const_mul _ _).symm
    _ = (∫ z, f z * g z ∂μ).re + (∫ z, f z * conj (g z) ∂μ).re := by
      rw [hfun]
      have hIR : Integrable (fun z => (f z * g z).re) μ := hI.re
      have hJR : Integrable (fun z => (f z * conj (g z)).re) μ := hJ.re
      rw [integral_add hIR hJR]
      exact congrArg₂ (· + ·) (integral_re hI) (integral_re hJ)
    _ = 2 * ((phasePairTarget sa i j).re * (phasePairTarget sb a b).re) := by
      change (∫ z, phasePair sa i j z.1 * phasePair sb a b z.2 ∂sharedPhaseLaw hh hk).re +
        (∫ z, phasePair sa i j z.1 * conj (phasePair sb a b z.2) ∂sharedPhaseLaw hh hk).re = _
      rw [sharedPhaseLaw_pair_mul, sharedPhaseLaw_pair_mul_conj hh hk hne]
      exact (two_mul_re_mul_re _ _).symm
  linarith

end

end D5.S3.Quantum.Dynamics.PathUniformMixing.SharedProductPhaseLaw

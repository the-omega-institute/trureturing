/- GID: D5/S3/Analytic/Probability/IIDTopSelection
   generality: G
   mirror-B: D5/B/S3/Analytic/Probability/IIDTopSelection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The attainable expected top-budget weight under a common IID law. -/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic
import D5.S3.Analytic.Probability.CompactQuantile
import Mathlib.Probability.Independence.Basic
import D5.S3.Quantum.PureState.PhaseRecordSpectralMemory
import D5.S3.Combinatorics.Graph.Graphon.IntermediateCuts
/-! # Sharp expected selection from a finite IID sample -/

open MeasureTheory Set ProbabilityTheory ENNReal
open _root_.D5.S3.Combinatorics.Graph.Graphon (flagLaw flagCount flagLaw_map_count map_prop_eq_bernoulli)
open scoped BigOperators ProbabilityTheory unitInterval

set_option autoImplicit false

namespace D5.S3.Analytic.Probability.IIDTopSelection

private def precedes {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) : Prop :=
  w j < w i ∨ (w i = w j ∧ i < j)

private noncomputable def rank {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => precedes w j i)).card

private noncomputable def choice {n : ℕ} (k : ℕ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  if rank w i < k then 1 else 0

private lemma preceding_lt {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) :
    precedes w i j ↔ toLex (-w i, i) < toLex (-w j, j) := by
  simp [precedes, Prod.Lex.toLex_lt_toLex]

private lemma rank_eq_pos {n : ℕ} (w : Fin n → ℝ) :
    ∃ e : Fin n ≃ Fin n, ∀ i, rank w i = (e i : ℕ) := by
  classical
  let key (i : Fin n) := toLex (-w i, i)
  have hinj : Function.Injective key := by
    intro i j h
    exact congrArg (fun z => (ofLex z).2) h
  let keys := Finset.univ.image key
  have hcard : keys.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let order := (keys.orderIsoOfFin hcard).symm
  have hkeys : range key = (↑keys : Set (Lex (ℝ × Fin n))) := by
    simp [keys]
  let a := (Equiv.ofInjective key hinj).trans (Set.equivOfEq hkeys)
  let e : Fin n ≃ Fin n := a.trans order.toEquiv
  refine ⟨e, fun i => ?_⟩
  change (Finset.univ.filter (fun j => precedes w j i)).card = (e i).val
  have hlt (j : Fin n) : precedes w j i ↔ e j < e i := by
    rw [preceding_lt]
    change _ ↔ order (a j) < order (a i)
    rw [order.lt_iff_lt]
    rfl
  simp only [hlt]
  rw [← Finset.card_map e.toEmbedding]
  have he :
      (Finset.univ.filter (fun j => e j < e i)).map e.toEmbedding =
        Finset.univ.filter (fun j => j.val < (e i).val) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hj
      exact ⟨e.symm j, by simpa, by simp⟩
  rw [he, Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt (e i).isLt)]

private lemma sum_choice {n k : ℕ} (hk : k ≤ n) (w : Fin n → ℝ) :
    (∑ i, choice k w i) = k := by
  classical
  obtain ⟨e, he⟩ := rank_eq_pos w
  simp only [choice, he]
  rw [Equiv.sum_comp e (fun j => if j.val < k then (1 : ℝ) else 0)]
  rw [← Finset.sum_filter]
  simp [Fin.card_filter_val_lt, min_eq_right hk]

private lemma rank_lt_rank {n : ℕ} {w : Fin n → ℝ} {i j : Fin n}
    (h : precedes w i j) : rank w i < rank w j := by
  classical
  let key (i : Fin n) := toLex (-w i, i)
  have hkey : key i < key j := (preceding_lt w i j).mp h
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, preceding_lt] at hx ⊢
    exact hx.trans hkey
  · intro he
    have hm : i ∈ Finset.univ.filter (fun a => precedes w a j) := by simp [h]
    rw [← he] at hm
    simp [preceding_lt] at hm

private lemma choice_range {n : ℕ} (k : ℕ) (w : Fin n → ℝ) (i : Fin n) :
    choice k w i ∈ Icc 0 1 := by
  unfold choice
  split <;> norm_num

private lemma measurable_rank {n : ℕ} (i : Fin n) : Measurable (fun w => rank w i) := by
  classical
  have he : ∀ w : Fin n → ℝ, rank w i = {j | precedes w j i}.ncard := by
    intro w
    rw [Set.ncard_eq_toFinset_card, Set.Finite.toFinset_ofPred]
    rfl
  simp_rw [he]
  apply (Measurable.of_discrete (f := Set.ncard)).comp
  apply (MeasurableEquiv.setOfPred (α := Fin n)).measurable.comp
  apply Measurable.of_eval
  intro j
  exact ((measurable_pi_apply i).lt (measurable_pi_apply j)).or
    (((measurable_pi_apply j).eq (measurable_pi_apply i)).and measurable_const)

private lemma measurable_choice {n : ℕ} (k : ℕ) (i : Fin n) :
    Measurable (fun w => choice k w i) :=
  measurable_const.ite (measurable_rank i measurableSet_Iio) measurable_const

private lemma sum_weight_le_of_order {n k : ℕ} (hk : k ≤ n)
    (w scores a : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, a i ∈ Icc 0 1)
    (hs : (∑ i, a i) ≤ k) (horder : ∀ i j, scores j ≤ scores i → w j ≤ w i) :
    ∑ i, w i * a i ≤ ∑ i, w i * choice k scores i := by
  classical
  let J := Finset.univ.filter (fun i => rank scores i < k)
  have hcard : J.card = min k (Fintype.card (Fin n)) := by
    have hcast := sum_choice hk scores
    simp only [choice, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hcast
    simp only [Fintype.card_fin, min_eq_left hk]
    exact_mod_cast hcast
  have htop (i : Fin n) (hi : i ∈ J) (j : Fin n) (hj : j ∉ J) : w j ≤ w i := by
    apply horder i j
    have hi' : rank scores i < k := (Finset.mem_filter.mp hi).2
    have hj' : k ≤ rank scores j := Nat.le_of_not_lt (fun h => hj (Finset.mem_filter.mpr ⟨by simp, h⟩))
    by_contra h
    have := rank_lt_rank (Or.inl (lt_of_not_ge h) : precedes scores j i)
    omega
  have h := PhaseRecordSpectralMemory.weighted_sum_le_top w a k J hcard htop hw
    (fun i => (ha i).1) (fun i => (ha i).2) hs
  simpa only [J, Finset.sum_filter, choice, mul_ite, mul_one, mul_zero] using h


private noncomputable def unitLaw : Measure ℝ := volume.restrict (Ioo 0 1)
private instance : IsProbabilityMeasure unitLaw :=
  ⟨by simp [unitLaw, Real.volume_Ioo]⟩

private noncomputable def unitProduct (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => unitLaw)

/-- The probability that fewer than `k` of `n` uniform competitors exceed `u` in the unit interval. -/
noncomputable def rankTail (n k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (n.choose j : ℝ) * (1 - u) ^ j * u ^ (n - j)

private noncomputable def countAbove {n : ℕ} (u : ℝ) (v : Fin n → ℝ) : ℕ :=
  {j | u < v j}.ncard

private lemma measurable_countAbove {n : ℕ} :
    Measurable (fun z : ℝ × (Fin n → ℝ) => countAbove z.1 z.2) := by
  classical
  unfold countAbove
  apply (Measurable.of_discrete (f := Set.ncard)).comp
  apply (MeasurableEquiv.setOfPred (α := Fin n)).measurable.comp
  exact Measurable.of_eval (fun j =>
    measurableSet_setOfPred.mp (measurableSet_lt measurable_fst
      ((measurable_pi_apply j).comp measurable_snd)))

private lemma unitLaw_Ioi {u : ℝ} (hu : u ∈ Icc 0 1) :
    unitLaw (Ioi u) = ENNReal.ofReal (1 - u) := by
  rw [unitLaw, Measure.restrict_apply measurableSet_Ioi]
  have he : Ioi u ∩ Ioo (0 : ℝ) 1 = Ioo u 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hu.1.trans_lt h.1, h.2⟩⟩
  rw [he, Real.volume_Ioo]

private lemma prop_map {u : ℝ} (hu : u ∈ Icc 0 1) :
    unitLaw.map (fun v => u < v) =
      Ber(True, False, (⟨1 - u, sub_nonneg.mpr hu.2, by linarith [hu.1]⟩ : I)) := by
  apply map_prop_eq_bernoulli
    (measurableSet_setOfPred.mp measurableSet_Ioi)
  change unitLaw.real (Ioi u) = 1 - u
  rw [measureReal_def, unitLaw_Ioi hu, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2)]

private lemma count_law (n : ℕ) {u : ℝ} (hu : u ∈ Icc 0 1) :
    (unitProduct n).map (countAbove u) =
      binomial n (⟨1-u, sub_nonneg.mpr hu.2, by linarith [hu.1]⟩ : I) := by
  let p : I := ⟨1-u, sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
  let g (a : Fin n → ℝ) (j : Fin n) : Prop := u < a j
  have hm : Measurable (fun v : ℝ => u < v) :=
    measurableSet_setOfPred.mp measurableSet_Ioi
  have hg : Measurable g := Measurable.of_eval (fun j => hm.comp (measurable_pi_apply j))
  have hmap : (unitProduct n).map g = flagLaw (fun _ : Fin n => p) := by
    rw [unitProduct, Measure.pi_map_pi (fun _ => hm.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ => prop_map hu)
  calc
    (unitProduct n).map (countAbove u) = ((unitProduct n).map g).map flagCount :=
      (Measure.map_map (Measurable.of_discrete (f := flagCount)) hg).symm
    _ = binomial n p := by
      rw [hmap, flagLaw_map_count, Fintype.card_fin]

private lemma integral_count_choice (n k : ℕ) {u : ℝ} (hu : u ∈ Icc 0 1) :
    (∫ v, if countAbove u v < k then (1 : ℝ) else 0 ∂unitProduct n) = rankTail n k u := by
  have hm : Measurable (countAbove (n := n) u) :=
    measurable_countAbove.comp (measurable_const.prodMk measurable_id)
  have hpre : {v | countAbove u v < k} =
      (countAbove (n := n) u) ⁻¹' (↑(Finset.range k) : Set ℕ) := by
    ext v
    simp
  have hind : (fun v : Fin n → ℝ => if countAbove u v < k then (1 : ℝ) else 0) =
      {v : Fin n → ℝ | countAbove u v < k}.indicator (fun _ => 1) := by
    funext v
    simp [Set.indicator]
  have hs : MeasurableSet {v : Fin n → ℝ | countAbove u v < k} := hm measurableSet_Iio
  rw [hind, integral_indicator hs,
    setIntegral_const, smul_eq_mul, mul_one]
  rw [hpre, ← map_measureReal_apply hm (Finset.range k).finite_toSet.measurableSet,
    count_law n hu, ← sum_measureReal_singleton _]
  unfold rankTail
  apply Finset.sum_congr rfl
  intro j _
  rw [binomial_real_singleton]
  simp [show (1 : ℝ) - (1 - u) = u by ring]


private instance unitProduct_probability (n : ℕ) : IsProbabilityMeasure (unitProduct n) := by
  unfold unitProduct
  infer_instance

private instance : NullSingletonClass unitLaw := by
  unfold unitLaw
  infer_instance

private lemma eval_unit {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun v : Fin n → ℝ => v i) (unitProduct n) unitLaw :=
  measurePreserving_eval (fun _ : Fin n => unitLaw) i

private lemma slice_rank {n : ℕ} (i : Fin (n + 1)) {u : ℝ} {v : Fin n → ℝ}
    (h : ∀ j, v j ≠ u) :
    rank ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (u, v)) i =
      countAbove u v := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hat : e.symm (u, v) i = u := by
    change (Fin.insertNth (α := fun _ => ℝ) i u v) i = u
    exact Fin.insertNth_apply_same (α := fun _ => ℝ) i u v
  have hv (j : Fin n) : e.symm (u, v) (i.succAbove j) = v j := by
    change (Fin.insertNth (α := fun _ => ℝ) i u v) (i.succAbove j) = v j
    exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i u v j
  have hs :
      (Finset.univ.filter fun j : Fin n => u < v j).map (Fin.succAboveEmb i) =
        Finset.univ.filter (fun j => precedes (e.symm (u, v)) j i) := by
    ext j
    induction j using i.succAboveCases with
    | x =>
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, _, hj⟩
        exact False.elim ((Fin.succAbove_ne i j) hj)
      · intro hself
        simp [precedes] at hself
    | p j => simp [precedes, hat, hv, h j]
  rw [rank, ← hs, Finset.card_map, countAbove, Set.ncard_eq_toFinset_card]
  congr 1
  ext j
  simp

private lemma selected_integrable {n k : ℕ} (f : ℝ → ℝ)
    (hf : Integrable f unitLaw) (i : Fin n) :
    Integrable (fun v : Fin n → ℝ => f (v i) * choice k v i) (unitProduct n) := by
  have hf' := (eval_unit i).integrable_comp_of_integrable hf
  refine hf'.norm.mono' (hf'.aestronglyMeasurable.mul (measurable_choice k i).aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun v => by
    rw [norm_mul, Real.norm_of_nonneg (choice_range k v i).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (choice_range k v i).2

private lemma selected_integral {n k : ℕ} (f : ℝ → ℝ)
    (hf : Integrable f unitLaw) (i : Fin (n + 1)) :
    (∫ v : Fin (n+1) → ℝ, f (v i) * choice k v i ∂unitProduct (n+1)) =
      ∫ u, f u * rankTail n k u ∂unitLaw := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have he : MeasurePreserving e (unitProduct (n + 1)) (unitLaw.prod (unitProduct n)) :=
    measurePreserving_piFinSuccAbove (fun _ => unitLaw) i
  let fn (v : Fin (n + 1) → ℝ) := f (v i) * choice k v i
  have hint : Integrable (fn ∘ e.symm) (unitLaw.prod (unitProduct n)) :=
    (he.symm e).integrable_comp_of_integrable (selected_integrable f hf i)
  change (∫ v, fn v ∂unitProduct (n+1)) = _
  rw [← (he.symm e).integral_comp' fn, ← Function.comp_def, integral_prod _ hint]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))]
    with u hu
  have hne : ∀ᵐ v : Fin n → ℝ ∂unitProduct n, ∀ j, v j ≠ u := by
    rw [ae_all_iff]
    intro j
    exact (eval_unit j).quasiMeasurePreserving.ae (unitLaw.ae_ne u)
  calc
    (∫ v, (fn ∘ e.symm) (u, v) ∂unitProduct n) =
        ∫ v, f u * (if countAbove u v < k then 1 else 0) ∂unitProduct n := by
      apply integral_congr_ae
      filter_upwards [hne] with v hv
      have hat : e.symm (u, v) i = u := by
        change (Fin.insertNth (α := fun _ => ℝ) i u v) i = u
        exact Fin.insertNth_apply_same (α := fun _ => ℝ) i u v
      have hr : rank (e.symm (u, v)) i = countAbove u v := slice_rank i hv
      simp [fn, Function.comp_apply, choice, hat, hr]
    _ = f u * rankTail n k u := by
      rw [integral_const_mul, integral_count_choice n k (Ioo_subset_Icc_self hu)]


private noncomputable def chosenTotal {n : ℕ} (k : ℕ) (w : Fin n → ℝ) : ℝ :=
  ∑ i, w i * choice k w i

private lemma measurable_chosenTotal {n : ℕ} (k : ℕ) :
    Measurable (chosenTotal (n := n) k) := by
  unfold chosenTotal
  exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).mul (measurable_choice k i))

private lemma chosenTotal_monotone {n k : ℕ} (hk : k ≤ n)
    (f : ℝ → ℝ) (v : Fin n → ℝ) (hf : MonotoneOn f (Ioo 0 1))
    (hv : ∀ i, v i ∈ Ioo 0 1) (h0 : ∀ i, 0 ≤ f (v i)) :
    chosenTotal k (fun i => f (v i)) = ∑ i, f (v i) * choice k v i := by
  apply le_antisymm
  · apply sum_weight_le_of_order hk _ v _ h0 (choice_range k _)
    · rw [sum_choice hk]
    · intro i j h
      exact hf (hv j) (hv i) h
  · apply sum_weight_le_of_order hk _ (fun i => f (v i)) _ h0 (choice_range k v)
    · rw [sum_choice hk]
    · exact fun _ _ h => h

private lemma chosen_integral {n k : ℕ} (hk : k ≤ n + 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    (∫ w, chosenTotal k w ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      (n + 1 : ℝ) * ∫ u, μ.quantile u * rankTail n k u ∂unitLaw := by
  let q := μ.quantile
  have hq : AEMeasurable q unitLaw := Measure.aemeasurable_quantile_restrict_Ioo
  have hmap : unitLaw.map q = μ := Measure.map_quantile_volume_Ioo
  have hqi : Integrable q unitLaw := by
    have h := hint
    rw [← hmap] at h
    exact h.comp_aemeasurable hq
  have hq0 : ∀ᵐ u ∂unitLaw, 0 ≤ q u := by
    rw [← hmap] at hμ
    exact (ae_map_iff hq (measurableSet_le measurable_const measurable_id)).mp hμ
  let Q (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := q (u i)
  have hQ : AEMeasurable Q (unitProduct (n+1)) :=
    AEMeasurable.of_eval (fun i => hq.comp_quasiMeasurePreserving
      (eval_unit i).quasiMeasurePreserving)
  have hQmap : (unitProduct (n+1)).map Q = Measure.pi (fun _ => μ) := by
    have : IsProbabilityMeasure (unitLaw.map q) := hmap ▸ inferInstanceAs (IsProbabilityMeasure μ)
    rw [unitProduct, Measure.pi_map_pi (fun _ => hq), hmap]
  rw [← hQmap, integral_map hQ (measurable_chosenTotal k).aestronglyMeasurable]
  have hv : ∀ᵐ v ∂unitProduct (n+1), ∀ i, v i ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]
    exact fun i => (eval_unit i).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)
  have h0 : ∀ᵐ v ∂unitProduct (n+1), ∀ i, 0 ≤ q (v i) := by
    rw [ae_all_iff]
    exact fun i => (eval_unit i).quasiMeasurePreserving.ae hq0
  calc
    (∫ v, chosenTotal k (Q v) ∂unitProduct (n+1)) =
        ∫ v, ∑ i, q (v i) * choice k v i ∂unitProduct (n+1) := by
      apply integral_congr_ae
      filter_upwards [hv, h0] with v hvi hvi0
      exact chosenTotal_monotone hk q v Measure.monotoneOn_quantile hvi hvi0
    _ = (n + 1 : ℝ) * ∫ u, q u * rankTail n k u ∂unitLaw := by
      rw [integral_finsetSum _ (fun i _ => selected_integrable q hqi i)]
      simp only [selected_integral q hqi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private lemma integrable_selected {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {W A : Fin n → Ω → ℝ}
    (hW : ∀ i, Integrable (W i) P) (hA : ∀ i, AEMeasurable (A i) P)
    (hAr : ∀ᵐ ω ∂P, ∀ i, A i ω ∈ Icc 0 1) :
    Integrable (fun ω => ∑ i, W i ω * A i ω) P := by
  apply integrable_finsetSum
  intro i _
  refine (hW i).norm.mono' ((hW i).aestronglyMeasurable.mul (hA i).aestronglyMeasurable) ?_
  filter_upwards [hAr] with ω hω
  rw [norm_mul, Real.norm_of_nonneg (hω i).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (hω i).2

/-- The common-law quantile integral is the attained maximum over a.s. budgeted selectors. -/
theorem sharp_selection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n k : ℕ} (hk : k ≤ n + 1) (W : Fin (n + 1) → Ω → ℝ)
    (hW : ∀ i, Integrable (W i) P) (hi : iIndepFun W P)
    (h0 : ∀ᵐ ω ∂P, ∀ i, 0 ≤ W i ω)
    (hLaw : ∀ i, P.map (W i) = P.map (W 0)) :
    let Q := (P.map (W 0)).quantile
    let bound := ∫ u in Ioo (0 : ℝ) 1, Q u * rankTail n k u
    (∀ A : Fin (n + 1) → Ω → ℝ, (∀ i, AEMeasurable (A i) P) →
      (∀ᵐ ω ∂P, (∀ i, A i ω ∈ Icc 0 1) ∧ (∑ i, A i ω) ≤ k) →
      (∫ ω, ∑ i, W i ω * A i ω ∂P) / (n+1 : ℝ) ≤ bound)
    ∧ ∃ A : Fin (n + 1) → Ω → ℝ, (∀ i, Measurable (A i)) ∧
      (∀ ω, (∀ i, A i ω = 0 ∨ A i ω = 1) ∧ (∑ i, A i ω) = k) ∧
      (∫ ω, ∑ i, W i ω * A i ω ∂P) / (n+1 : ℝ) = bound := by
  classical
  have := hi.isProbabilityMeasure
  let μ := P.map (W 0)
  let w (ω : Ω) (i : Fin (n + 1)) := W i ω
  have hw : AEMeasurable w P := AEMeasurable.of_eval fun i => (hW i).aemeasurable
  have hwLaw : P.map w = Measure.pi (fun _ => μ) := by
    rw [hi.map_fun_eq_pi_map (fun i => (hW i).aemeasurable)]
    exact congrArg Measure.pi (funext hLaw)
  have hμ0 : ∀ᵐ x ∂μ, 0 ≤ x :=
    (ae_map_iff (hW 0).aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
      (h0.mono fun _ h => h 0)
  have hμi : Integrable id μ :=
    (integrable_map_measure (by fun_prop) (hW 0).aemeasurable).mpr (hW 0)
  let B (ω : Ω) (i : Fin (n+1)) := choice k (w ω) i
  have hB (i : Fin (n+1)) : AEMeasurable (fun ω => B ω i) P :=
    (measurable_choice k i).comp_aemeasurable hw
  have hbi : Integrable (fun ω => chosenTotal k (w ω)) P :=
    integrable_selected hW hB (Filter.Eventually.of_forall fun ω i => choice_range k (w ω) i)
  have hTotal :
      (∫ ω, chosenTotal k (w ω) ∂P) = (n+1 : ℝ) *
        ∫ u, μ.quantile u * rankTail n k u ∂unitLaw := by
    rw [← integral_map hw (measurable_chosenTotal k).aestronglyMeasurable, hwLaw]
    exact chosen_integral hk μ hμi hμ0
  have hn : 0 < (n+1 : ℝ) := by positivity
  dsimp only
  refine ⟨?_, ?_⟩
  · intro A hA hAr
    apply (div_le_iff₀ hn).mpr
    change _ ≤ (∫ u, μ.quantile u * rankTail n k u ∂unitLaw) * _
    rw [mul_comm, ← hTotal]
    apply integral_mono_ae (integrable_selected hW hA (hAr.mono fun _ h => h.1)) hbi
    filter_upwards [h0, hAr] with ω hz hr
    exact sum_weight_le_of_order hk (w ω) (w ω) (fun i => A i ω) hz hr.1 hr.2 (fun _ _ h => h)
  · let A (i : Fin (n+1)) (ω : Ω) := choice k (hw.mk w ω) i
    refine ⟨A, fun i => (measurable_choice k i).comp hw.measurable_mk, ?_, ?_⟩
    · intro ω
      refine ⟨fun i => ?_, sum_choice hk (hw.mk w ω)⟩
      unfold A choice
      split <;> simp
    · apply (div_eq_iff hn.ne').mpr
      change _ = (∫ u, μ.quantile u * rankTail n k u ∂unitLaw) * _
      rw [mul_comm, ← hTotal]
      apply integral_congr_ae
      filter_upwards [hw.ae_eq_mk] with ω hω
      simp only [A, chosenTotal, ← hω]
      rfl

end D5.S3.Analytic.Probability.IIDTopSelection

/- GID: D5/S3/Estimation/DataProcessing/OrderedCoordinateSampling
   generality: G
   mirror-B: D5/B/S3/Estimation/DataProcessing/OrderedCoordinateSampling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Probability.Moments.SubGaussian]
   utility: none
   digest: Independent batch laws and finite-sample error bounds along adaptive read-once histories. -/

import D5.S3.Estimation.DataProcessing.OrderedCoordinateHistoryInterpreter
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Moments.SubGaussian

set_option autoImplicit false

open MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal

namespace D5.S3.Estimation.DataProcessing.OrderedCoordinateHistoryInterpreter

variable {I : Type*} {X : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

/-- Reveal a read-once history from one independent outcome table. -/
def reveal (k : ℕ) (schedule : (t : Fin k) → ScheduleTable (X := X) t.val)
    (batch : (i : I) → X i) : History X k :=
  simulate k schedule (fun _ _ i => batch i.val)

private def support {k : ℕ} (h : History X k) : Finset I :=
  Finset.univ.image fun j => (h.val j).1

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
private theorem mem_support {k : ℕ} (h : History X k) (i : I) :
    i ∈ support h ↔ ∃ j : Fin k, (h.val j).1 = i := by
  simp [support]

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
private theorem support_append {k : ℕ} (h : History X k) (i : Unread h) (x : X i.val) :
    support (append h i x) = insert i.val (support h) := by
  ext j
  simp only [mem_support, Finset.mem_insert]
  constructor
  · rintro ⟨t, ht⟩
    induction t using Fin.lastCases with
    | last => exact Or.inl (by simpa [append] using ht.symm)
    | cast t => exact Or.inr ⟨t, by simpa [append] using ht⟩
  · rintro (hij | ⟨t, ht⟩)
    · exact ⟨Fin.last k, by simpa [append] using hij.symm⟩
    · exact ⟨t.castSucc, by simpa [append] using ht⟩

private theorem reveal_fiber (k : ℕ)
    (schedule : (t : Fin k) → ScheduleTable (X := X) t.val)
    (batch reference : (i : I) → X i) :
    reveal k schedule batch = reveal k schedule reference ↔
      ∀ i ∈ support (reveal k schedule reference), batch i = reference i := by
  induction k with
  | zero => simp [reveal, simulate, support]
  | succ k ih =>
    let h := reveal k (Fin.init schedule) reference
    let i := schedule (Fin.last k) h
    have href : reveal (k+1) schedule reference = append h i (reference i.val) := rfl
    rw [href, support_append]
    have hs := simulate_fiber k schedule (fun _ _ j => batch j.val) h i (reference i.val)
    change reveal (k+1) schedule batch = append h i (reference i.val) ↔ _ at hs
    rw [hs]
    change (reveal k (Fin.init schedule) batch = h ∧ _ ∧ _) ↔ _
    rw [ih]
    change ((∀ j ∈ support h, batch j = reference j) ∧ _ ∧ _) ↔ _
    simp [i, and_comm]

/-- Every read-once history preserves the law of an unread batch under independent inputs. -/
theorem reveal_next_mass [∀ i, MeasurableSpace (X i)] (μ : (i : I) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)]
    (k : ℕ) (schedule : (t : Fin (k+1)) → ScheduleTable (X := X) t.val)
    (h : History X k) (B : Set (X (schedule (Fin.last k) h).val)) :
    let i := schedule (Fin.last k) h
    Measure.pi μ {batch | reveal k (Fin.init schedule) batch = h ∧ batch i.val ∈ B} =
      Measure.pi μ {batch | reveal k (Fin.init schedule) batch = h} * μ i.val B := by
  classical
  let i := schedule (Fin.last k) h
  change Measure.pi μ {batch | reveal k (Fin.init schedule) batch = h ∧ batch i.val ∈ B} =
    Measure.pi μ {batch | reveal k (Fin.init schedule) batch = h} * μ i.val B
  by_cases hex : ∃ reference, reveal k (Fin.init schedule) reference = h
  · obtain ⟨reference, hreference⟩ := hex
    let s := support h
    have hi : i.val ∉ s := fun hmem => by
      obtain ⟨t, ht⟩ := (mem_support h i.val).1 hmem
      exact i.property t ht
    let R : (j : I) → Set (X j) := fun j => {reference j}
    let T : (j : I) → Set (X j) := Function.update R i.val B
    have hs : {batch | reveal k (Fin.init schedule) batch = h} = (s : Set I).pi R := by
      ext batch
      rw [Set.mem_ofPred_eq, ← hreference, reveal_fiber]
      change (∀ j ∈ support (reveal k (Fin.init schedule) reference), batch j = reference j) ↔
        batch ∈ (s : Set I).pi R
      rw [hreference]
      simp [Set.mem_pi, s, R]
    have hT : (s : Set I).pi T = (s : Set I).pi R := by
      ext batch
      simp only [Set.mem_pi, Finset.mem_coe]
      exact forall₂_congr fun j hj => by
        have hji : j ≠ i.val := fun e => hi (e ▸ hj)
        rw [show T j = R j from Function.update_of_ne hji B R]
    have hsplit : {batch | reveal k (Fin.init schedule) batch = h ∧ batch i.val ∈ B} =
        ((insert i.val s : Finset I) : Set I).pi T := by
      rw [Finset.coe_insert, Set.insert_pi, hT]
      ext batch
      change (reveal k (Fin.init schedule) batch = h ∧ batch i.val ∈ B) ↔
        (batch i.val ∈ T i.val ∧ batch ∈ (s : Set I).pi R)
      rw [show T i.val = B from Function.update_self i.val B R]
      simp only [← hs, Set.mem_ofPred_eq, and_comm]
    rw [hsplit, hs, Measure.pi_pi_finset, Measure.pi_pi_finset, Finset.prod_insert hi]
    rw [show T i.val = B from Function.update_self i.val B R, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      have hji : j ≠ i.val := fun e => hi (e ▸ hj)
      rw [show T j = R j from Function.update_of_ne hji B R]
  · have he : {batch | reveal k (Fin.init schedule) batch = h} = ∅ := by
      ext batch
      exact ⟨fun hb => (hex ⟨batch, hb⟩).elim, fun hw => hw.elim⟩
    have he' : {batch | reveal k (Fin.init schedule) batch = h ∧ batch i.val ∈ B} = ∅ := by
      ext batch
      exact ⟨fun hb => (hex ⟨batch, hb.1⟩).elim, fun hw => hw.elim⟩
    rw [he, he', measure_empty, zero_mul]

/-- A marginal error bound also bounds failure at an adaptively selected fresh command. -/
private theorem reveal_stage_failure_le [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : (i : I) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ)
    (schedule : (t : Fin (k+1)) → ScheduleTable (X := X) t.val)
    (B : (i : I) → Set (X i)) (ε : ℝ≥0∞) (hB : ∀ i, μ i (B i) ≤ ε) :
    Measure.pi μ {batch | let i := schedule (Fin.last k) (reveal k (Fin.init schedule) batch)
      batch i.val ∈ B i.val} ≤ ε := by
  classical
  let observed := reveal k (Fin.init schedule)
  let H : History X k → Set ((i : I) → X i) := fun h => {z | observed z = h}
  let F : History X k → Set ((i : I) → X i) := fun h =>
    {z | observed z = h ∧ z (schedule (Fin.last k) h).val ∈ B (schedule (Fin.last k) h).val}
  have hH : Pairwise (Disjoint on H) := by
    intro h g hne
    refine Set.disjoint_left.mpr ?_
    intro z hh hg
    exact hne (hh.symm.trans hg)
  have hFunion : {batch | let i := schedule (Fin.last k) (reveal k (Fin.init schedule) batch)
      batch i.val ∈ B i.val} = ⋃ h, F h := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, F]
    change z (schedule (Fin.last k) (observed z)).val ∈ _ ↔ _
    exact ⟨fun hz => ⟨observed z, rfl, hz⟩, by rintro ⟨h, rfl, hz⟩; exact hz⟩
  have hHunion : (⋃ h, H h) = Set.univ := by
    ext z
    simpa only [Set.mem_iUnion, Set.mem_univ, iff_true] using (show ∃ h, z ∈ H h from ⟨observed z,rfl⟩)
  have hSum : (∑ h, Measure.pi μ (H h)) = 1 := by
    calc
      (∑ h, Measure.pi μ (H h)) = ∑' h : History X k, Measure.pi μ (H h) := by symm; apply tsum_fintype
      _ = Measure.pi μ (⋃ h, H h) :=
        (measure_iUnion hH (fun _ => Set.to_countable _ |>.measurableSet)).symm
      _ = 1 := by rw [hHunion, measure_univ]
  rw [hFunion]
  calc
    Measure.pi μ (⋃ h, F h) ≤ ∑ h, Measure.pi μ (F h) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ h, Measure.pi μ (H h) * ε := by
      apply Finset.sum_le_sum
      intro h _
      have e := reveal_next_mass μ k schedule h (B (schedule (Fin.last k) h).val)
      rw [e]
      gcongr
      exact hB _
    _ = ε := by rw [← Finset.sum_mul, hSum, one_mul]

/-- Failure at any of the scheduled stages has probability at most the sum of the stage bounds. -/
private theorem reveal_failure_le [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : (i : I) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (n : ℕ)
    (schedule : (t : Fin n) → ScheduleTable (X := X) t.val)
    (B : (i : I) → Set (X i)) (ε : ℝ≥0∞) (hB : ∀ i, μ i (B i) ≤ ε) :
    Measure.pi μ {batch | ∃ t : Fin n,
      (let history := reveal t.val (fun j => schedule (j.castLE (Nat.le_of_lt t.isLt))) batch
       let i := schedule t history
       batch i.val ∈ B i.val)} ≤ n * ε := by
  classical
  let E (t : Fin n) : Set ((i : I) → X i) := {batch |
    (let history := reveal t.val (fun j => schedule (j.castLE (Nat.le_of_lt t.isLt))) batch
     let i := schedule t history
     batch i.val ∈ B i.val)}
  have hE : {batch | ∃ t, batch ∈ E t} = ⋃ t, E t := Set.ofPred_exists (fun t z => z ∈ E t)
  change Measure.pi μ {batch | ∃ t, batch ∈ E t} ≤ _
  rw [hE]
  calc
    Measure.pi μ (⋃ t, E t) ≤ ∑ t, Measure.pi μ (E t) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _t : Fin n, ε := by
      apply Finset.sum_le_sum
      intro t _
      let short : (j : Fin (t.val+1)) → ScheduleTable (X := X) j.val :=
        fun j => schedule (j.castLE t.isLt)
      have hinit : Fin.init short = fun (j : Fin t.val) => schedule (j.castLE (Nat.le_of_lt t.isLt)) := by
        funext j
        rfl
      have hshort := reveal_stage_failure_le μ t.val short B ε hB
      rw [hinit] at hshort
      exact hshort
    _ = n * ε := by simp [nsmul_eq_mul]

section BatchMean
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem empirical_mean_subgaussian (ν : Measure Ω) [IsProbabilityMeasure ν]
    (m : ℕ) (hm : 0 < m) (f : Ω → ℝ) (hf : Measurable f) (A : ℝ)
    (hA : ∀ᵐ ω ∂ν, f ω ∈ Set.Icc 0 A) :
    HasSubgaussianMGF (fun batch : Fin m → Ω => (∑ j, f (batch j)) / m - ∫ ω, f ω ∂ν)
      (‖A‖₊ ^ 2 / (4 * m)) (Measure.pi fun _ => ν) := by
  let expectation := ∫ ω, f ω ∂ν
  let centered := fun ω => f ω - expectation
  let variance : ℝ≥0 := (‖A‖₊ / 2) ^ 2
  let laws : Fin m → Measure Ω := fun _ => ν
  have hcenter : HasSubgaussianMGF centered variance ν := by
    simpa [centered, expectation, variance] using hasSubgaussianMGF_of_mem_Icc hf.aemeasurable hA
  have hcoordinate (j : Fin m) :
      HasSubgaussianMGF (fun batch : Fin m → Ω => centered (batch j)) variance (Measure.pi laws) := by
    have heval := measurePreserving_eval laws j
    have hmap : HasSubgaussianMGF centered variance ((Measure.pi laws).map (Function.eval j)) := by
      rw [heval.map_eq]
      exact hcenter
    exact hmap.of_map heval.measurable.aemeasurable
  have hind : iIndepFun (fun j (batch : Fin m → Ω) => centered (batch j)) (Measure.pi laws) :=
    iIndepFun_pi (fun _ => hcenter.aemeasurable)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ)
    (fun j _ => hcoordinate j)
  have hscale := hsum.const_mul ((m : ℝ)⁻¹)
  convert hscale using 1
  · funext batch
    dsimp [centered]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, expectation]
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  · apply NNReal.eq
    change ((‖A‖₊ ^ 2 / (4 * m) : ℝ≥0) : ℝ) =
      ((m : ℝ)⁻¹) ^ 2 * ((∑ _ : Fin m, variance : ℝ≥0) : ℝ)
    simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast,
      coe_nnnorm, Real.norm_eq_abs, variance, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
    ring

/-- The mean of the samples in one replicate batch. -/
noncomputable def empiricalMean {m : ℕ} (f : Ω → ℝ) (batch : Fin m → Ω) : ℝ :=
  (∑ j, f (batch j)) / m

private theorem batch_failure_le (ν : Measure Ω) [IsProbabilityMeasure ν]
    (m : ℕ) (hm : 0 < m) (f : Ω → ℝ) (hf : Measurable f) (A : ℝ) (hA : 0 < A)
    (hrange : ∀ᵐ ω ∂ν, f ω ∈ Set.Icc 0 A) {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi fun _ : Fin m => ν)
      {batch : Fin m → Ω | η < |empiricalMean f batch - ∫ ω, f ω ∂ν|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * m * η ^ 2 / A ^ 2)) := by
  let P := Measure.pi fun _ : Fin m => ν
  let error := fun batch : Fin m → Ω => empiricalMean f batch - ∫ ω, f ω ∂ν
  have hsub := empirical_mean_subgaussian ν m hm f hf A hrange
  have hsubset : {batch | η < |error batch|} ⊆ {batch | η ≤ error batch} ∪
      {batch | η ≤ -error batch} := by
    intro batch h
    exact (le_abs).mp (show η < |error batch| from h).le
  have hexp : -(η ^ 2) / (2 * (↑(‖A‖₊ ^ 2 / (4 * m) : ℝ≥0) : ℝ)) =
      -2 * m * η ^ 2 / A ^ 2 := by
    simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
      NNReal.coe_natCast, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hA]
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
    ring
  have hupper := hsub.measure_ge_le hη
  have hlower := hsub.neg.measure_ge_le hη
  have hupper' : P.real {batch | η ≤ error batch} ≤ Real.exp (-2 * m * η ^ 2 / A ^ 2) := by
    simpa only [P, error, empiricalMean, hexp] using hupper
  have hlower' : P.real {batch | η ≤ -error batch} ≤ Real.exp (-2 * m * η ^ 2 / A ^ 2) := by
    simpa only [P, error, empiricalMean, Pi.neg_apply, hexp] using hlower
  change P {batch | η < |error batch|} ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    P.real {batch | η < |error batch|} ≤ P.real ({batch | η ≤ error batch} ∪
        {batch | η ≤ -error batch}) := measureReal_mono hsubset
    _ ≤ P.real {batch | η ≤ error batch} + P.real {batch | η ≤ -error batch} :=
      measureReal_union_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add hupper' hlower'

/-- The empirical mean at the stage's selected command, with the batch selected from the actual history. -/
noncomputable def selectedMean {m n : ℕ}
    (schedule : (t : Fin n) → ScheduleTable (X := fun _ : I => Fin m → Ω) t.val)
    (f : I → Ω → ℝ) (t : Fin n) (batch : I → Fin m → Ω) : ℝ :=
  let history := reveal t.val (fun j => schedule (j.castLE t.isLt.le)) batch
  let i := (schedule t history).val
  empiricalMean (f i) (batch i)

/-- The union bound counts the batches actually revealed by a read-once policy. -/
theorem reveal_mean_failure_le [Fintype Ω] [Nonempty Ω] [MeasurableSingletonClass Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (m n : ℕ) (hm : 0 < m)
    (f : I → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (A : ℝ) (hA : 0 < A)
    (hrange : ∀ i, ∀ᵐ ω ∂ν, f i ω ∈ Set.Icc 0 A) {η : ℝ} (hη : 0 ≤ η)
    (schedule : (t : Fin n) → ScheduleTable (X := fun _ : I => Fin m → Ω) t.val) :
    let μ := fun _ : I => Measure.pi fun _ : Fin m => ν
    Measure.pi μ {batch | ∃ t : Fin n,
      (let history := reveal t.val (fun j => schedule (j.castLE (Nat.le_of_lt t.isLt))) batch
       let i := (schedule t history).val
       η < |selectedMean schedule f t batch - ∫ ω, f i ω ∂ν|)} ≤
      (n : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-2 * m * η ^ 2 / A ^ 2)) := by
  let μ := fun _ : I => Measure.pi fun _ : Fin m => ν
  let B (i : I) : Set (Fin m → Ω) :=
    {batch | η < |empiricalMean (f i) batch - ∫ ω, f i ω ∂ν|}
  exact reveal_failure_le μ n schedule B _
    (fun i => batch_failure_le ν m hm (f i) (hf i) A hA (hrange i) hη)

end BatchMean

end D5.S3.Estimation.DataProcessing.OrderedCoordinateHistoryInterpreter

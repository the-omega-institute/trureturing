/- GID: D5/S3/Combinatorics/Graph/Graphon/SampledHostCuts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Graphon/SampledHostCuts
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: A sampled host obeys simultaneous balanced cut bounds with probability tending to one. -/

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic
import D5.S3.Combinatorics.Graph.Graphon.MacroscopicCuts
import Mathlib.Probability.Moments.SubGaussian
import D5.S3.Combinatorics.Graph.Graphon.KernelCutGap

/-! A sampled host obeys simultaneous balanced cut bounds with probability tending to one. -/

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Graphon

variable {V X Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace X]
    [MeasurableSpace Ω] {ν : Measure X} {μ : Measure Ω} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ]

/-- The single global error budget for all cuts uses only off-diagonal sample pairs. -/
noncomputable def sampleKernelError (Xv : V → Ω → X) (D : X × X → ℝ) (ω : Ω) : ℝ :=
  ∑ uv ∈ (Finset.univ : Finset (V × V)).filter (fun uv => uv.1 ≠ uv.2),
    D (Xv uv.1 ω, Xv uv.2 ω)

omit [IsProbabilityMeasure ν] in
/-- Each off-diagonal sample pair has the product law. Linearity and Markov's inequality
do not require independence of the error variables indexed by overlapping pairs. -/
theorem sampleKernelError_prob_le (Xv : V → Ω → X)
    (hm : ∀ i, Measurable (Xv i)) (hi : iIndepFun Xv μ)
    (hlaw : ∀ i, μ.map (Xv i) = ν)
    {D : X × X → ℝ} (hD : Measurable D) (hb : ∀ z, D z ∈ Set.Icc (0 : ℝ) 1)
    (hn : 0 < Fintype.card V) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t * (Fintype.card V : ℝ)^2 ≤ sampleKernelError Xv D ω} ≤
      (∫ z, D z ∂(ν.prod ν)) / t := by
  let s := (Finset.univ : Finset (V × V)).filter (fun uv => uv.1 ≠ uv.2)
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hmD (uv : V × V) : Measurable (fun ω => D (Xv uv.1 ω, Xv uv.2 ω)) :=
    hD.comp ((hm uv.1).prodMk (hm uv.2))
  have hiD (uv : V × V) : Integrable (fun ω => D (Xv uv.1 ω, Xv uv.2 ω)) μ :=
    Integrable.of_mem_Icc 0 1 (hmD uv).aemeasurable (ae_of_all _ fun ω => hb _)
  have hmean (uv : V × V) (huv : uv ∈ s) :
      (∫ ω, D (Xv uv.1 ω, Xv uv.2 ω) ∂μ) = ∫ z, D z ∂(ν.prod ν) := by
    have hne : uv.1 ≠ uv.2 := (Finset.mem_filter.mp huv).2
    have hpair := (hi.indepFun hne).map_prod_eq_prod_map_map (hm uv.1).aemeasurable
      (hm uv.2).aemeasurable
    rw [hlaw, hlaw] at hpair
    rw [← hpair, integral_map ((hm uv.1).prodMk (hm uv.2)).aemeasurable
      hD.aestronglyMeasurable]
  have hInt : Integrable (sampleKernelError Xv D) μ :=
    integrable_finsetSum s (fun uv _ => hiD uv)
  have hnon : 0 ≤ᵐ[μ] sampleKernelError Xv D := ae_of_all _ fun ω =>
    Finset.sum_nonneg fun uv _ => (hb (Xv uv.1 ω, Xv uv.2 ω)).1
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnon hInt (t * n^2)
  have hcard : (s.card : ℝ) ≤ n^2 := by
    have h' := Finset.card_le_card (Finset.filter_subset (s := (Finset.univ : Finset (V × V)))
      (fun uv => uv.1 ≠ uv.2))
    simpa [s, n, Fintype.card_prod, Nat.cast_mul, pow_two] using
      (Nat.cast_le (α := ℝ)).mpr h'
  have hIntBound : (∫ ω, sampleKernelError Xv D ω ∂μ) ≤
      n^2 * ∫ z, D z ∂(ν.prod ν) := by
    change (∫ ω, ∑ uv ∈ s, D (Xv uv.1 ω, Xv uv.2 ω) ∂μ) ≤ _
    rw [integral_finsetSum _ (fun uv _ => hiD uv)]
    calc
      _ = ∑ uv ∈ s, ∫ z, D z ∂(ν.prod ν) := Finset.sum_congr rfl hmean
      _ = (s.card : ℝ) * ∫ z, D z ∂(ν.prod ν) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (integral_nonneg fun z => (hb z).1)
  apply (le_div_iff₀ ht).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn')
  calc
    _ = (t * n^2) * μ.real {ω | t * n^2 ≤ sampleKernelError Xv D ω} := by ring
    _ ≤ n^2 * ∫ z, D z ∂(ν.prod ν) := hmarkov.trans hIntBound
    _ = _ := mul_comm _ _


end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal

namespace D5.S3.Combinatorics.Graph.Graphon

variable {Ω E V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Lower-tail Hoeffding for a sum of conditionally fixed, independent edge variables. -/
theorem edge_sum_lower_tail (Y : E → Ω → ℝ)
    (hm : ∀ e, Measurable (Y e)) (hi : iIndepFun Y μ)
    (hb : ∀ e ω, Y e ω ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset E) {t M : ℝ} (ht : 0 < t) (_hM : 0 < M) (hcard : (s.card : ℝ) ≤ M) :
    μ.real {ω | t ≤ ∑ e ∈ s, ((∫ z, Y e z ∂μ) - Y e ω)} ≤
      Real.exp (-(2 * t ^ 2 / M)) := by
  by_cases hs : s = ∅
  · simp [hs, ht.not_ge, Real.exp_nonneg]
  let Z (e : E) (ω : Ω) := (∫ z, Y e z ∂μ) - Y e ω
  have hZi : iIndepFun Z μ :=
    hi.comp (fun e y => (∫ z, Y e z ∂μ) - y) (fun _ => measurable_const.sub measurable_id)
  have hZ (e : E) : HasSubgaussianMGF (Z e) (1/4 : ℝ≥0) μ := by
    have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (hm e).aemeasurable
      (ae_of_all _ (hb e))).neg
    convert h using 1
    · ext ω
      exact (neg_sub _ _).symm
    · norm_num
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZi
    (c := fun _ => (1/4 : ℝ≥0)) (s := s) (fun e _ => hZ e) ht.le).trans ?_
  rw [Real.exp_le_exp]
  have hpos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat]
  have heq : (-t ^ 2) / (2 * ((s.card : ℝ) * (1 / 4))) = -(2 * t ^ 2 / (s.card : ℝ)) := by
    field_simp
    ring
  rw [heq, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) hpos hcard

variable [Fintype V] [DecidableEq V]

/-- Crossing pairs are counted once, with their first coordinate on the cut side. -/
noncomputable def weightedCrossing (w : Sym2 V → ℝ) (A : Finset V) : ℝ :=
  ∑ uv ∈ A ×ˢ (Finset.univ \ A), w s(uv.1, uv.2)

/-- A simultaneous lower-tail bound for the realized host, given its type weights. -/
theorem host_badCuts_prob_le (Z : Sym2 V → Ω → Fin 3) (w : Sym2 V → ℝ)
    (hZ : ∀ e, Measurable (Z e)) (hInd : iIndepFun Z μ)
    (hw : ∀ e, (∫ ω, (if Z e ω = 0 then (1 : ℝ) else 0) ∂μ) = w e)
    {γ ρ η : ℝ} (hη : 0 < η) (hn : 0 < Fintype.card V)
    (hmean : ∀ A : Finset V, MacroscopicSide γ A →
      (ρ + η) * (Fintype.card V : ℝ)^2 ≤ weightedCrossing w A) :
    μ.real {ω | ¬ HasMacroscopicCutBound (cutGraph Z 1 ω) γ ρ} ≤
      (2 : ℝ) ^ Fintype.card V * Real.exp (-(2 * η^2 * (Fintype.card V : ℝ)^2)) := by
  classical
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  let Y (e : Sym2 V) (ω : Ω) : ℝ := if Z e ω = 0 then 1 else 0
  have hYm (e : Sym2 V) : Measurable (Y e) :=
    (Measurable.of_discrete (f := fun z : Fin 3 => if z = 0 then (1 : ℝ) else 0)).comp (hZ e)
  have hYi : iIndepFun Y μ := hInd.comp
    (fun (_ : Sym2 V) z => if z = 0 then (1 : ℝ) else 0) (fun _ => Measurable.of_discrete)
  have hYb (e : Sym2 V) (ω : Ω) : Y e ω ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : Z e ω = 0 <;> simp [Y, h]
  let pairs (A : Finset V) := A ×ˢ (Finset.univ \ A)
  let edge (uv : V × V) : Sym2 V := s(uv.1, uv.2)
  let deficit (A : Finset V) : Set Ω :=
    {ω | η * n^2 ≤ ∑ e ∈ (pairs A).image edge, ((∫ z, Y e z ∂μ) - Y e ω)}
  have hinj (A : Finset V) : Set.InjOn edge (pairs A : Set (V × V)) := by
    intro u hu v hv huv
    simp only [Finset.mem_coe, pairs, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at hu hv
    rcases Sym2.eq_iff.mp huv with h | h
    · exact Prod.ext h.1 h.2
    · exact (hv.2 (h.1 ▸ hu.1)).elim
  have hsub : {ω | ¬ HasMacroscopicCutBound (cutGraph Z 1 ω) γ ρ} ⊆ ⋃ A, deficit A := by
    intro ω hω
    change ¬ ∀ A : Finset V, MacroscopicSide γ A → _ at hω
    push Not at hω
    obtain ⟨A, hA, hsmall⟩ := hω
    refine Set.mem_iUnion.mpr ⟨A, ?_⟩
    change η * n^2 ≤ ∑ e ∈ (pairs A).image edge, ((∫ z, Y e z ∂μ) - Y e ω)
    rw [Finset.sum_image (hinj A), Finset.sum_sub_distrib]
    simp_rw [show ∀ e, (∫ z, Y e z ∂μ) = w e from hw]
    change η * n^2 ≤ weightedCrossing w A - ∑ uv ∈ pairs A, Y (edge uv) ω
    have hedge : (∑ uv ∈ pairs A, Y (edge uv) ω) =
        ((crossingEdges (cutGraph Z 1 ω) A (Finset.univ \ A)).card : ℝ) := by
      classical
      rw [crossingEdges, Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro uv huv
      have hmem := Finset.mem_product.mp huv
      have hne : uv.1 ≠ uv.2 := fun h => (Finset.mem_sdiff.mp hmem.2).2 (h ▸ hmem.1)
      have hequiv : (cutGraph Z 1 ω).Adj uv.1 uv.2 ↔ Z (edge uv) ω = 0 := by
        rw [cutGraph_adj, and_iff_left hne]
        change Z (edge uv) ω < 1 ↔ Z (edge uv) ω = 0
        omega
      simp only [hequiv]
      by_cases he : Z (edge uv) ω = 0 <;> simp [Y, he]
    rw [hedge]
    have h := hmean A hA
    change ρ * n^2 > _ at hsmall
    nlinarith only [h, hsmall]
  have hbound (A : Finset V) :
      μ.real (deficit A) ≤ Real.exp (-(2 * η^2 * n^2)) := by
    have hcard : (((pairs A).image edge).card : ℝ) ≤ n^2 := by
      calc
        _ ≤ ((pairs A).card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ ≤ n^2 := by
          simp only [pairs, Finset.card_product, Nat.cast_mul, pow_two]
          exact mul_le_mul (Nat.cast_le.mpr A.card_le_univ)
            (Nat.cast_le.mpr (Finset.univ \ A).card_le_univ) (by positivity) hn'.le
    have hb := edge_sum_lower_tail Y hYm hYi hYb ((pairs A).image edge)
      (mul_pos hη (sq_pos_of_pos hn')) (sq_pos_of_pos hn') hcard
    convert hb using 2
    field_simp
  calc
    _ ≤ μ.real (⋃ A, deficit A) := measureReal_mono hsub
    _ ≤ ∑ A, μ.real (deficit A) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Finset V, Real.exp (-(2 * η^2 * n^2)) := Finset.sum_le_sum fun A _ => hbound A
    _ = _ := by simp [n, Fintype.card_finset]


end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory Set ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology unitInterval

namespace D5.S3.Combinatorics.Graph.Graphon

variable {V C X : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]

/-- The mass of each type cell. -/
noncomputable def cellMass (μ : Measure X) (q : X → C) (i : C) : ℝ :=
  μ.real (q ⁻¹' {i})

/-- The sample's mass in each cell, normalized by the size of the whole sample. -/
noncomputable def empiricalMass (q : V → C) (A : Finset V) (i : C) : ℝ :=
  ((A.filter (fun v => q v = i)).card : ℝ) / Fintype.card V

omit [DecidableEq C] in
private theorem cellMass_sum {μ : Measure X} [IsProbabilityMeasure μ]
    {q : X → C} (hq : Measurable q) : ∑ i, cellMass μ q i = 1 := by
  classical
  unfold cellMass
  rw [← measureReal_iUnion_fintype]
  · have h : ⋃ i : C, q ⁻¹' ({i} : Set C) = univ := by ext x; simp
    rw [h, probReal_univ]
  · intro i j hij
    exact Disjoint.preimage q (by simpa using hij)
  · exact fun _ => (measurableSet_singleton _).preimage hq

omit [DecidableEq C] in
private theorem integral_comp_cell {μ : Measure X} [IsProbabilityMeasure μ]
    {q : X → C} (hq : Measurable q) (t : C → ℝ) :
    (∫ x, t (q x) ∂μ) = ∑ i, cellMass μ q i * t i := by
  classical
  have h (x : X) : t (q x) = ∑ i : C, (q ⁻¹' {i}).indicator (fun _ => t i) x := by
    rw [Finset.sum_eq_single (q x)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  simp_rw [h]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [integral_indicator ((measurableSet_singleton _).preimage hq), setIntegral_const]
      rfl
  · exact fun i _ => (integrable_const _).indicator ((measurableSet_singleton _).preimage hq)

omit [DecidableEq C] in
private theorem step_fractionalCut {μ : Measure X} [IsProbabilityMeasure μ]
    {q : X → C} (hq : Measurable q) (c : C → C → ℝ) (t : C → ℝ) :
    fractionalCut μ (fun z => c (q z.1) (q z.2)) (fun x => t (q x)) =
      ∑ i, ∑ j, c i j * (cellMass μ q i * t i) * (cellMass μ q j * (1 - t j)) := by
  have hi : Integrable
      (fun z : X × X => c (q z.1) (q z.2) * (t (q z.1) * (1 - t (q z.2)))) (μ.prod μ) := by
    let a (v : C × C) := c v.1 v.2 * (t v.1 * (1 - t v.2))
    have hmi : Measurable (fun z : X × X => a (q z.1, q z.2)) :=
      (measurable_of_finite (f := a)).comp ((hq.comp measurable_fst).prodMk (hq.comp measurable_snd))
    obtain ⟨b, hb⟩ := (Set.finite_range a).bddAbove
    obtain ⟨l, hl⟩ := (Set.finite_range a).bddBelow
    exact Integrable.of_mem_Icc l b hmi.aemeasurable
      (ae_of_all _ fun z => ⟨hl (Set.mem_range_self (q z.1, q z.2)),
        hb (Set.mem_range_self (q z.1, q z.2))⟩)
  rw [fractionalCut, integral_prod _ hi]
  have inner (x : X) : (∫ y, c (q x) (q y) * (t (q x) * (1 - t (q y))) ∂μ) =
      ∑ j, cellMass μ q j * (c (q x) j * (t (q x) * (1 - t j))) :=
    integral_comp_cell hq (fun j => c (q x) j * (t (q x) * (1 - t j)))
  simp_rw [inner]
  rw [integral_comp_cell hq (fun i => ∑ j, cellMass μ q j * (c i j * (t i * (1 - t j))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype V] [DecidableEq V] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem count_cell_sum (q : V → C) (A : Finset V) :
    ∑ i, (A.filter (fun v => q v = i)).card = A.card := by
  classical
  simpa using Finset.sum_card_fiberwise_eq_card_filter A (Finset.univ : Finset C) q

omit [DecidableEq V] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem empiricalMass_sum (q : V → C) (A : Finset V) :
    ∑ i, empiricalMass q A i = (A.card : ℝ) / Fintype.card V := by
  simp only [empiricalMass, ← Finset.sum_div, ← Nat.cast_sum, count_cell_sum]

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem empiricalMass_split (q : V → C) (A : Finset V) (i : C) :
    empiricalMass q Finset.univ i =
      empiricalMass q A i + empiricalMass q (Finset.univ \ A) i := by
  have heq : Finset.univ.filter (fun v => q v = i) =
      A.filter (fun v => q v = i) ∪ (Finset.univ \ A).filter (fun v => q v = i) := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hdisj : Disjoint (A.filter (fun v => q v = i))
      ((Finset.univ \ A).filter (fun v => q v = i)) := by
    simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    tauto
  simp only [empiricalMass, heq, Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_div]

omit [Fintype V] [DecidableEq V] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem sum_comp_cell (q : V → C) (A : Finset V) (f : C → ℝ) :
    ∑ v ∈ A, f (q v) = ∑ i, ((A.filter (fun v => q v = i)).card : ℝ) * f i := by
  classical
  symm
  simp only [← nsmul_eq_mul, ← Finset.sum_const]
  have h := Finset.sum_fiberwise_eq_sum_filter A (Finset.univ : Finset C) q (fun v => f (q v))
  simp only [Finset.mem_univ, Finset.filter_true] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v hv => by
    rw [(Finset.mem_filter.mp hv).2]

/-- A weighted crossing-sum bound for every cut of a sample satisfying a cell mass bound and
an off-diagonal kernel error bound. -/
theorem weighted_cut_bound_of_cell_counts {μ : Measure X} [IsProbabilityMeasure μ]
    {W : X × X → ℝ} (hW : Measurable W) (hW01 : ∀ z, W z ∈ Icc (0 : ℝ) 1)
    {q : X → C} (hq : Measurable q) (c : C → C → ℝ)
    (hc : ∀ i j, c i j ∈ Icc (0 : ℝ) 1) (x : V → X)
    {γ ρ L d R : ℝ}
    (hgap : ∀ f : X → ℝ, Measurable f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      (∫ x, f x ∂μ) ∈ Icc (γ / 2) (1 - γ / 2) → ρ ≤ fractionalCut μ W f)
    (hL : (∫ z, |W z - c (q z.1) (q z.2)| ∂(μ.prod μ)) ≤ L)
    (hd : rowError (empiricalMass (q ∘ x) Finset.univ) (cellMass μ q) ≤ d)
    (hdγ : d ≤ γ / 2)
    (hR : sampleKernelError (fun v (_ : Unit) => x v)
      (fun z => |W z - c (q z.1) (q z.2)|) () ≤ R * (Fintype.card V : ℝ)^2)
    (hn : 0 < Fintype.card V) (A : Finset V) (hA : MacroscopicSide γ A) :
    (ρ - L - 2 * d - R) * (Fintype.card V : ℝ)^2 ≤
      ∑ uv ∈ A ×ˢ (Finset.univ \ A), W (x uv.1, x uv.2) := by
  classical
  let p := empiricalMass (q ∘ x) Finset.univ
  let a := empiricalMass (q ∘ x) A
  let b := empiricalMass (q ∘ x) (Finset.univ \ A)
  let m := cellMass μ q
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have ha (i : C) : 0 ≤ a i := by dsimp [a, empiricalMass]; positivity
  have hb (i : C) : 0 ≤ b i := by dsimp [b, empiricalMass]; positivity
  obtain ⟨t, ht, hta, htb⟩ :=
    exists_cell_fractions p a b ha hb (empiricalMass_split (q ∘ x) A)
  have hps : ∑ i, p i = 1 := by
    simp [p, empiricalMass_sum, hn'.ne', n]
  have hms : ∑ i, m i = 1 := cellMass_sum hq
  have hm (i : C) : 0 ≤ m i := ENNReal.toReal_nonneg
  have hpn (i : C) : 0 ≤ p i := by dsimp [p, empiricalMass]; positivity
  have hsideLeft : γ ≤ ∑ i, a i := by
    rw [show (∑ i, a i) = (A.card : ℝ) / n from empiricalMass_sum (q ∘ x) A]
    exact (le_div_iff₀ hn').mpr hA.1
  have hsideRight : γ ≤ ∑ i, b i := by
    rw [show (∑ i, b i) = ((Finset.univ \ A).card : ℝ) / n from empiricalMass_sum (q ∘ x) _]
    exact (le_div_iff₀ hn').mpr hA.2
  let f : X → ℝ := fun x => t (q x)
  have hfm : Measurable f := (measurable_of_finite (f := t)).comp hq
  have hfb (x : X) : f x ∈ Icc (0 : ℝ) 1 := ht (q x)
  have hfμ : (∫ z, f z ∂μ) ∈ Icc (γ / 2) (1 - γ / 2) := by
    have hl := (fraction_mass_change p m t ht).trans hd
    have hr := (fraction_mass_change p m (fun i => 1 - t i)
      (fun i => ⟨sub_nonneg.mpr (ht i).2, sub_le_self 1 (ht i).1⟩)).trans hd
    simp only [hta] at hsideLeft
    simp only [htb] at hsideRight
    have heq : (∑ i, m i * (1 - t i)) = 1 - ∑ i, m i * t i := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hms]
    rw [heq] at hr
    rw [integral_comp_cell hq]
    exact ⟨by linarith [(abs_le.mp hl).2], by linarith [(abs_le.mp hr).2]⟩
  let U : X × X → ℝ := fun z => c (q z.1) (q z.2)
  have hUm : Measurable U := (measurable_of_finite (f := fun v : C × C => c v.1 v.2)).comp
    ((hq.comp measurable_fst).prodMk (hq.comp measurable_snd))
  have hWi : Integrable W (μ.prod μ) :=
    Integrable.of_mem_Icc 0 1 hW.aemeasurable (ae_of_all _ hW01)
  have hUi : Integrable U (μ.prod μ) :=
    Integrable.of_mem_Icc 0 1 hUm.aemeasurable (ae_of_all _ fun z => hc _ _)
  have hfi : Integrable f μ :=
    Integrable.of_mem_Icc 0 1 hfm.aemeasurable (ae_of_all _ hfb)
  have hσ := (fractionalCut_diff_le hWi hUi hfi hfb).trans hL
  have hpop : ρ - L ≤ fractionalCut μ U f := by
    linarith [hgap f hfm hfb hfμ, (abs_le.mp hσ).2]
  rw [step_fractionalCut hq] at hpop
  have hdiff := step_cut_mass_change p m t c hpn hm hps.le hms.le ht hc
  have hstep : ρ - L - 2 * d ≤ ∑ i, ∑ j, c i j * a i * b j := by
    simp only [← hta, ← htb] at hdiff
    linarith [(abs_le.mp hdiff).1]
  have hwEq : (∑ uv ∈ A ×ˢ (Finset.univ \ A), U (x uv.1, x uv.2)) =
      (∑ i, ∑ j, c i j * a i * b j) * n^2 := by
    rw [Finset.sum_product]
    have houter (u : V) : (∑ v ∈ Finset.univ \ A, U (x u, x v)) =
        ∑ j, (((Finset.univ \ A).filter (fun v => q (x v) = j)).card : ℝ) * c (q (x u)) j :=
      sum_comp_cell (q ∘ x) (Finset.univ \ A) (c (q (x u)))
    simp_rw [houter]
    let B := Finset.univ \ A
    let g (i : C) := ∑ j, ((B.filter (fun v => q (x v) = j)).card : ℝ) * c i j
    change (∑ u ∈ A, g ((q ∘ x) u)) = _
    rw [sum_comp_cell (q ∘ x) A g, Finset.sum_mul]
    dsimp [g]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a, b, empiricalMass, n]
    field_simp
    ring
  have hkernel : (∑ uv ∈ A ×ˢ (Finset.univ \ A), U (x uv.1, x uv.2)) -
      (∑ uv ∈ A ×ˢ (Finset.univ \ A), W (x uv.1, x uv.2)) ≤ R * n^2 := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.sum_le_sum (g := fun uv => |W (x uv.1, x uv.2) - U (x uv.1, x uv.2)|)
      (fun uv _ => by simpa only [neg_sub] using neg_le_abs (W (x uv.1, x uv.2) - U _))) ?_
    apply le_trans ?_ hR
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro uv huv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨hl, hr⟩ := Finset.mem_product.mp huv
      exact fun heq => (Finset.mem_sdiff.mp hr).2 (heq ▸ hl)
    · intro uv _ _
      exact abs_nonneg _
  have he := mul_le_mul_of_nonneg_right hstep (sq_nonneg n)
  rw [hwEq] at hkernel
  nlinarith only [he, hkernel]


end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory Set ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace D5.S3.Combinatorics.Graph.Graphon

variable {V C X Ω : Type*} [Fintype V] [Fintype C] [Nonempty C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace Ω] {ν : Measure X} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- All cell frequencies are controlled by a finite union of two-sided Bernoulli tails. -/
theorem rowError_prob_le {q : X → C} (hq : Measurable q)
    (Xv : V → Ω → X) (hm : ∀ i, Measurable (Xv i)) (hi : iIndepFun Xv μ)
    (hlaw : ∀ i, μ.map (Xv i) = ν)
    (hn : 0 < Fintype.card V) {d : ℝ} (hd : 0 < d) :
    μ.real {ω | d ≤ rowError (empiricalMass (fun v => q (Xv v ω)) Finset.univ) (cellMass ν q)} ≤
      (2 * Fintype.card C : ℝ) *
        Real.exp (-(2 * (d / Fintype.card C)^2 * Fintype.card V)) := by
  classical
  let n : ℝ := Fintype.card V
  let m : ℝ := Fintype.card C
  let τ := d / m
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hm' : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hτ : 0 < τ := div_pos hd hm'
  let p (ω : Ω) (j : C) := empiricalMass (fun v => q (Xv v ω)) Finset.univ j
  let a (j : C) := cellMass ν q j
  let Y (j : C) (v : V) (ω : Ω) : ℝ := if q (Xv v ω) = j then 1 else 0
  have hYm (j : C) (v : V) : Measurable (Y j v) :=
    Measurable.ite ((measurableSet_singleton j).preimage (hq.comp (hm v)))
      measurable_const measurable_const
  have hYi (j : C) : iIndepFun (Y j) μ := hi.comp (fun _ x => if q x = j then (1 : ℝ) else 0)
    fun _ => Measurable.ite ((measurableSet_singleton j).preimage hq) measurable_const measurable_const
  have hYb (j : C) (v : V) (ω : Ω) : Y j v ω ∈ Icc (0 : ℝ) 1 := by
    by_cases h : q (Xv v ω) = j <;> simp [Y, h]
  have hmean (j : C) (v : V) : (∫ ω, Y j v ω ∂μ) = a j := by
    let S := (q ∘ Xv v) ⁻¹' {j}
    have hmeas : MeasurableSet S := (measurableSet_singleton j).preimage (hq.comp (hm v))
    have heq : Y j v = S.indicator 1 := by
      funext ω
      by_cases h : q (Xv v ω) = j <;> simp [Y, S, h]
    rw [heq, integral_indicator_one hmeas]
    change μ.real ((Xv v) ⁻¹' (q ⁻¹' {j})) = ν.real (q ⁻¹' {j})
    simp only [Measure.real]
    rw [← Measure.map_apply (hm v) ((measurableSet_singleton j).preimage hq), hlaw]
  have hsum (j : C) (ω : Ω) : ∑ v, Y j v ω = p ω j * n := by
    rw [show (∑ v, Y j v ω) = ((Finset.univ.filter (fun v => q (Xv v ω) = j)).card : ℝ) from by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by by_cases h : q (Xv v ω) = j <;> simp [Y, h]]
    change _ = (_ / n) * n
    exact (div_mul_cancel₀ _ hn'.ne').symm
  have hlower (j : C) :
      μ.real {ω | τ ≤ a j - p ω j} ≤ Real.exp (-(2 * τ^2 * n)) := by
    have h := edge_sum_lower_tail (Y j) (hYm j) (hYi j) (hYb j) Finset.univ
      (mul_pos hτ hn') hn' (by simp [n])
    have heq (ω : Ω) : (∑ v, ((∫ z, Y j v z ∂μ) - Y j v ω)) =
        (a j - p ω j) * n := by
      rw [Finset.sum_sub_distrib, hsum]
      simp only [hmean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_mul]
      ring
    simp_rw [heq, mul_le_mul_iff_of_pos_right hn'] at h
    convert h using 2
    field_simp
  have hupper (j : C) :
      μ.real {ω | τ ≤ p ω j - a j} ≤ Real.exp (-(2 * τ^2 * n)) := by
    let Z (v : V) (ω : Ω) := 1 - Y j v ω
    have hZm v : Measurable (Z v) := measurable_const.sub (hYm j v)
    have hZi : iIndepFun Z μ :=
      (hYi j).comp (fun _ y => 1 - y) (fun _ => measurable_const.sub measurable_id)
    have hZb v ω : Z v ω ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (hYb j v ω).2, sub_le_self 1 (hYb j v ω).1⟩
    have hZmean (v : V) : (∫ ω, Z v ω ∂μ) = 1 - a j := by
      rw [show Z v = fun ω => 1 - Y j v ω by rfl, integral_sub (integrable_const 1)
        (Integrable.of_mem_Icc 0 1 (hYm j v).aemeasurable (ae_of_all _ (hYb j v))),
        hmean]
      simp
    have h := edge_sum_lower_tail Z hZm hZi hZb Finset.univ
      (mul_pos hτ hn') hn' (by simp [n])
    have heq (ω : Ω) : (∑ v, ((∫ z, Z v z ∂μ) - Z v ω)) =
        (p ω j - a j) * n := by
      simp_rw [hZmean, show ∀ v, 1 - a j - Z v ω = Y j v ω - a j from fun v => by
        dsimp [Z]; ring, Finset.sum_sub_distrib, hsum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_mul]
      ring
    simp_rw [heq, mul_le_mul_iff_of_pos_right hn'] at h
    convert h using 2
    field_simp
  have hsub : {ω | d ≤ rowError (p ω) a} ⊆
      ⋃ j, ({ω | τ ≤ a j - p ω j} ∪ {ω | τ ≤ p ω j - a j}) := by
    intro ω hω
    by_contra hbad
    have hsmall (j : C) : |p ω j - a j| < τ := by
      have hn : ω ∉ ({ω | τ ≤ a j - p ω j} ∪ {ω | τ ≤ p ω j - a j}) :=
        fun he => hbad (Set.mem_iUnion.mpr ⟨j, he⟩)
      rw [abs_lt]
      have hlow : ¬ τ ≤ a j - p ω j := fun h => hn (Or.inl h)
      have hhigh : ¬ τ ≤ p ω j - a j := fun h => hn (Or.inr h)
      exact ⟨by linarith only [lt_of_not_ge hlow], lt_of_not_ge hhigh⟩
    have h := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := C)) (fun j _ => hsmall j)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h
    change d ≤ ∑ j, |p ω j - a j| at hω
    have heq : m * τ = d := by dsimp [τ]; field_simp
    change (∑ j, |p ω j - a j|) < m * τ at h
    linarith
  calc
    _ ≤ μ.real (⋃ j, ({ω | τ ≤ a j - p ω j} ∪ {ω | τ ≤ p ω j - a j})) :=
      measureReal_mono hsub
    _ ≤ ∑ j, μ.real ({ω | τ ≤ a j - p ω j} ∪ {ω | τ ≤ p ω j - a j}) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : C, (Real.exp (-(2 * τ^2 * n)) + Real.exp (-(2 * τ^2 * n))) :=
      Finset.sum_le_sum fun j _ => (measureReal_union_le _ _).trans (add_le_add (hlower j) (hupper j))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring


end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology unitInterval

namespace D5.S3.Combinatorics.Graph.Graphon

/-- The common type law for a graphon sample. -/
noncomputable def graphonTypeLaw (n : ℕ) : Measure (Fin n → I) :=
  Measure.pi fun _ : Fin n => (volume : Measure I)

instance graphonTypeLaw_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (graphonTypeLaw n) := by unfold graphonTypeLaw; infer_instance

/-- A type vector has a bad weighted cut if any macroscopic side has too little weight. -/
def badWeightedCut (n : ℕ) (W : I × I → ℝ) (γ c : ℝ) : Set (Fin n → I) :=
  {x | ∃ A : Finset (Fin n), MacroscopicSide γ A ∧
    (∑ uv ∈ A ×ˢ (Finset.univ \ A), W (x uv.1, x uv.2)) < c * (n : ℝ)^2}

theorem measurableSet_badWeightedCut (n : ℕ) {W : I × I → ℝ} (hW : Measurable W)
    (γ c : ℝ) : MeasurableSet (badWeightedCut n W γ c) := by
  have heq : badWeightedCut n W γ c = ⋃ A : Finset (Fin n), ⋃ _ : MacroscopicSide γ A,
      {x | (∑ uv ∈ A ×ˢ (Finset.univ \ A), W (x uv.1, x uv.2)) < c * (n : ℝ)^2} := by
    ext x
    simp [badWeightedCut]
  rw [heq]
  apply MeasurableSet.iUnion
  intro A
  apply MeasurableSet.iUnion
  intro _
  exact measurableSet_lt (Finset.measurable_sum _ fun uv _ =>
    hW.comp ((measurable_pi_apply uv.1).prodMk (measurable_pi_apply uv.2))) measurable_const

/-- Simultaneous weighted cut concentration for i.i.d. uniform types. -/
theorem graphon_weighted_badCut_tendsto_zero {W : I × I → ℝ} (hW : Measurable W)
    (hW01 : ∀ z, W z ∈ Icc (0 : ℝ) 1) (hconn : KernelConnected volume W)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => (graphonTypeLaw n).real (badWeightedCut n W γ c))
      atTop (𝓝 0) := by
  obtain ⟨gap, hgap, hgapCut⟩ := unitInterval_uniform_fractionalCut_gap hW hW01 hconn (half_pos hγ)
  let d := min (γ / 2) (gap / 8)
  let R := gap / 8
  have hd : 0 < d := lt_min (half_pos hγ) (by positivity)
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨gap / 2, half_pos hgap, tendsto_order.mpr ⟨fun a ha =>
    Eventually.of_forall fun n => ha.trans_le measureReal_nonneg, fun ε hε => ?_⟩⟩
  have hTol : 0 < min (gap / 8) (ε * R / 2) := lt_min (by positivity) (by positivity)
  obtain ⟨k, c, hcv, hclose⟩ := exists_dyadic_L1 hW hW01 hTol
  let q := dyadicCell k
  let m : ℝ := (Fintype.card (Fin (2 ^ k + 1)) : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hq : Measurable q := measurable_dyadicCell k
  let D : I × I → ℝ := fun z => |W z - c (q z.1) (q z.2)|
  have hDm : Measurable D := continuous_abs.measurable.comp (hW.sub
    ((measurable_of_finite (f := fun uv : Fin (2 ^ k + 1) × Fin (2 ^ k + 1) => c uv.1 uv.2)).comp
      ((hq.comp measurable_fst).prodMk (hq.comp measurable_snd))))
  have hDb (z : I × I) : D z ∈ Icc 0 1 := by
    refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [(hW01 z).1, (hcv (q z.1) (q z.2)).2]
    · linarith [(hW01 z).2, (hcv (q z.1) (q z.2)).1]
  have hL : (∫ z, D z ∂((volume : Measure I).prod volume)) < gap / 8 :=
    hclose.trans_le (min_le_left _ _)
  have hE : (∫ z, D z ∂((volume : Measure I).prod volume)) / R < ε / 2 :=
    (div_lt_iff₀ hR).mpr (by linarith [hclose.trans_le (min_le_right (gap / 8) (ε * R / 2))])
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRowDecay : Tendsto (fun n : ℕ => (2 * m) * Real.exp (-(2 * (d / m)^2 * (n : ℝ))))
      atTop (𝓝 0) := by
    have hrate : 0 < 2 * (d / m)^2 := by positivity
    have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hNat.const_mul_atTop hrate)
    simpa only [Function.comp_def, mul_zero] using hExp.const_mul (2 * m)
  filter_upwards [eventually_gt_atTop (0 : ℕ), (tendsto_order.mp hRowDecay).2 _ (half_pos hε)]
    with n hn hdecay
  let Xv (i : Fin n) (x : Fin n → I) := x i
  let μ := graphonTypeLaw n
  have hXm (i : Fin n) : Measurable (Xv i) := measurable_pi_apply i
  have hXi : iIndepFun Xv μ := iIndepFun_pi (X := fun _ => id)
    (fun _ => measurable_id.aemeasurable)
  have hXlaw (i : Fin n) : μ.map (Xv i) = volume :=
    (measurePreserving_eval (fun _ : Fin n => (volume : Measure I)) i).map_eq
  have hn' : 0 < Fintype.card (Fin n) := by simpa using hn
  let B : Set (Fin n → I) := {x | d ≤ rowError (empiricalMass (q ∘ x) Finset.univ) (cellMass volume q)}
  let E : Set (Fin n → I) := {x | R * (n : ℝ)^2 ≤ sampleKernelError Xv D x}
  have hB : μ.real B < ε / 2 := by
    have hh := rowError_prob_le hq Xv hXm hXi hXlaw hn' hd
    exact hh.trans_lt (by simpa only [Fintype.card_fin, m] using hdecay)
  have hErr : μ.real E < ε / 2 := by
    have hh := sampleKernelError_prob_le Xv hXm hXi hXlaw hDm hDb hn' hR
    exact (by simpa only [Fintype.card_fin] using hh : μ.real E ≤ _).trans_lt hE
  have hSub : badWeightedCut n W γ (gap / 2) ⊆ B ∪ E := by
    rintro x ⟨A, hA, hlt⟩
    by_contra hx
    have hb : rowError (empiricalMass (q ∘ x) Finset.univ) (cellMass volume q) ≤ d :=
      le_of_not_ge fun h => hx (Or.inl h)
    have hs : sampleKernelError (fun v (_ : Unit) => x v) D () ≤
        R * (Fintype.card (Fin n) : ℝ)^2 := by
      simp only [Fintype.card_fin]
      exact le_of_not_ge fun h => hx (Or.inr h)
    have he := weighted_cut_bound_of_cell_counts hW hW01 hq c hcv x hgapCut hL.le hb
      (min_le_left _ _) hs hn' A hA
    simp only [Fintype.card_fin] at he
    have hcoef : gap / 2 ≤ gap - gap / 8 - 2 * d - R := by
      have hh : d ≤ gap / 8 := min_le_right _ _
      dsimp [R]
      linarith
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans he)) hlt
  refine (measureReal_mono hSub).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
  linarith


end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology unitInterval

namespace D5.S3.Combinatorics.Graph.Graphon

/-- The real-valued kernel of a graphon represented by interval-valued weights. -/
def graphonKernel (W : I → I → I) (z : I × I) : ℝ := W z.1 z.2

/-- Test each unordered pair's independent uniform mark at its graphon weight. -/
noncomputable def graphonHostStatus (W : I → I → I) (hSym : ∀ x y, W x y = W y x)
    {n : ℕ} (x : Fin n → I) (u : Sym2 (Fin n) → I) : ArrivalSample (Fin n) :=
  fun e => if u e ≤ fixedTypeWeights W hSym x e then 0 else 2

/-- Draw the uniform types and independent edge marks, then retain just the host statuses. -/
noncomputable def graphonHostLaw (W : I → I → I) (hSym : ∀ x y, W x y = W y x)
    (n : ℕ) : Measure (ArrivalSample (Fin n)) :=
  ((graphonTypeLaw n).prod (Measure.pi fun _ : Sym2 (Fin n) => (volume : Measure I))).map
    (fun s => graphonHostStatus W hSym s.1 s.2)

private theorem measurable_fixedTypeWeights_host {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W))
    {n : ℕ} (e : Sym2 (Fin n)) :
    Measurable (fun x : Fin n → I => fixedTypeWeights W hSym x e) := by
  induction e using Sym2.ind with
  | h i j =>
    change Measurable (fun x : Fin n → I => W (x i) (x j))
    have hp : Measurable (fun x : Fin n → I => (x i, x j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hW.comp hp

theorem measurable_graphonHostStatus {W : I → I → I} (hSym : ∀ x y, W x y = W y x)
    (hW : Measurable (Function.uncurry W)) (n : ℕ) :
    Measurable (fun s : (Fin n → I) × (Sym2 (Fin n) → I) => graphonHostStatus W hSym s.1 s.2) := by
  apply Measurable.of_eval
  intro e
  exact Measurable.ite
    (measurableSet_le ((measurable_pi_apply e).comp measurable_snd)
      ((measurable_fixedTypeWeights_host hSym hW e).comp measurable_fst))
    measurable_const measurable_const

theorem graphonHostLaw_isProbabilityMeasure {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W)) (n : ℕ) :
    IsProbabilityMeasure (graphonHostLaw W hSym n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_graphonHostStatus hSym hW n).aemeasurable).mpr inferInstance

private theorem real_prod_sections {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (A × B)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ x, ν.real (Prod.mk x ⁻¹' S) ∂μ := by
  rw [← integral_indicator_one hS]
  have hi : Integrable (S.indicator (1 : A × B → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [integral_prod _ hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hpre : MeasurableSet (Prod.mk x ⁻¹' S) := hS.preimage measurable_prodMk_left
  have hfun (y : B) :
      S.indicator (1 : A × B → ℝ) (x, y) = (Prod.mk x ⁻¹' S).indicator (1 : B → ℝ) y := by
    by_cases h : (x, y) ∈ S <;> simp [h]
  simp_rw [hfun]
  exact integral_indicator_one hpre

/-- The realized graphon host satisfies the full, simultaneous macroscopic cut premise
with probability tending to one. -/
theorem graphonHost_badCut_tendsto_zero {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W))
    (hconn : KernelConnected volume (graphonKernel W))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ ρ : ℝ, 0 < ρ ∧ Tendsto (fun n => (graphonHostLaw W hSym n).real
      {s | ¬ HasMacroscopicCutBound (cutGraph pairStatus 1 s) γ ρ}) atTop (𝓝 0) := by
  have hm : Measurable (graphonKernel W) := measurable_subtype_coe.comp hW
  obtain ⟨c, hc, hDecay⟩ :=
    graphon_weighted_badCut_tendsto_zero hm (fun z => (W z.1 z.2).property) hconn hγ
  let ρ := c / 2
  have hρ : 0 < ρ := half_pos hc
  let b (n : ℕ) := (2 : ℝ)^n * Real.exp (-(2 * ρ^2 * (n : ℝ)^2))
  have hExp : Tendsto b atTop (𝓝 0) := by
    have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hrate : 0 < 2 * ρ^2 := by positivity
    have hlin : Tendsto (fun n : ℕ => 2 * ρ^2 * (n : ℝ) - Real.log 2) atTop atTop :=
      by simpa only [sub_eq_add_neg] using
        (hNat.const_mul_atTop hrate).atTop_add (tendsto_const_nhds (x := -Real.log 2))
    have hquad : Tendsto (fun n : ℕ => (n : ℝ) * (2 * ρ^2 * (n : ℝ) - Real.log 2)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hlin
      filter_upwards [hNat.eventually_ge_atTop 1, hlin.eventually_ge_atTop 0] with n hn hl
      exact le_mul_of_one_le_left hl hn
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hquad).congr ?_
    intro n
    dsimp [b, Function.comp_def]
    rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ)), ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    ring
  refine ⟨ρ, hρ, squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [add_zero] using hDecay.add hExp)⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let μ := graphonTypeLaw n
  let ν : Measure (Sym2 (Fin n) → I) := Measure.pi fun _ => (volume : Measure I)
  let bad : Set (ArrivalSample (Fin n)) := {s | ¬ HasMacroscopicCutBound (cutGraph pairStatus 1 s) γ ρ}
  let B := badWeightedCut n (graphonKernel W) γ c
  let S := (fun s : (Fin n → I) × (Sym2 (Fin n) → I) => graphonHostStatus W hSym s.1 s.2) ⁻¹' bad
  have hBad : MeasurableSet bad := MeasurableSet.of_discrete
  have hB : MeasurableSet B := measurableSet_badWeightedCut n hm γ c
  have hS : MeasurableSet S := hBad.preimage (measurable_graphonHostStatus hSym hW n)
  have hMap : (graphonHostLaw W hSym n).real bad = (μ.prod ν).real S := by
    unfold graphonHostLaw Measure.real
    rw [Measure.map_apply (measurable_graphonHostStatus hSym hW n) hBad]
  have hSlice (x : Fin n → I) : ν.real (Prod.mk x ⁻¹' S) ≤ B.indicator 1 x + b n := by
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact (measureReal_le_one (μ := ν)).trans (le_add_of_nonneg_right (by positivity))
    rw [Set.indicator_of_notMem hx, zero_add]
    let w (e : Sym2 (Fin n)) : ℝ := fixedTypeWeights W hSym x e
    let Z (e : Sym2 (Fin n)) (u : Sym2 (Fin n) → I) := pairStatus e (graphonHostStatus W hSym x u)
    let test (e : Sym2 (Fin n)) (u : I) : Fin 3 :=
      if u ≤ fixedTypeWeights W hSym x e then 0 else 2
    have ht (e : Sym2 (Fin n)) : Measurable (test e) :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    have hZm (e : Sym2 (Fin n)) : Measurable (Z e) := (ht e).comp (measurable_pi_apply e)
    have hZi : iIndepFun Z ν := iIndepFun_pi (X := test) fun e => (ht e).aemeasurable
    have hw (e : Sym2 (Fin n)) : (∫ u, (if Z e u = 0 then (1 : ℝ) else 0) ∂ν) = w e := by
      let A : Set (Sym2 (Fin n) → I) :=
        (fun u : Sym2 (Fin n) → I => u e) ⁻¹' Iic (fixedTypeWeights W hSym x e)
      have hA : MeasurableSet A := measurableSet_Iic.preimage (measurable_pi_apply e)
      have hEq (u : Sym2 (Fin n) → I) : (if Z e u = 0 then (1 : ℝ) else 0) = A.indicator 1 u := by
        change (if (if u e ≤ fixedTypeWeights W hSym x e then (0 : Fin 3) else 2) = 0
          then (1 : ℝ) else 0) = _
        by_cases hu : u e ≤ fixedTypeWeights W hSym x e <;> simp [A, hu]
      simp_rw [hEq]
      rw [integral_indicator_one hA, Measure.real,
        (measurePreserving_eval (fun _ : Sym2 (Fin n) => (volume : Measure I)) e).measure_preimage
          measurableSet_Iic.nullMeasurableSet,
        unitInterval.volume_Iic, ENNReal.toReal_ofReal (fixedTypeWeights W hSym x e).property.1]
    have hmean (A : Finset (Fin n)) (hA : MacroscopicSide γ A) :
        (ρ + ρ) * (Fintype.card (Fin n) : ℝ)^2 ≤ weightedCrossing w A := by
      have h := not_lt.mp (fun hh => hx ⟨A, hA, hh⟩)
      simpa only [ρ, add_halves, Fintype.card_fin, weightedCrossing, w, fixedTypeWeights_mk,
        graphonKernel] using h
    have hn' : 0 < Fintype.card (Fin n) := by simpa using hn
    have h := host_badCuts_prob_le Z w hZm hZi hw hρ hn' hmean
    change ν.real {u | ¬ HasMacroscopicCutBound (cutGraph Z 1 u) γ ρ} ≤ b n
    simpa only [b, Fintype.card_fin] using h
  have hBound (x : Fin n → I) : ν.real (Prod.mk x ⁻¹' S) ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hInt : Integrable (fun x => ν.real (Prod.mk x ⁻¹' S)) μ := by
    have hM := (measurable_measure_prodMk_left (ν := ν) hS).ennreal_toReal
    exact Integrable.of_mem_Icc 0 1 hM.aemeasurable (ae_of_all _ hBound)
  rw [hMap, real_prod_sections μ ν hS]
  calc
    _ ≤ ∫ x, (B.indicator 1 x + b n) ∂μ :=
      integral_mono hInt (((integrable_const (1 : ℝ)).indicator hB).add (integrable_const _)) hSlice
    _ = _ := by
      have hi : Integrable (B.indicator (1 : (Fin n → I) → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hB
      rw [integral_add hi (integrable_const (b n)), integral_indicator_one hB,
        integral_const, probReal_univ, one_smul]


end D5.S3.Combinatorics.Graph.Graphon

end

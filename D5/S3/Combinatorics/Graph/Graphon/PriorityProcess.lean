/- GID: D5/S3/Combinatorics/Graph/Graphon/PriorityProcess
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Graphon/PriorityProcess
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Continuous independent priorities realize uniformly ordered graphon host edges. -/

import D5.S3.Combinatorics.Graph.Graphon.HittingWindow
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.UniformOn

/-! Continuous independent priorities realize uniformly ordered graphon host edges. -/

section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology Asymptotics unitInterval

namespace D5.S3.Combinatorics.Graph.Graphon

abbrev GraphonPairMarks (n : ℕ) := Sym2 (Fin n) → I

/-- Vertex types and host selectors form the first block, and independent
continuous edge priorities form the second block. Diagonals are ignored by cuts. -/
abbrev GraphonOutcome (n : ℕ) := ((Fin n → I) × GraphonPairMarks n) × GraphonPairMarks n

noncomputable def graphonPairMarksLaw (n : ℕ) : Measure (GraphonPairMarks n) :=
  Measure.pi fun _ => (volume : Measure I)

instance (n : ℕ) : IsProbabilityMeasure (graphonPairMarksLaw n) := by
  unfold graphonPairMarksLaw
  infer_instance

noncomputable def graphonCommonLaw (n : ℕ) : Measure (GraphonOutcome n) :=
  ((graphonTypeLaw n).prod (graphonPairMarksLaw n)).prod (graphonPairMarksLaw n)

instance (n : ℕ) : IsProbabilityMeasure (graphonCommonLaw n) := by
  unfold graphonCommonLaw
  infer_instance

private noncomputable def pairWindowStatus (w p q : I) (z : I × I) : Fin 3 :=
  if z.1 ≤ w ∧ z.2 ≤ p then 0 else if z.1 ≤ w ∧ z.2 ≤ q then 1 else 2

private theorem measurable_pairWindowStatus (w p q : I) :
    Measurable (pairWindowStatus w p q) := by
  exact Measurable.ite ((measurableSet_Iic.prod measurableSet_Iic) :
    MeasurableSet (Iic w ×ˢ Iic p)) measurable_const
    (Measurable.ite ((measurableSet_Iic.prod measurableSet_Iic) :
      MeasurableSet (Iic w ×ˢ Iic q)) measurable_const measurable_const)

open private pairLaw cutStatusPMF cutStatusMass from D5.S3.Combinatorics.Graph.Graphon.PairArrivals

private theorem map_pairWindowStatus (w p q : I) (hpq : (p : ℝ) ≤ q) :
    ((volume : Measure I).prod volume).map (pairWindowStatus w p q) =
      pairLaw w p.property.1 hpq q.property.2 := by
  have hpreZero : pairWindowStatus w p q ⁻¹' {0} = Iic w ×ˢ Iic p := by
    ext z
    change pairWindowStatus w p q z = 0 ↔ z.1 ≤ w ∧ z.2 ≤ p
    unfold pairWindowStatus
    split_ifs <;> simp_all
  have hpreOne : pairWindowStatus w p q ⁻¹' {1} = Iic w ×ˢ Ioc p q := by
    ext z
    change pairWindowStatus w p q z = 1 ↔ z.1 ≤ w ∧ (p < z.2 ∧ z.2 ≤ q)
    unfold pairWindowStatus
    split_ifs with h h'
    · simp [not_lt_of_ge h.2]
    · simp only [true_iff]
      exact ⟨h'.1, lt_of_not_ge (fun hp => h ⟨h'.1, hp⟩), h'.2⟩
    · exact iff_of_false (by decide) (fun hz => h' ⟨hz.1, hz.2.2⟩)
  have hpreTwo : pairWindowStatus w p q ⁻¹' {2} = (Iic w ×ˢ Iic q)ᶜ := by
    ext z
    change pairWindowStatus w p q z = 2 ↔ ¬(z.1 ≤ w ∧ z.2 ≤ q)
    unfold pairWindowStatus
    split_ifs with h h'
    · simp [h.1, h.2.trans (show p ≤ q from hpq)]
    · simp [h']
    · simp [h']
  have hmass (k : Fin 3) :
      pairLaw w p.property.1 hpq q.property.2 {k} =
        cutStatusMass ((p : ℝ) * w) ((q : ℝ) * w) k := by
    unfold pairLaw cutStatusPMF
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
    rfl
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply (measurable_pairWindowStatus w p q) (measurableSet_singleton k),
    hmass]
  have hvol (t : I) :
      ((volume : Measure I).prod volume) (Iic w ×ˢ Iic t) =
        ENNReal.ofReal ((w : ℝ) * t) := by
    rw [Measure.prod_prod, unitInterval.volume_Iic, unitInterval.volume_Iic,
      ← ENNReal.ofReal_mul w.property.1]
  fin_cases k
  · change ((volume : Measure I).prod volume) (pairWindowStatus w p q ⁻¹' {0}) = _
    rw [hpreZero, hvol]
    simp [cutStatusMass, mul_comm]
  · change ((volume : Measure I).prod volume) (pairWindowStatus w p q ⁻¹' {1}) = _
    rw [hpreOne, Measure.prod_prod, unitInterval.volume_Iic, unitInterval.volume_Ioc,
      ← ENNReal.ofReal_mul w.property.1]
    have heq : (w : ℝ) * ((q : ℝ) - p) = (q : ℝ) * w - (p : ℝ) * w := by ring
    have : cutStatusMass ((p : ℝ) * w) ((q : ℝ) * w) 1 =
        ENNReal.ofReal ((q : ℝ) * w - (p : ℝ) * w) := by simp [cutStatusMass]
    rw [heq]
    exact this.symm
  · change ((volume : Measure I).prod volume) (pairWindowStatus w p q ⁻¹' {2}) = _
    rw [hpreTwo, measure_compl (measurableSet_Iic.prod measurableSet_Iic)
      (measure_ne_top _ _), measure_univ, hvol]
    have heq : (w : ℝ) * q = (q : ℝ) * w := mul_comm _ _
    rw [heq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (mul_nonneg q.property.1 w.property.1)]
    have : cutStatusMass ((p : ℝ) * w) ((q : ℝ) * w) 2 =
        ENNReal.ofReal (1 - (q : ℝ) * w) := by simp [cutStatusMass]
    exact this.symm

/-- On fixed types, use the same host decision and priority for both cuts. -/
noncomputable def graphonWindowStatus {n : ℕ} (W : I → I → I)
    (hSym : ∀ x y, W x y = W y x) (p : (Fin n → I) → I) (q : I)
    (ω : GraphonOutcome n) : ArrivalSample (Fin n) :=
  fun e => pairWindowStatus (fixedTypeWeights W hSym ω.1.1 e) (p ω.1.1) q (ω.1.2 e, ω.2 e)

open private measurable_fixedTypeWeights_host from D5.S3.Combinatorics.Graph.Graphon.SampledHostCuts

theorem measurable_graphonWindowStatus {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W))
    {p : (Fin n → I) → I} (hp : Measurable p) (q : I) :
    Measurable (graphonWindowStatus W hSym p q) := by
  apply Measurable.of_eval
  intro e
  have hx : Measurable (fun ω : GraphonOutcome n => ω.1.1) := by fun_prop
  have hv := (measurable_pi_apply e).comp (measurable_snd.comp measurable_fst :
    Measurable (fun ω : GraphonOutcome n => ω.1.2))
  have hu := (measurable_pi_apply e).comp (measurable_snd :
    Measurable (fun ω : GraphonOutcome n => ω.2))
  have hw := (measurable_fixedTypeWeights_host hSym hW e).comp hx
  have hcut (t : (Fin n → I) → I) (ht : Measurable t) :
      MeasurableSet {ω : GraphonOutcome n |
        (ω.1.2 e : ℝ) ≤ fixedTypeWeights W hSym ω.1.1 e ∧ (ω.2 e : ℝ) ≤ t ω.1.1} :=
    (measurableSet_le (measurable_subtype_coe.comp hv) (measurable_subtype_coe.comp hw)).inter
      (measurableSet_le (measurable_subtype_coe.comp hu) (measurable_subtype_coe.comp (ht.comp hx)))
  exact Measurable.ite (hcut p hp) measurable_const
    (Measurable.ite (hcut (fun _ => q) measurable_const) measurable_const measurable_const)

theorem map_graphonWindowStatus_fixed_types {n : ℕ} (W : I → I → I)
    (hSym : ∀ x y, W x y = W y x) (p : (Fin n → I) → I) (q : I)
    (x : Fin n → I) (hpq : (p x : ℝ) ≤ q) :
    ((graphonPairMarksLaw n).prod (graphonPairMarksLaw n)).map
        (fun z => graphonWindowStatus W hSym p q ((x, z.1), z.2)) =
      fixedTypeLaw (fixedTypeWeights W hSym x) (p x).property.1 hpq q.property.2 := by
  classical
  let m : Sym2 (Fin n) → Measure (I × I) := fun _ => (volume : Measure I).prod volume
  let e := MeasurableEquiv.arrowProdEquivProdArrow I I (Sym2 (Fin n))
  have he : MeasurePreserving e (Measure.pi m)
      ((graphonPairMarksLaw n).prod (graphonPairMarksLaw n)) :=
    measurePreserving_arrowProdEquivProdArrow I I _ (fun _ => volume) (fun _ => volume)
  let f (i : Sym2 (Fin n)) := pairWindowStatus (fixedTypeWeights W hSym x i) (p x) q
  have hf (i : Sym2 (Fin n)) : Measurable (f i) := measurable_pairWindowStatus _ _ _
  have (i : Sym2 (Fin n)) : IsProbabilityMeasure ((m i).map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).2 inferInstance
  let g (z : GraphonPairMarks n × GraphonPairMarks n) (i : Sym2 (Fin n)) :=
    f i (z.1 i, z.2 i)
  have hg : Measurable g := .of_eval fun i => (hf i).comp (by fun_prop)
  change (((graphonPairMarksLaw n).prod (graphonPairMarksLaw n)).map g) = _
  rw [← he.map_eq, Measure.map_map hg e.measurable]
  change (Measure.pi m).map (fun z i => f i (z i)) = _
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  unfold fixedTypeLaw
  congr 1
  funext i
  exact map_pairWindowStatus _ _ _ hpq


noncomputable def graphonCommonSample {n : ℕ} (W : I → I → I)
    (hSym : ∀ x y, W x y = W y x) (p : (Fin n → I) → I) (q : I)
    (ω : GraphonOutcome n) : (Fin n → I) × ArrivalSample (Fin n) :=
  (ω.1.1, graphonWindowStatus W hSym p q ω)

theorem measurable_graphonCommonSample {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W))
    {p : (Fin n → I) → I} (hp : Measurable p) (q : I) :
    Measurable (graphonCommonSample W hSym p q) :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_graphonWindowStatus hSym hW hp q)

theorem graphonCommonSample_joint_law {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W))
    {p : (Fin n → I) → I} (hp : Measurable p) (q : I) (hpq : ∀ x, (p x : ℝ) ≤ q) :
    MeasurePreserving (graphonCommonSample W hSym p q) (graphonCommonLaw n)
      (jointWindowLaw W hSym volume hW p hp q hpq) := by
  let e : GraphonOutcome n ≃ᵐ (Fin n → I) × (GraphonPairMarks n × GraphonPairMarks n) :=
    MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e (graphonCommonLaw n)
      ((graphonTypeLaw n).prod ((graphonPairMarksLaw n).prod (graphonPairMarksLaw n))) :=
    measurePreserving_prodAssoc _ _ _
  have hs := measurable_graphonCommonSample hSym hW hp q
  let g := graphonCommonSample W hSym p q ∘ e.symm
  have hg : Measurable g := hs.comp e.symm.measurable
  refine ⟨hs, ?_⟩
  have hcomp : g ∘ e = graphonCommonSample W hSym p q := by
    ext ω <;> simp [g, Function.comp_def]
  rw [← hcomp, ← Measure.map_map hg e.measurable, he.map_eq]
  ext A hA
  rw [Measure.map_apply hg hA, Measure.prod_apply (hg hA),
    jointWindowLaw, Measure.compProd_apply hA]
  apply lintegral_congr fun x => ?_
  have hm : Measurable (fun z : GraphonPairMarks n × GraphonPairMarks n =>
      graphonWindowStatus W hSym p q ((x, z.1), z.2)) :=
    (measurable_graphonWindowStatus hSym hW hp q).comp
      (show Measurable (fun z : GraphonPairMarks n × GraphonPairMarks n => ((x, z.1), z.2)) by fun_prop)
  change _ = fixedTypeLaw (fixedTypeWeights W hSym x) (p x).property.1 (hpq x)
    q.property.2 (Prod.mk x ⁻¹' A)
  rw [← map_graphonWindowStatus_fixed_types W hSym p q x (hpq x),
    Measure.map_apply hm (measurable_prodMk_left hA)]
  rfl

noncomputable def graphonCommonWindow {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W))
    {p : (Fin n → I) → I} (hp : Measurable p) (q : I) (hpq : ∀ x, (p x : ℝ) ≤ q) :
    EndpointWindow n I (GraphonOutcome n) :=
  EndpointWindow.ofSelector (graphonCommonSample W hSym p q)
    (measurable_graphonCommonSample hSym hW hp q) p hp q hpq

theorem graphonCommonWindow_joint_marginal {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W))
    {p : (Fin n → I) → I} (hp : Measurable p) (q : I) (hpq : ∀ x, (p x : ℝ) ≤ q) :
    (graphonCommonWindow hSym hW hp q hpq).HasJointWindowMarginal W hSym
      (graphonCommonLaw n) volume hW := by
  exact graphonCommonSample_joint_law hSym hW hp q hpq

noncomputable def graphonCommonHostStatus {n : ℕ} (W : I → I → I)
    (hSym : ∀ x y, W x y = W y x) (ω : GraphonOutcome n) : ArrivalSample (Fin n) :=
  graphonHostStatus W hSym ω.1.1 ω.1.2

theorem measurable_graphonCommonHostStatus {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W)) :
    Measurable (graphonCommonHostStatus (n := n) W hSym) :=
  (measurable_graphonHostStatus hSym hW n).comp measurable_fst

theorem graphonCommonHostStatus_indep_priorities {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W)) :
    IndepFun (graphonCommonHostStatus W hSym) (Prod.snd : GraphonOutcome n → GraphonPairMarks n)
      (graphonCommonLaw n) :=
  indepFun_prod (measurable_graphonHostStatus hSym hW n) measurable_id

theorem measurePreserving_graphonCommonPriorities (n : ℕ) :
    MeasurePreserving (Prod.snd : GraphonOutcome n → GraphonPairMarks n)
      (graphonCommonLaw n) (graphonPairMarksLaw n) :=
  measurePreserving_snd

private noncomputable def priorityBit (t u : I) : Fin 3 :=
  if u ≤ t then 0 else 2

private theorem measurable_priorityBit (t : I) : Measurable (priorityBit t) :=
  Measurable.ite (measurableSet_Iic : MeasurableSet (Iic t)) measurable_const measurable_const

private theorem map_priorityBit (t : I) :
    (volume : Measure I).map (priorityBit t) =
      pairLaw (1 : I) t.property.1 le_rfl t.property.2 := by
  have h : priorityBit t ∘ Prod.snd = pairWindowStatus 1 t t := by
    funext z
    have hz : z.1 ≤ (1 : I) := z.1.property.2
    by_cases hu : z.2 ≤ t <;> simp [priorityBit, pairWindowStatus, hz, hu]
  rw [← (measurePreserving_snd (μ := (volume : Measure I)) (ν := volume)).map_eq,
    Measure.map_map (measurable_priorityBit t) measurable_snd, h]
  exact map_pairWindowStatus 1 t t le_rfl

noncomputable def graphonPriorityCut {n : ℕ} (t : I) (u : GraphonPairMarks n) :
    ArrivalSample (Fin n) :=
  fun e => priorityBit t (u e)

theorem measurePreserving_graphonPriorityCut {n : ℕ} (t : I) :
    MeasurePreserving (graphonPriorityCut (n := n) t) (graphonPairMarksLaw n)
      (priorityCutLaw t.property.1 t.property.2) := by
  classical
  have hm : Measurable (graphonPriorityCut (n := n) t) :=
    .of_eval fun i => (measurable_priorityBit t).comp (measurable_pi_apply i)
  refine ⟨hm, ?_⟩
  have (i : Sym2 (Fin n)) : IsProbabilityMeasure ((volume : Measure I).map (priorityBit t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_priorityBit t).aemeasurable).2 inferInstance
  unfold graphonPairMarksLaw graphonPriorityCut priorityCutLaw fixedTypeLaw
  rw [Measure.pi_map_pi (fun _ : Sym2 (Fin n) => (measurable_priorityBit t).aemeasurable)]
  simp only [map_priorityBit]
  rfl

noncomputable def graphonCommonHostPriority {n : ℕ} (W : I → I → I)
    (hSym : ∀ x y, W x y = W y x) (ω : GraphonOutcome n) : HostPrioritySample n :=
  (graphonCommonHostStatus W hSym ω,
    graphonPriorityCut ⟨macroCutTime n, macroCutTime_mem_Icc n⟩ ω.2)

theorem graphonCommonHostPriority_product_law {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W)) :
    MeasurePreserving (graphonCommonHostPriority (n := n) W hSym) (graphonCommonLaw n)
      ((graphonHostLaw W hSym n).prod
        (priorityCutLaw (macroCutTime_mem_Icc n).1 (macroCutTime_mem_Icc n).2)) := by
  let t : I := ⟨macroCutTime n, macroCutTime_mem_Icc n⟩
  have hp := measurePreserving_graphonPriorityCut (n := n) t
  have hh := measurable_graphonHostStatus hSym hW n
  refine ⟨(hh.comp measurable_fst).prodMk (hp.measurable.comp measurable_snd), ?_⟩
  unfold graphonCommonHostPriority graphonCommonLaw graphonHostLaw
  rw [← hp.map_eq]
  exact (Measure.map_prod_map _ _ hh hp.measurable).symm

noncomputable def graphonCommonHost {n : ℕ} (W : I → I → I)
    (hSym : ∀ x y, W x y = W y x) (ω : GraphonOutcome n) : SimpleGraph (Fin n) :=
  cutGraph pairStatus 1 (graphonCommonHostStatus W hSym ω)

theorem graphonCommonHost_adj {n : ℕ} {W : I → I → I} (hSym : ∀ x y, W x y = W y x)
    (ω : GraphonOutcome n) (i j : Fin n) :
    (graphonCommonHost W hSym ω).Adj i j ↔
      ω.1.2 s(i, j) ≤ fixedTypeWeights W hSym ω.1.1 s(i, j) ∧ i ≠ j := by
  rw [graphonCommonHost, cutGraph_adj]
  by_cases h : ω.1.2 s(i, j) ≤ fixedTypeWeights W hSym ω.1.1 s(i, j) <;>
    simp [graphonCommonHostStatus, graphonHostStatus, pairStatus, h, -fixedTypeWeights_mk]

theorem graphonCommonWindow_early_adj {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W))
    {p : (Fin n → I) → I} (hp : Measurable p) (q : I) (hpq : ∀ x, (p x : ℝ) ≤ q)
    (ω : GraphonOutcome n) (i j : Fin n) :
    ((graphonCommonWindow hSym hW hp q hpq).early ω).Adj i j ↔
      (graphonCommonHost W hSym ω).Adj i j ∧ ω.2 s(i, j) ≤ p ω.1.1 := by
  rw [EndpointWindow.early, cutGraph_adj, graphonCommonHost_adj]
  simp only [graphonCommonWindow, EndpointWindow.ofSelector, graphonCommonSample,
    graphonWindowStatus, pairStatus]
  by_cases hv : ω.1.2 s(i, j) ≤ fixedTypeWeights W hSym ω.1.1 s(i, j) <;>
    by_cases hu : ω.2 s(i, j) ≤ p ω.1.1 <;>
    by_cases hq : ω.2 s(i, j) ≤ q <;> simp [pairWindowStatus, hv, hu, hq, -fixedTypeWeights_mk]

theorem graphonCommonWindow_late_adj {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W))
    {p : (Fin n → I) → I} (hp : Measurable p) (q : I) (hpq : ∀ x, (p x : ℝ) ≤ q)
    (ω : GraphonOutcome n) (i j : Fin n) :
    ((graphonCommonWindow hSym hW hp q hpq).late ω).Adj i j ↔
      (graphonCommonHost W hSym ω).Adj i j ∧ ω.2 s(i, j) ≤ q := by
  rw [EndpointWindow.late, cutGraph_adj, graphonCommonHost_adj]
  simp only [graphonCommonWindow, EndpointWindow.ofSelector, graphonCommonSample,
    graphonWindowStatus, pairStatus]
  by_cases hv : ω.1.2 s(i, j) ≤ fixedTypeWeights W hSym ω.1.1 s(i, j)
  · by_cases hu : ω.2 s(i, j) ≤ p ω.1.1
    · have hq : ω.2 s(i, j) ≤ q := hu.trans (hpq _)
      simp [pairWindowStatus, hv, hu, hq, -fixedTypeWeights_mk]
    · by_cases hq : ω.2 s(i, j) ≤ q <;> simp [pairWindowStatus, hv, hu, hq, -fixedTypeWeights_mk]
  · simp [pairWindowStatus, hv, -fixedTypeWeights_mk]

theorem graphonCommonWindow_host_priority_coupling {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W))
    {p : (Fin n → I) → I} (hp : Measurable p) (q : I) (hpq : ∀ x, (p x : ℝ) ≤ q)
    (hlower : ∀ x, macroCutTime n ≤ (p x : ℝ)) :
    HasHostPriorityCoupling (graphonCommonWindow hSym hW hp q hpq)
      (graphonCommonLaw n) (graphonHostLaw W hSym n) (graphonCommonHostPriority W hSym) := by
  refine ⟨graphonCommonHostPriority_product_law hSym hW, Filter.Eventually.of_forall ?_⟩
  intro ω
  apply SimpleGraph.le_iff_adj.mpr
  intro i j hij
  have hh : (graphonCommonHost W hSym ω).Adj i j := hij.1
  have hu := (cutGraph_adj pairStatus).mp hij.2 |>.1
  change priorityBit ⟨macroCutTime n, macroCutTime_mem_Icc n⟩ (ω.2 s(i,j)) < 1 at hu
  have hcut : (ω.2 s(i, j) : ℝ) ≤ macroCutTime n := by
    by_contra! hn
    have hle : ¬ ω.2 s(i,j) ≤ (⟨macroCutTime n, macroCutTime_mem_Icc n⟩ : I) :=
      not_le.mpr hn
    simp [priorityBit, hle] at hu
  exact (graphonCommonWindow_early_adj hSym hW hp q hpq ω i j).2 ⟨hh, hcut.trans (hlower _)⟩

end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal Function unitInterval

namespace D5.S3.Combinatorics.Graph.Graphon

section ProductLaw

variable {E : Type*} [Fintype E]

/-- Independent continuous uniform priorities on a finite set of coordinates. -/
noncomputable def uniformPriorityLaw (E : Type*) [Fintype E] : Measure (E → I) :=
  Measure.pi fun _ : E => (volume : Measure I)

instance : IsProbabilityMeasure (uniformPriorityLaw E) := by
  unfold uniformPriorityLaw
  infer_instance

/-- Restricting the ambient independent priorities to a deterministic edge set
leaves the same product law on the surviving coordinates. -/
theorem measurePreserving_priorityRestrict (S : Set E) [DecidablePred (· ∈ S)] :
    MeasurePreserving (fun u : E → I => fun i : S => u i) (uniformPriorityLaw E)
      (uniformPriorityLaw S) := by
  exact (measurePreserving_fst (μ := uniformPriorityLaw S)
    (ν := uniformPriorityLaw {i : E // i ∉ S})).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : E => (volume : Measure I)) (· ∈ S))

theorem ae_injective_uniformPriority :
    ∀ᵐ u ∂uniformPriorityLaw E, Function.Injective u := by
  classical
  have hIndep : iIndepFun (fun i : E => fun u : E → I => u i) (uniformPriorityLaw E) :=
    iIndepFun_pi (X := fun _ : E => id) (fun _ => aemeasurable_id)
  have hEval (i : E) : (uniformPriorityLaw E).map (fun u => u i) = (volume : Measure I) :=
    (measurePreserving_eval (fun _ : E => (volume : Measure I)) i).map_eq
  have hPair (i j : E) (hij : i ≠ j) :
      ∀ᵐ u ∂uniformPriorityLaw E, u i ≠ u j := by
    have hMap := (hIndep.indepFun hij).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    rw [hEval i, hEval j] at hMap
    have hDiag : ((volume : Measure I).prod volume) (diagonal I) = 0 := by
      rw [Measure.prod_apply measurableSet_diagonal]
      have hSection (x : I) : Prod.mk x ⁻¹' diagonal I = {x} := by
        ext y
        exact eq_comm
      simp [hSection]
    rw [← hMap, Measure.map_apply ((measurable_pi_apply i).prodMk
      (measurable_pi_apply j)) measurableSet_diagonal] at hDiag
    rw [ae_iff]
    simpa only [not_ne_iff, preimage_ofPred_eq, diagonal, Prod.fst, Prod.snd] using hDiag
  have hAll : ∀ᵐ u ∂uniformPriorityLaw E, ∀ i j : E, i ≠ j → u i ≠ u j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · exact (hPair i j hij).mono fun _ h _ => h
  exact hAll.mono fun _ h _ _ he => by_contra fun hne => h _ _ hne he

end ProductLaw

section SortLaw

variable {m : ℕ}

/-- On the full-measure set of distinct coordinates, a sorting permutation is
exactly the unique permutation whose priorities are strictly increasing. -/
private theorem tuple_sort_eq_iff_strictMono {u : Fin m → I} (hu : Function.Injective u)
    (perm : Equiv.Perm (Fin m)) : Tuple.sort u = perm ↔ StrictMono (u ∘ perm) := by
  constructor
  · rintro rfl
    exact (Tuple.monotone_sort u).strictMono_of_injective (hu.comp (Tuple.sort u).injective)
  · intro hs
    exact (Tuple.eq_sort_iff.2 ⟨hs.monotone, fun _ _ hij he => ((hs hij).ne he).elim⟩).symm

private theorem measurableSet_tupleSort_eq (perm : Equiv.Perm (Fin m)) :
    MeasurableSet {u : Fin m → I | Tuple.sort u = perm} := by
  classical
  have hEq : {u : Fin m → I | Tuple.sort u = perm} =
      (⋂ i : Fin m, ⋂ j : Fin m,
        if i ≤ j then {u | u (perm i) ≤ u (perm j)} else univ) ∩
      (⋂ i : Fin m, ⋂ j : Fin m,
        if i < j ∧ ¬ perm i < perm j then {u | u (perm i) ≠ u (perm j)} else univ) := by
    ext u
    change Tuple.sort u = perm ↔ _
    rw [eq_comm, Tuple.eq_sort_iff]
    simp only [mem_inter_iff, mem_iInter, Monotone, Function.comp_apply]
    constructor
    · rintro ⟨hMono, hTie⟩
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · split_ifs with hij
        · exact hMono hij
        · trivial
      · split_ifs with hij
        · exact fun he => hij.2 (hTie i j hij.1 he)
        · trivial
    · rintro ⟨hMono, hTie⟩
      refine ⟨fun i j hij => ?_, fun i j hij he => ?_⟩
      · simpa [hij] using hMono i j
      · by_contra h
        exact (by simpa [hij, h] using hTie i j : u (perm i) ≠ u (perm j)) he
  rw [hEq]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  · split_ifs
    · exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    · exact MeasurableSet.univ
  · split_ifs
    · exact (measurableSet_eq_fun (measurable_pi_apply (perm i))
        (measurable_pi_apply (perm j))).compl
    · exact MeasurableSet.univ

private theorem measurableSet_strictPriorityOrder (perm : Equiv.Perm (Fin m)) :
    MeasurableSet {u : Fin m → I | StrictMono (u ∘ perm)} := by
  classical
  have hEq : {u : Fin m → I | StrictMono (u ∘ perm)} =
      ⋂ i : Fin m, ⋂ j : Fin m, if i < j then {u | u (perm i) < u (perm j)} else univ := by
    ext u
    simp only [mem_ofPred_eq, StrictMono, Function.comp_apply, mem_iInter]
    exact forall_congr' fun i => forall_congr' fun j => by by_cases hij : i < j <;> simp [hij]
  rw [hEq]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  split_ifs
  · exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  · exact MeasurableSet.univ

theorem uniformPriorityLaw_sort_eq_sort (perm other : Equiv.Perm (Fin m)) :
    uniformPriorityLaw (Fin m) {u | Tuple.sort u = perm} =
      uniformPriorityLaw (Fin m) {u | Tuple.sort u = other} := by
  let e := perm.symm.trans other
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : Fin m => I) e.symm
  have hPres : MeasurePreserving reindex (uniformPriorityLaw (Fin m))
      (uniformPriorityLaw (Fin m)) :=
    measurePreserving_piCongrLeft (fun _ : Fin m => (volume : Measure I)) e.symm
  have hPre : reindex ⁻¹' {u : Fin m → I | StrictMono (u ∘ perm)} =
      {u : Fin m → I | StrictMono (u ∘ other)} := by
    ext u
    have hr (i : Fin m) : reindex u i = u (e i) := by
      simpa [reindex] using MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ => I) e.symm u (e i)
    change StrictMono (fun i => reindex u (perm i)) ↔ StrictMono (u ∘ other)
    simp [hr, e, Function.comp_def]
  have hStrict (rho : Equiv.Perm (Fin m)) :
      {u : Fin m → I | Tuple.sort u = rho} =ᵐ[uniformPriorityLaw (Fin m)]
        {u : Fin m → I | StrictMono (u ∘ rho)} := by
    filter_upwards [ae_injective_uniformPriority (E := Fin m)] with u hu
    exact propext (tuple_sort_eq_iff_strictMono hu rho)
  rw [measure_congr (hStrict perm), measure_congr (hStrict other), ← hPre]
  exact (hPres.measure_preimage (measurableSet_strictPriorityOrder perm).nullMeasurableSet).symm

theorem uniformPriorityLaw_sort_eq (perm : Equiv.Perm (Fin m)) :
    uniformPriorityLaw (Fin m) {u | Tuple.sort u = perm} = (m.factorial : ℝ≥0∞)⁻¹ := by
  classical
  let A (other : Equiv.Perm (Fin m)) : Set (Fin m → I) := {u | Tuple.sort u = other}
  have hCover : ⋃ other, A other = univ := by
    ext u
    simp only [mem_iUnion, A, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨Tuple.sort u, rfl⟩
  have hDisj : Pairwise (Disjoint on A) := by
    intro other rho hne
    exact Set.disjoint_left.mpr fun _ hother hrho => hne (hother.symm.trans hrho)
  have hTotal : (m.factorial : ℝ≥0∞) * uniformPriorityLaw (Fin m) (A perm) = 1 := by
    have h := measure_iUnion (μ := uniformPriorityLaw (Fin m)) hDisj
      (fun other => measurableSet_tupleSort_eq other)
    rw [hCover, measure_univ, tsum_fintype] at h
    simp_rw [show ∀ other, uniformPriorityLaw (Fin m) (A other) =
      uniformPriorityLaw (Fin m) (A perm) from fun other => uniformPriorityLaw_sort_eq_sort other perm] at h
    simpa [Finset.sum_const, Fintype.card_perm, nsmul_eq_mul] using h.symm
  have hZero : (m.factorial : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero m)
  have hTop : (m.factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  change uniformPriorityLaw (Fin m) (A perm) = _
  calc
    _ = ((m.factorial : ℝ≥0∞)⁻¹ * m.factorial) *
        uniformPriorityLaw (Fin m) (A perm) := by rw [ENNReal.inv_mul_cancel hZero hTop, one_mul]
    _ = _ := by rw [mul_assoc, hTotal, mul_one]

end SortLaw

section Enumerations

variable {E : Type*} [Fintype E] {m : ℕ}

/-- Sort a finite family by priority, using the supplied enumeration to break ties. -/
noncomputable def priorityOrder (b : Fin m ≃ E) (u : E → I) : Fin m ≃ E :=
  (Tuple.sort (u ∘ b)).trans b

omit [Fintype E] in
theorem measurableSet_priorityOrder_eq (b order : Fin m ≃ E) :
    MeasurableSet {u : E → I | priorityOrder b u = order} := by
  have hEq : {u : E → I | priorityOrder b u = order} =
      (fun u : E → I => u ∘ b) ⁻¹' {v | Tuple.sort v = order.trans b.symm} := by
    ext u
    change (Tuple.sort (u ∘ b)).trans b = order ↔ Tuple.sort (u ∘ b) = order.trans b.symm
    constructor
    · intro h
      simpa [Equiv.trans_assoc] using congrArg (fun e : Fin m ≃ E => e.trans b.symm) h
    · intro h
      rw [h, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
  rw [hEq]
  exact (measurableSet_tupleSort_eq _).preimage
    (Measurable.of_eval fun i => measurable_pi_apply (b i))

theorem uniformPriorityLaw_priorityOrder_eq (b order : Fin m ≃ E) :
    uniformPriorityLaw E {u | priorityOrder b u = order} = (m.factorial : ℝ≥0∞)⁻¹ := by
  have hReindex : (fun u : E → I => u ∘ b) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin m => I) b.symm := by
    funext u i
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => I) b.symm u (b i)).symm
  have hPres : MeasurePreserving (fun u : E → I => u ∘ b) (uniformPriorityLaw E)
      (uniformPriorityLaw (Fin m)) := by
    rw [hReindex]
    exact measurePreserving_piCongrLeft (fun _ : Fin m => (volume : Measure I)) b.symm
  have hPre : (fun u : E → I => u ∘ b) ⁻¹' {v | Tuple.sort v = order.trans b.symm} =
      {u | priorityOrder b u = order} := by
    ext u
    change Tuple.sort (u ∘ b) = order.trans b.symm ↔ (Tuple.sort (u ∘ b)).trans b = order
    constructor
    · intro h
      rw [h, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
    · intro h
      simpa [Equiv.trans_assoc] using congrArg (fun e : Fin m ≃ E => e.trans b.symm) h
  rw [← hPre, hPres.measure_preimage (measurableSet_tupleSort_eq _).nullMeasurableSet]
  exact uniformPriorityLaw_sort_eq _

end Enumerations

section GraphOrder

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V]

/-- The edges at positions zero through `k - 1`, or all edges if the order is shorter. -/
def priorityPrefix (G : SimpleGraph V)
    (order : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) (k : ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ i : Fin (Fintype.card G.edgeSet), (i : ℕ) < k ∧ (order i : Sym2 V) = e}

theorem monotone_priorityPrefix (G : SimpleGraph V)
    (order : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) :
    Monotone (priorityPrefix G order) := by
  intro i j hij
  apply SimpleGraph.fromEdgeSet_mono
  rintro e ⟨k, hk, rfl⟩
  exact ⟨k, hk.trans_le hij, rfl⟩

/-- Sort only the realized host edges. The fixed enumeration resolves ties on
the null event where they occur. -/
noncomputable def realizedPriorityOrder (G : SimpleGraph V) (u : Sym2 V → I) :
    Fin (Fintype.card G.edgeSet) ≃ G.edgeSet :=
  priorityOrder (Fintype.equivFin G.edgeSet).symm fun e => u e

theorem strictMono_realizedPriorityOrder (G : SimpleGraph V) {u : Sym2 V → I}
    (hu : Function.Injective u) : StrictMono (fun i => u (realizedPriorityOrder G u i)) := by
  let b := (Fintype.equivFin G.edgeSet).symm
  exact (tuple_sort_eq_iff_strictMono (hu.comp (Subtype.val_injective.comp b.injective)) _).mp rfl

theorem measurableSet_realizedPriorityOrder_eq (G : SimpleGraph V)
    (order : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) :
    MeasurableSet {u : Sym2 V → I | realizedPriorityOrder G u = order} :=
  (measurableSet_priorityOrder_eq _ order).preimage
    (measurePreserving_priorityRestrict G.edgeSet).measurable

theorem uniformPriorityLaw_realizedPriorityOrder_eq (G : SimpleGraph V)
    (order : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) :
    uniformPriorityLaw (Sym2 V) {u | realizedPriorityOrder G u = order} =
      ((Fintype.card G.edgeSet).factorial : ℝ≥0∞)⁻¹ := by
  exact ((measurePreserving_priorityRestrict G.edgeSet).measure_preimage
    (measurableSet_priorityOrder_eq _ order).nullMeasurableSet).trans
    (uniformPriorityLaw_priorityOrder_eq _ order)

/-- The threshold cut retains realized edges whose priority is at most `t`. -/
def priorityThresholdGraph (G : SimpleGraph V) (u : Sym2 V → I) (t : ℝ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | e ∈ G.edgeSet ∧ (u e : ℝ) ≤ t}

/-- Count the positions in the prefix selected by a real threshold. -/
noncomputable def priorityThresholdRank (G : SimpleGraph V) (u : Sym2 V → I) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => (u (realizedPriorityOrder G u i) : ℝ) ≤ t).card

theorem monotone_priorityThresholdRank (G : SimpleGraph V) (u : Sym2 V → I) :
    Monotone (priorityThresholdRank G u) := by
  intro p q hpq
  exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.trans hpq⟩

theorem priorityThresholdRank_le (G : SimpleGraph V) (u : Sym2 V → I) (t : ℝ) :
    priorityThresholdRank G u t ≤ Fintype.card G.edgeSet := by
  unfold priorityThresholdRank
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem priorityPrefix_thresholdRank (G : SimpleGraph V) (u : Sym2 V → I) (t : ℝ) :
    priorityPrefix G (realizedPriorityOrder G u) (priorityThresholdRank G u t) =
      priorityThresholdGraph G u t := by
  let order := realizedPriorityOrder G u
  let f (i : Fin (Fintype.card G.edgeSet)) := (u (order i) : ℝ)
  have hMono : Monotone f :=
    (show Monotone (Subtype.val : I → ℝ) from fun _ _ h => h).comp
      (Tuple.monotone_sort (u ∘ (Subtype.val : G.edgeSet → Sym2 V) ∘
        (Fintype.equivFin G.edgeSet).symm))
  have hRank (i : Fin (Fintype.card G.edgeSet)) :
      (i : ℕ) < priorityThresholdRank G u t ↔ f i ≤ t :=
    Tuple.lt_card_le_iff_apply_le_of_monotone hMono
  unfold priorityPrefix priorityThresholdGraph
  congr 1
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(order i).property, (hRank i).mp hi⟩
  · rintro ⟨he, ht⟩
    let i := order.symm ⟨e, he⟩
    have hi : order i = ⟨e, he⟩ := order.apply_symm_apply _
    exact ⟨i, (hRank i).mpr (by simpa only [f, hi] using ht), congrArg Subtype.val hi⟩

section Conditional

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
variable {μ : Measure Ω} {H : Ω → A} {U : Ω → Sym2 V → I}

/-- The joint mass formula also applies to null host events. The event `B`
can be a single value of the realized host or an event in a richer host sample
on which that graph is fixed. -/
theorem measure_hostEvent_inter_realizedPriorityOrder_eq
    (hIndep : IndepFun H U μ)
    (hU : MeasurePreserving U μ (uniformPriorityLaw (Sym2 V)))
    (B : Set A) (hB : MeasurableSet B) (G : SimpleGraph V)
    (order : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) :
    μ (H ⁻¹' B ∩ {ω | realizedPriorityOrder G (U ω) = order}) =
      μ (H ⁻¹' B) * ((Fintype.card G.edgeSet).factorial : ℝ≥0∞)⁻¹ := by
  let event : Set (Sym2 V → I) := {u | realizedPriorityOrder G u = order}
  have hEvent : MeasurableSet event := measurableSet_realizedPriorityOrder_eq G order
  change μ (H ⁻¹' B ∩ U ⁻¹' event) = _
  rw [hIndep.measure_inter_preimage_eq_mul B event hB hEvent,
    hU.measure_preimage hEvent.nullMeasurableSet]
  exact congrArg (μ (H ⁻¹' B) * ·) (uniformPriorityLaw_realizedPriorityOrder_eq G order)

/-- Conditional on a positive-mass host event fixing `G`, each ordering of
the realized edges has probability one divided by the factorial of their count. -/
theorem cond_realizedPriorityOrder_eq [IsProbabilityMeasure μ] (hH : Measurable H)
    (hIndep : IndepFun H U μ)
    (hU : MeasurePreserving U μ (uniformPriorityLaw (Sym2 V)))
    (B : Set A) (hB : MeasurableSet B) (hPos : μ (H ⁻¹' B) ≠ 0)
    (G : SimpleGraph V) (order : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) :
    μ[{ω | realizedPriorityOrder G (U ω) = order} | H ⁻¹' B] =
      ((Fintype.card G.edgeSet).factorial : ℝ≥0∞)⁻¹ := by
  rw [cond_apply (hB.preimage hH),
    measure_hostEvent_inter_realizedPriorityOrder_eq hIndep hU B hB G order,
    ← mul_assoc, ENNReal.inv_mul_cancel hPos (measure_ne_top _ _), one_mul]

/-- Condition directly on a realized graph, while retaining the host sample type
that supplies the independence hypothesis. -/
theorem cond_priorityOrder_given_host [IsProbabilityMeasure μ] (hH : Measurable H)
    (hIndep : IndepFun H U μ)
    (hU : MeasurePreserving U μ (uniformPriorityLaw (Sym2 V)))
    (readHost : A → SimpleGraph V) (G : SimpleGraph V)
    (hG : MeasurableSet {a | readHost a = G}) (hPos : μ {ω | readHost (H ω) = G} ≠ 0)
    (order : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) :
    μ[{ω | ∃ h : readHost (H ω) = G,
      h ▸ realizedPriorityOrder (readHost (H ω)) (U ω) = order} |
        {ω | readHost (H ω) = G}] =
      ((Fintype.card G.edgeSet).factorial : ℝ≥0∞)⁻¹ := by
  let B : Set A := {a | readHost a = G}
  have hSlice : (H ⁻¹' B) ∩ {ω | ∃ h : readHost (H ω) = G,
      h ▸ realizedPriorityOrder (readHost (H ω)) (U ω) = order} =
      (H ⁻¹' B) ∩ {ω | realizedPriorityOrder G (U ω) = order} := by
    ext ω
    change (readHost (H ω) = G ∧ (∃ h : readHost (H ω) = G,
      h ▸ realizedPriorityOrder (readHost (H ω)) (U ω) = order)) ↔
      readHost (H ω) = G ∧ realizedPriorityOrder G (U ω) = order
    constructor
    · rintro ⟨h, ⟨h', hOrder⟩⟩
      subst G
      exact ⟨rfl, hOrder⟩
    · rintro ⟨h, hOrder⟩
      subst G
      exact ⟨rfl, ⟨rfl, hOrder⟩⟩
  change μ[_ | H ⁻¹' B] = _
  rw [cond_apply (hG.preimage hH), hSlice, ← cond_apply (hG.preimage hH)]
  exact cond_realizedPriorityOrder_eq hH hIndep hU B hG hPos G order

/-- One full-measure event supplies distinct priorities for every realized host,
including hosts chosen as functions of the outcome. -/
theorem ae_strictMono_realizedPriorityOrder
    (hU : MeasurePreserving U μ (uniformPriorityLaw (Sym2 V))) (host : Ω → SimpleGraph V) :
    ∀ᵐ ω ∂μ, StrictMono (fun i => U ω (realizedPriorityOrder (host ω) (U ω) i)) :=
  (hU.quasiMeasurePreserving.ae ae_injective_uniformPriority).mono
    fun ω h => strictMono_realizedPriorityOrder (host ω) h

end Conditional

end GraphOrder

section EndpointRanks

variable {n : ℕ} {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- The prefix process and the two window ranks are read from the same priorities. -/
noncomputable def priorityEndpointRanks (host : Ω → SimpleGraph (Fin n))
    (u : Ω → Sym2 (Fin n) → I) (p q : Ω → ℝ) : EndpointRanks n Ω := by
  classical
  exact {
    graph := fun ω => priorityPrefix (host ω) (realizedPriorityOrder (host ω) (u ω))
    monotone := fun ω => monotone_priorityPrefix (host ω) _
    last := fun ω => Fintype.card (host ω).edgeSet
    earlyRank := fun ω => priorityThresholdRank (host ω) (u ω) (p ω)
    lateRank := fun ω => priorityThresholdRank (host ω) (u ω) (q ω) }

/-- The endpoint's typed agreement follows whenever its two graphs are the
threshold cuts of this host and priority vector. This is pointwise, allowing
the early threshold to depend on the sampled types. -/
theorem priorityEndpointRanks_agrees (C : EndpointWindow n X Ω)
    (host : Ω → SimpleGraph (Fin n)) (u : Ω → Sym2 (Fin n) → I) {ω : Ω}
    (hEarly : priorityThresholdGraph (host ω) (u ω) (C.p (C.sample ω).1) = C.early ω)
    (hLate : priorityThresholdGraph (host ω) (u ω) (C.q : ℝ) = C.late ω) :
    (priorityEndpointRanks host u (fun ω => C.p (C.sample ω).1) (fun _ => C.q)).Agrees C ω := by
  classical
  exact ⟨monotone_priorityThresholdRank (host ω) (u ω) (C.p_le_q _),
    priorityThresholdRank_le (host ω) (u ω) C.q,
    (priorityPrefix_thresholdRank _ _ _).trans hEarly,
    (priorityPrefix_thresholdRank _ _ _).trans hLate⟩

end EndpointRanks

end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Asymptotics unitInterval

namespace D5.S3.Combinatorics.Graph.Graphon

attribute [local instance] Classical.propDecidable

noncomputable def graphonPriorityRanks {n : ℕ} (W : I → I → I)
    (hSym : ∀ x y, W x y = W y x) (p : (Fin n → I) → I) (q : I) :
    EndpointRanks n (GraphonOutcome n) :=
  priorityEndpointRanks (graphonCommonHost W hSym) Prod.snd
    (fun ω => p ω.1.1) (fun _ => q)

theorem graphonPriorityRanks_agrees {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W))
    {p : (Fin n → I) → I} (hp : Measurable p) (q : I) (hpq : ∀ x, (p x : ℝ) ≤ q)
    (ω : GraphonOutcome n) :
    (graphonPriorityRanks W hSym p q).Agrees (graphonCommonWindow hSym hW hp q hpq) ω := by
  refine priorityEndpointRanks_agrees (graphonCommonWindow hSym hW hp q hpq)
    (graphonCommonHost W hSym) Prod.snd ?_ ?_
  · ext i j
    rw [priorityThresholdGraph, SimpleGraph.fromEdgeSet_adj,
      graphonCommonWindow_early_adj hSym hW hp q hpq]
    simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, graphonCommonWindow,
      EndpointWindow.ofSelector, graphonCommonSample]
    constructor
    · exact fun ⟨⟨h, ht⟩, _⟩ => ⟨h, ht⟩
    · exact fun ⟨h, ht⟩ => ⟨⟨h, ht⟩, h.ne⟩
  · ext i j
    rw [priorityThresholdGraph, SimpleGraph.fromEdgeSet_adj,
      graphonCommonWindow_late_adj hSym hW hp q hpq]
    simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, graphonCommonWindow,
      EndpointWindow.ofSelector]
    constructor
    · exact fun ⟨⟨h, ht⟩, _⟩ => ⟨h, ht⟩
    · exact fun ⟨h, ht⟩ => ⟨⟨h, ht⟩, h.ne⟩

theorem graphonPriorityRanks_ae_strictMono {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) :
    ∀ᵐ ω ∂graphonCommonLaw n, StrictMono
      (fun i => ω.2 (realizedPriorityOrder (graphonCommonHost W hSym ω) ω.2 i)) :=
  ae_strictMono_realizedPriorityOrder (measurePreserving_graphonCommonPriorities n) _

theorem graphonPriorityOrder_cond_host {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W))
    (G : SimpleGraph (Fin n))
    (hPos : graphonCommonLaw n {ω | graphonCommonHost W hSym ω = G} ≠ 0)
    (order : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) :
    (graphonCommonLaw n)[{ω | ∃ h : graphonCommonHost W hSym ω = G,
      h ▸ realizedPriorityOrder (graphonCommonHost W hSym ω) ω.2 = order} |
        {ω | graphonCommonHost W hSym ω = G}] =
      ((Fintype.card G.edgeSet).factorial : ℝ≥0∞)⁻¹ :=
  cond_priorityOrder_given_host
    (measurable_graphonCommonHostStatus hSym hW)
    (graphonCommonHostStatus_indep_priorities hSym hW)
    (measurePreserving_graphonCommonPriorities n)
    (cutGraph pairStatus 1) G .of_discrete hPos order

/-- The hitting event depends only on the sorted host prefixes. The two
threshold arguments can be arbitrary since they only set the auxiliary ranks. -/
theorem graphon_priority_coincidentHits_tendsto_one
    {W : I → I → I} (hSym : ∀ x y, W x y = W y x)
    (hW : Measurable (Function.uncurry W)) (hconn : KernelConnected volume (graphonKernel W))
    (htail : (fun t : ℝ => (volume : Measure I).real {x | graphonDegree volume W x ≤ t})
      =o[𝓝[>] (0 : ℝ)] fun t => t)
    (r : ℕ) (p₀ : ∀ n, (Fin n → I) → I) (q₀ : ℕ → I) :
    Tendsto (fun n => (graphonCommonLaw n).real
      ((graphonPriorityRanks W hSym (p₀ n) (q₀ n)).coincidentHits r)) atTop (𝓝 1) := by
  obtain ⟨q, h, p, hp, hpq, hqpos, hq, hh, hqh, hCross, hBad, hWindow⟩ :=
    exists_endpoint_schedule W hSym hW r htail
  let windows n := graphonCommonWindow hSym hW (hp n) (q n) (hpq n)
  have hWin (n : ℕ) : (windows n).earlyTime = p n := by
    funext x
    exact Subtype.ext rfl
  have hLate (n : ℕ) : (windows n).q = q n := rfl
  change Tendsto (fun n => (graphonCommonLaw n).real
    ((graphonPriorityRanks W hSym (p n) (q n)).coincidentHits r)) atTop (𝓝 1)
  refine graphon_coincidentHits_tendsto_one_of_common_law hSym hW hconn htail
    windows graphonCommonLaw (fun n => graphonCommonWindow_joint_marginal hSym hW (hp n) (q n) (hpq n))
    (fun n => graphonPriorityRanks W hSym (p n) (q n)) r h hqpos hq hh hqh ?_ hBad ?_ ?_
    (fun _ => graphonCommonHostPriority W hSym) ?_
  · simpa only [hWin, hLate] using hCross.mono (fun _ h x hx => ((h x).2 hx).le)
  · simpa only [hWin, hLate] using hWindow
  · exact Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall
      (graphonPriorityRanks_agrees hSym hW (hp n) (q n) (hpq n))
  · exact hCross.mono fun n hn =>
      graphonCommonWindow_host_priority_coupling hSym hW (hp n) (q n) (hpq n) (fun x => (hn x).1)

end D5.S3.Combinatorics.Graph.Graphon

end

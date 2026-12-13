/- GID: D5/S3/Combinatorics/Graph/Graphon/ConnectivityHittingTime
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Graphon/ConnectivityHittingTime
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The vertex-connectivity and minimum-degree hitting indices coincide asymptotically. -/

import D5.S3.Combinatorics.Graph.Graphon.PriorityProcess

/-! The vertex-connectivity and minimum-degree hitting indices coincide asymptotically. -/

section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Asymptotics unitInterval

namespace D5.S3.Combinatorics.Graph.Graphon

attribute [local instance] Classical.propDecidable

theorem measurableSet_graphonPriorityCoincidentHits {n : ℕ} {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x) (hW : Measurable (Function.uncurry W))
    (p : (Fin n → I) → I) (q : I) (r : ℕ) :
    MeasurableSet ((graphonPriorityRanks W hSym p q).coincidentHits r) := by
  let test (G : SimpleGraph (Fin n)) (order : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) : Prop :=
    ∃ i,
      IsLeast {j | j ≤ Fintype.card G.edgeSet ∧
        ∀ v, r + 1 ≤ ((priorityPrefix G order j).neighborSet v).ncard} i ∧
      IsLeast {j | j ≤ Fintype.card G.edgeSet ∧
        ∀ T : Set (Fin n), T.ncard ≤ r → ((priorityPrefix G order j).induce Tᶜ).Connected} i
  let fiber (G : SimpleGraph (Fin n)) (order : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) :
      Set (GraphonOutcome n) :=
    {ω | graphonCommonHost W hSym ω = G} ∩
    {ω | realizedPriorityOrder G ω.2 = order} ∩ {ω : GraphonOutcome n | test G order}
  have hmem (ω : GraphonOutcome n) (G : SimpleGraph (Fin n))
      (order : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
      (hG : graphonCommonHost W hSym ω = G)
      (horder : realizedPriorityOrder G ω.2 = order) :
      (ω ∈ (graphonPriorityRanks W hSym p q).coincidentHits r) ↔ test G order := by
    subst G
    simp only [EndpointRanks.coincidentHits, Set.mem_ofPred_eq, EndpointRanks.degreeStages,
      EndpointRanks.connectivityStages, graphonPriorityRanks, priorityEndpointRanks,
      horder, test]
  have hset : (graphonPriorityRanks W hSym p q).coincidentHits r = ⋃ G, ⋃ order, fiber G order := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨graphonCommonHost W hSym ω, realizedPriorityOrder (graphonCommonHost W hSym ω) ω.2,
        ⟨rfl, rfl⟩, (hmem ω _ _ rfl rfl).1 h⟩
    · rintro ⟨G, order, ⟨hG, horder⟩, h⟩
      exact (hmem ω G order hG horder).2 h
  rw [hset]
  apply MeasurableSet.iUnion
  intro G
  apply MeasurableSet.iUnion
  intro order
  have hHost : MeasurableSet {ω : GraphonOutcome n | graphonCommonHost W hSym ω = G} :=
    (MeasurableSet.of_discrete (s := {z : ArrivalSample (Fin n) | cutGraph pairStatus 1 z = G})).preimage
      (measurable_graphonCommonHostStatus hSym hW)
  have hOrder := (measurableSet_realizedPriorityOrder_eq G order).preimage
    (measurable_snd : Measurable (Prod.snd : GraphonOutcome n → GraphonPairMarks n))
  exact (hHost.inter hOrder).inter (MeasurableSet.const _)

theorem graphon_paper_coincidentHits
    {W : I → I → I} (hSym : ∀ x y, W x y = W y x)
    (hW : Measurable (Function.uncurry W)) (hconn : KernelConnected volume (graphonKernel W))
    (htail : (fun t : ℝ => (volume : Measure I).real {x | graphonDegree volume W x ≤ t})
      =o[𝓝[>] (0 : ℝ)] fun t => t)
    {K : ℕ} (_hK : 2 ≤ K) :
    let events n := (graphonPriorityRanks W hSym (fun _ : Fin n → I => 0) 0).coincidentHits (K - 1)
    (∀ n, MeasurableSet (events n)) ∧
      Tendsto (fun n => (graphonCommonLaw n).real (events n)) atTop (𝓝 1) := by
  exact ⟨fun _ => measurableSet_graphonPriorityCoincidentHits hSym hW _ _ (K - 1),
    graphon_priority_coincidentHits_tendsto_one hSym hW hconn htail (K - 1)
      (fun _ _ => 0) (fun _ => 0)⟩

end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Asymptotics unitInterval

namespace D5.S3.Combinatorics.Graph.Graphon

private theorem symmetric_measurable_representative {W : I → I → I}
    (hSym : ∀ x y, W x y = W y x)
    (hW : AEMeasurable (Function.uncurry W) ((volume : Measure I).prod volume)) :
    ∃ V : I → I → I, (∀ x y, V x y = V y x) ∧
      Measurable (Function.uncurry V) ∧
      (Function.uncurry W) =ᵐ[(volume : Measure I).prod volume] (Function.uncurry V) := by
  let F := hW.mk (Function.uncurry W)
  let V := fun x y => min (F (x,y)) (F (y,x))
  refine ⟨V, fun x y => min_comm _ _, hW.measurable_mk.min
    (hW.measurable_mk.comp measurable_swap), ?_⟩
  have hs := (Measure.measurePreserving_swap (μ := (volume : Measure I)) (ν := (volume : Measure I))).quasiMeasurePreserving
  filter_upwards [hW.ae_eq_mk, hs.ae hW.ae_eq_mk] with x hx hy
  change W x.1 x.2 = F x at hx
  change W x.2 x.1 = F x.swap at hy
  change W x.1 x.2 = min (F x) (F x.swap)
  rw [← hx, ← hy, hSym x.2 x.1, min_self]

private theorem graphonTypePair_measurePreserving {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun x : Fin n → I => (x i, x j)) (graphonTypeLaw n)
      ((volume : Measure I).prod volume) := by
  let μ : Fin n → Measure I := fun _ => volume
  have hi := measurePreserving_eval (μ := μ) i
  have hj := measurePreserving_eval (μ := μ) j
  have hind : iIndepFun (fun (k : Fin n) (x : Fin n → I) => x k) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  exact ⟨hi.measurable.prodMk hj.measurable, by
    change (Measure.pi μ).map (fun x => (Function.eval i x, Function.eval j x)) = _
    rw [(hind.indepFun hij).map_prod_eq_prod_map_map hi.measurable.aemeasurable
      hj.measurable.aemeasurable, hi.map_eq, hj.map_eq]⟩

private theorem graphonCommonHost_ae_congr {W V : I → I → I} {n : ℕ}
    (hW : ∀ x y, W x y = W y x) (hV : ∀ x y, V x y = V y x)
    (h : (Function.uncurry W) =ᵐ[(volume : Measure I).prod volume] (Function.uncurry V)) :
    (graphonCommonHost (n := n) W hW) =ᵐ[graphonCommonLaw n] (graphonCommonHost V hV) := by
  have hp : MeasurePreserving (fun ω : GraphonOutcome n => ω.1.1) (graphonCommonLaw n)
      (graphonTypeLaw n) := measurePreserving_fst.comp measurePreserving_fst
  have hall : ∀ᵐ ω : GraphonOutcome n ∂graphonCommonLaw n,
      ∀ i j : Fin n, i ≠ j → W (ω.1.1 i) (ω.1.1 j) = V (ω.1.1 i) (ω.1.1 j) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ hne => (hne hij).elim)
    · exact ((graphonTypePair_measurePreserving hij).comp hp).quasiMeasurePreserving.ae h |>.mono
        (fun _ e _ => e)
  filter_upwards [hall] with ω hω
  ext i j
  rw [graphonCommonHost_adj, graphonCommonHost_adj, fixedTypeWeights_mk, fixedTypeWeights_mk]
  by_cases hij : i = j
  · simp [hij]
  · rw [hω i j hij]

/-- The hitting assertion for Lebesgue-measurable graphons, evaluated on the original kernel. -/
theorem graphon_paper_lebesgue_coincidentHits
    (W : I → I → I) (hSym : ∀ x y, W x y = W y x)
    (hW : AEMeasurable (Function.uncurry W) ((volume : Measure I).prod volume))
    (hconn : KernelConnected volume (graphonKernel W))
    (htail : (fun t : ℝ => (volume : Measure I).real {x | graphonDegree volume W x ≤ t})
      =o[𝓝[>] (0 : ℝ)] fun t => t)
    (K : ℕ) (hK : 2 ≤ K) :
    let events n := (graphonPriorityRanks W hSym (fun _ : Fin n → I => 0) 0).coincidentHits (K - 1)
    (∀ n, NullMeasurableSet (events n) (graphonCommonLaw n)) ∧
      Tendsto (fun n => (graphonCommonLaw n).real (events n)) atTop (𝓝 1) := by
  obtain ⟨V, hSymV, hV, hEq⟩ := symmetric_measurable_representative hSym hW
  have hKernel : graphonKernel W =ᵐ[(volume : Measure I).prod volume] graphonKernel V :=
    hEq.mono fun z hz => congrArg Subtype.val hz
  have hconnV : KernelConnected volume (graphonKernel V) := by
    intro A hA hleft hright
    rw [← integral_congr_ae (ae_restrict_of_ae hKernel)]
    exact hconn A hA hleft hright
  have hDeg : graphonDegree volume W =ᵐ[(volume : Measure I)] graphonDegree volume V := by
    filter_upwards [Measure.ae_ae_of_ae_prod hKernel] with x hx
    exact integral_congr_ae hx
  have hTailEq (t : ℝ) :
      (volume : Measure I).real {x | graphonDegree volume W x ≤ t} =
        (volume : Measure I).real {x | graphonDegree volume V x ≤ t} :=
    congrArg ENNReal.toReal (measure_congr (hDeg.mono fun x hx => by simp [hx]))
  have htailV := htail.congr' (Eventually.of_forall hTailEq) EventuallyEq.rfl
  obtain ⟨hm, ht⟩ := graphon_paper_coincidentHits hSymV hV hconnV htailV hK
  have hevents (n : ℕ) :
    ((graphonPriorityRanks W hSym (fun _ : Fin n → I => 0) 0).coincidentHits (K - 1)) =ᵐ[graphonCommonLaw n]
      ((graphonPriorityRanks V hSymV (fun _ : Fin n → I => 0) 0).coincidentHits (K - 1)) := by
    filter_upwards [graphonCommonHost_ae_congr (n := n) hSym hSymV hEq] with ω hω
    simp only [EndpointRanks.coincidentHits, Set.mem_ofPred_eq, EndpointRanks.degreeStages,
      EndpointRanks.connectivityStages, graphonPriorityRanks, priorityEndpointRanks]
    generalize graphonCommonHost W hSym ω = G at hω ⊢
    subst G
    rfl
  exact ⟨fun n => (hm n).nullMeasurableSet.congr (hevents n).symm,
    ht.congr (fun n => congrArg ENNReal.toReal (measure_congr (hevents n).symm))⟩

end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory Filter Set
open scoped ENNReal Topology Asymptotics unitInterval

namespace D5.S3.Combinatorics.Graph.Graphon

/-- First attained prefix index with infinity when the stage set is empty. -/
noncomputable def hittingIndex (S : Set ℕ) : WithTop ℕ := by
  classical
  exact if h : ∃ i, i ∈ S then (Nat.find h : WithTop ℕ) else ⊤

private theorem hittingIndex_eq_of_isLeast {S : Set ℕ} {i : ℕ} (hi : IsLeast S i) :
    hittingIndex S = (i : WithTop ℕ) := by
  classical
  let h : ∃ j, j ∈ S := ⟨i, hi.1⟩
  have hleast : IsLeast S (Nat.find h) :=
    ⟨Nat.find_spec h, fun _ hj => Nat.find_min' h hj⟩
  simp only [hittingIndex, dite_eq_left h, hleast.unique hi]

/-- Equality of the ordinary hitting indices, allowing a missing hit to be infinity. -/
def paperHittingAgreement {n : ℕ} (W : I → I → I) (hSym : ∀ x y, W x y = W y x)
    (K : ℕ) : Set (GraphonOutcome n) :=
  {ω |
    let R := graphonPriorityRanks W hSym (fun _ : Fin n → I => 0) 0
    hittingIndex ({_i | K < n} ∩ R.connectivityStages (K - 1) ω) =
      hittingIndex (R.degreeStages (K - 1) ω)}

private theorem finiteHits_subset_paperHittingAgreement {n K : ℕ} (hn : K < n)
    {W : I → I → I} (hSym : ∀ x y, W x y = W y x) :
    (graphonPriorityRanks W hSym (fun _ : Fin n → I => 0) 0).coincidentHits (K - 1) ⊆
      paperHittingAgreement W hSym K := by
  intro ω hω
  obtain ⟨i, hdeg, hconn⟩ := hω
  change hittingIndex ({_i | K < n} ∩ _) = _
  rw [show ({_i : ℕ | K < n} : Set ℕ) = univ by simp [hn], univ_inter,
    hittingIndex_eq_of_isLeast hdeg, hittingIndex_eq_of_isLeast hconn]

/-- Conjecture 5.1 of Gacitúa Fuentes, Kiwi and Pavez-Signé, arXiv:2611.33540v1. -/
theorem graphon_conjecture_5_1
    (W : I → I → I) (hSym : ∀ x y, W x y = W y x)
    (hW : AEMeasurable (Function.uncurry W) ((volume : Measure I).prod volume))
    (hconn : KernelConnected volume (graphonKernel W))
    (htail : Tendsto (fun t : ℝ => (volume : Measure I).real {x | graphonDegree volume W x ≤ t} / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (K : ℕ) (hK : 2 ≤ K) :
    Tendsto (fun n => (graphonCommonLaw n).real (paperHittingAgreement W hSym K)) atTop (𝓝 1) := by
  have hne : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ne_of_gt ht
  have hsmall := (Asymptotics.isLittleO_iff_tendsto' (hne.mono fun _ ht h => (ht h).elim)).2 htail
  have hfinite := (graphon_paper_lebesgue_coincidentHits W hSym hW hconn hsmall K hK).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hfinite tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop K] with n hn
    exact measureReal_mono (finiteHits_subset_paperHittingAgreement hn hSym)
  · exact Eventually.of_forall fun n => measureReal_le_one

end D5.S3.Combinatorics.Graph.Graphon

end

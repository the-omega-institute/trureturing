/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/ComparisonEvent
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/ComparisonEvent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Probability convergence for the comparison event from spectral moment tails. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.MomentComparison
import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.FixedCliques

/-! Probability convergence for the comparison event from spectral moment tails. -/

open MeasureTheory Measure unitInterval Filter
open scoped Topology ENNReal
namespace Jadav42427
noncomputable section

def failure (p : I) (E : Set LabeledGraph) (n : ℕ) : ℝ≥0∞ :=
  SimpleGraph.binomialRandom (Fin (n+1)) p {G | (⟨n, G⟩ : LabeledGraph) ∉ E}

def graphLawFilter (p : I) : Filter LabeledGraph where
  sets := {E | Tendsto (failure p E) atTop (𝓝 0)}
  univ_sets := by
    change Tendsto (failure p Set.univ) atTop (𝓝 0)
    have h : failure p Set.univ = fun _ => 0 := by
      funext n
      unfold failure
      have hs : {G : SimpleGraph (Fin (n+1)) | (⟨n,G⟩ : LabeledGraph) ∉ Set.univ} = ∅ := by
        ext G
        exact ⟨fun h => h (Set.mem_univ _), False.elim⟩
      exact (congrArg (SimpleGraph.binomialRandom (Fin (n+1)) p) hs).trans measure_empty
    rw [h]
    exact tendsto_const_nhds
  sets_of_superset := by
    intro A B hA hAB
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA
      (fun _ => bot_le) (fun _ => measure_mono fun _ h => fun h' => h (hAB h'))
  inter_sets := by
    classical
    intro A B hA hB
    have hsum : Tendsto (fun n => failure p A n + failure p B n) atTop (𝓝 0) := by
      simpa only [zero_add] using hA.add hB
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
    intro n
    unfold failure
    rw [show {G : SimpleGraph (Fin (n+1)) | (⟨n,G⟩ : LabeledGraph) ∉ A ∩ B} =
      {G | (⟨n,G⟩ : LabeledGraph) ∉ A} ∪ {G | (⟨n,G⟩ : LabeledGraph) ∉ B} by
        ext G
        change ¬ (_ ∧ _) ↔ ¬ _ ∨ ¬ _
        exact not_and_or]
    exact measure_union_le _ _

theorem eventually_graphLawFilter_iff (p : I) (P : LabeledGraph → Prop) :
    (∀ᶠ z in graphLawFilter p, P z) ↔
      Tendsto (fun n : ℕ => SimpleGraph.binomialRandom (Fin (n+1)) p {G | ¬ P ⟨n,G⟩})
        atTop (𝓝 0) := Iff.rfl

theorem tendsto_size_graphLawFilter (p : I) : Tendsto size (graphLawFilter p) atTop := by
  apply tendsto_atTop.2
  intro b
  apply (eventually_graphLawFilter_iff p _).2
  have h : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hz : (fun n => SimpleGraph.binomialRandom (Fin (n+1)) p
      {G | ¬ b ≤ size (⟨n,G⟩ : LabeledGraph)}) =ᶠ[atTop] (fun _ => (0 : ℝ≥0∞)) := by
    filter_upwards [h.eventually_ge_atTop b] with n hn
    have hset : {G : SimpleGraph (Fin (n+1)) | ¬ b ≤ size (⟨n,G⟩ : LabeledGraph)} = ∅ := by
      ext G
      exact ⟨fun hv => hv hn, False.elim⟩
    rw [hset, measure_empty]
  exact tendsto_const_nhds.congr' hz.symm

theorem moment_probability_iff (p : I) (X : LabeledGraph → ℝ) (a : ℝ) :
    Tendsto X (graphLawFilter p) (𝓝 a) ↔
    ∀ ε > 0, Tendsto (fun n : ℕ => SimpleGraph.binomialRandom (Fin (n+1)) p
      {G | ε ≤ |X ⟨n,G⟩ - a|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq, eventually_graphLawFilter_iff, not_lt]

theorem eventually_cliqueNum_graphLawFilter (p : I) (hp : 0 < (p : ℝ)) (K : ℕ) (hK : K ≠ 0) :
    ∀ᶠ z in graphLawFilter p, K ≤ z.2.cliqueNum := by
  apply (eventually_graphLawFilter_iff p _).2
  simpa only [not_le, Function.comp_def] using
    (cliqueNum_failure_tendsto_zero K hK p hp).comp (tendsto_add_atTop_nat 1)

theorem cliquebound_failure_tendsto_zero_of_moments (p : I) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1)
    (hT : ∀ k ∈ ({1,2,3,4} : Finset ℕ), ∀ ε > 0,
      Tendsto (fun n : ℕ => SimpleGraph.binomialRandom (Fin n) p
        {G | ε ≤ |tAdj G (p : ℝ) k - adjLimit k|}) atTop (𝓝 0))
    (hU : ∀ k ∈ ({1,2,3,4} : Finset ℕ), ∀ ε > 0,
      Tendsto (fun n : ℕ => SimpleGraph.binomialRandom (Fin n) p
        {G | ε ≤ |tLap G (p : ℝ) k - lapLimit k|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => SimpleGraph.binomialRandom (Fin (n+1)) p
      {G | ¬ cliqueboundComparison G}) atTop (𝓝 0) := by
  let q := (p : ℝ)
  have hq : q^2 + 2*q*(1-q) < 1 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hp')]
  obtain ⟨c, hc, hc'⟩ := exists_between hq
  have hc0 : 0 ≤ c := (add_nonneg (sq_nonneg q) (by positivity [sub_pos.mpr hp'])).trans hc.le
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - Real.sqrt c))
  have hK0 : K ≠ 0 := by
    have hs : Real.sqrt c < 1 := (Real.sqrt_lt_sqrt hc0 hc').trans_eq Real.sqrt_one
    have hh : 0 ≤ 1 / (1 - Real.sqrt c) := by positivity [sub_pos.mpr hs]
    exact Nat.ne_of_gt (Nat.cast_pos.mp (hh.trans_lt hK))
  have hT' (k : ℕ) (hk : k ∈ ({1,2,3,4} : Finset ℕ)) :
      Tendsto (fun z : LabeledGraph => tAdj z.2 q k)
      (graphLawFilter p) (𝓝 (adjLimit k)) := by
    apply (moment_probability_iff _ _ _).2
    intro ε he
    exact (hT k hk ε he).comp (tendsto_add_atTop_nat 1)
  have hU' (k : ℕ) (hk : k ∈ ({1,2,3,4} : Finset ℕ)) :
      Tendsto (fun z : LabeledGraph => tLap z.2 q k)
      (graphLawFilter p) (𝓝 (lapLimit k)) := by
    apply (moment_probability_iff _ _ _).2
    intro ε he
    exact (hU k hk ε he).comp (tendsto_add_atTop_nat 1)
  apply (eventually_graphLawFilter_iff p (fun z => cliqueboundComparison z.2)).1
  filter_upwards [eventually_spectral_comparison q hp hp' _ (tendsto_size_graphLawFilter p)
    hT' hU' c hc, eventually_cliqueNum_graphLawFilter p hp K hK0] with z hz hcl
  exact graph_bound_chain z.2 hz.1 hz.2.1 hc0 hc' hz.2.2 hK hcl

def comparisonEvent : (n : ℕ) → Set (SimpleGraph (Fin n))
  | 0 => ∅
  | _n+1 => {G | cliqueboundComparison G}

theorem cliquebound_probability_tendsto_one_of_moments (p : I) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1)
    (hT : ∀ k ∈ ({1,2,3,4} : Finset ℕ), ∀ ε > 0,
      Tendsto (fun n : ℕ => SimpleGraph.binomialRandom (Fin n) p
        {G | ε ≤ |tAdj G (p : ℝ) k - adjLimit k|}) atTop (𝓝 0))
    (hU : ∀ k ∈ ({1,2,3,4} : Finset ℕ), ∀ ε > 0,
      Tendsto (fun n : ℕ => SimpleGraph.binomialRandom (Fin n) p
        {G | ε ≤ |tLap G (p : ℝ) k - lapLimit k|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => SimpleGraph.binomialRandom (Fin n) p (comparisonEvent n))
      atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  let f (n : ℕ) := SimpleGraph.binomialRandom (Fin (n+1)) p (comparisonEvent (n+1))
  change Tendsto f atTop (𝓝 1)
  apply (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top
    (fun n => prob_le_one (μ := SimpleGraph.binomialRandom (Fin (n+1)) p))).1
  refine (cliquebound_failure_tendsto_zero_of_moments p hp hp' hT hU).congr (fun n => ?_)
  have : MeasurableSingletonClass (SimpleGraph (Fin (n+1))) := ⟨fun G => by
    have h := (measurableSet_singleton G.edgeSet).preimage SimpleGraph.measurable_edgeSet
    have heq : SimpleGraph.edgeSet ⁻¹' {G.edgeSet} = {G} := by
      ext H
      exact ⟨fun hh => SimpleGraph.edgeSet_injective hh, fun hh => congrArg SimpleGraph.edgeSet hh⟩
    rwa [heq] at h⟩
  have hmeas : MeasurableSet (comparisonEvent (n+1)) := (Set.toFinite _).measurableSet
  exact (measure_compl hmeas (measure_ne_top _ _)).trans (by rw [measure_univ])

end
end Jadav42427

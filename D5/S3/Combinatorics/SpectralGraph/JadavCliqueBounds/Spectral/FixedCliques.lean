/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/FixedCliques
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/FixedCliques
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecificLimits.Basic, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique, mathlib/module/Mathlib.Logic.Equiv.Fin.Basic, mathlib/module/Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs, mathlib/module/Mathlib.Probability.Independence.Basic]
   utility: none
   digest: Independent vertex blocks give arbitrarily large fixed cliques asymptotically. -/

import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Probability.Independence.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Independent vertex blocks give arbitrarily large fixed cliques asymptotically. -/

open MeasureTheory Measure ProbabilityTheory unitInterval Filter
open scoped ENNReal NNReal Topology
namespace Jadav42427

variable {V : Type*} [Fintype V]

def containsEdges (s : Finset (Sym2 V)) : Set (SimpleGraph V) :=
  {G | (s : Set (Sym2 V)) ⊆ G.edgeSet}

theorem measurable_containsEdges (s : Finset (Sym2 V)) :
    MeasurableSet (containsEdges s) := by
  have h : containsEdges s = ⋂ e : s, {G : SimpleGraph V | (e : Sym2 V) ∈ G.edgeSet} := by
    ext G
    simp [containsEdges, Set.subset_def]
  rw [h]
  exact MeasurableSet.iInter fun e =>
    measurable_mem.mp (measurable_set_iff.mp SimpleGraph.measurable_edgeSet (e : Sym2 V))

theorem measure_containsEdges (p : I) (s : Finset (Sym2 V))
    (hs : ∀ e ∈ s, ¬ e.IsDiag) :
    SimpleGraph.binomialRandom V p (containsEdges s) = (toNNReal p : ℝ≥0∞)^s.card := by
  rw [SimpleGraph.binomialRandom_eq_map, Measure.map_apply SimpleGraph.measurable_fromEdgeSet
    (measurable_containsEdges s), setBernoulli_apply']
  have h : (fun p : Sym2 V → Prop ↦ {i | p i}) ⁻¹'
      (SimpleGraph.fromEdgeSet ⁻¹' containsEdges s) =
      Set.pi (s : Set (Sym2 V)) (fun _ => {True}) := by
    ext f
    simp only [Set.mem_preimage, containsEdges, Set.mem_ofPred_eq,
      SimpleGraph.edgeSet_fromEdgeSet, Set.subset_def, Set.mem_sdiff, Finset.mem_coe,
      Sym2.mem_diagSet, Set.mem_pi, Set.mem_singleton_iff]
    exact ⟨fun h e he => propext ⟨fun _ => trivial, fun _ => (h e he).1⟩,
      fun h e he => ⟨(h e he).mpr trivial, hs e he⟩⟩
  rw [h, infinitePi_pi (fun i : Sym2 V => Ber(i ∈ Sym2.diagSetᶜ, False, p)) (s := s)
    (t := fun _ => ({True} : Set Prop))
    (fun _ _ => measurableSet_singleton _)]
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun e he => ?_
  simp [hs e he]

theorem disjoint_containsEdges_independent {ι : Type*} (p : I)
    (E : ι → Finset (Sym2 V)) (hn : ∀ i e, e ∈ E i → ¬ e.IsDiag)
    (hd : Pairwise fun i j => Disjoint (E i) (E j)) :
    iIndepSet (fun i => containsEdges (E i)) (SimpleGraph.binomialRandom V p) := by
  apply (iIndepSet_iff_meas_biInter (fun i => measurable_containsEdges (E i))).2
  intro s
  classical
  rw [show (⋂ i ∈ s, containsEdges (E i)) = containsEdges (s.biUnion E) by
    ext G
    simp [containsEdges, Set.subset_def]
    grind]
  rw [measure_containsEdges p _ (fun e he => by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact hn i e hi)]
  simp_rw [measure_containsEdges p _ (hn _)]
  rw [Finset.card_biUnion (fun i _ j _ hij => hd hij), Finset.prod_pow_eq_pow_sum]

theorem no_block_probability {ι : Type*} [Fintype ι] (p : I)
    (E : ι → Finset (Sym2 V)) (hn : ∀ i e, e ∈ E i → ¬ e.IsDiag)
    (hd : Pairwise fun i j => Disjoint (E i) (E j))
    (k : ℕ) (hk : ∀ i, (E i).card = k) :
    SimpleGraph.binomialRandom V p (⋂ i, (containsEdges (E i))ᶜ) =
      (1 - (toNNReal p : ℝ≥0∞)^k)^Fintype.card ι := by
  have hi := (iIndepSet_iff_iIndep _ _).1 (disjoint_containsEdges_independent p E hn hd)
  rw [hi.meas_iInter
    (fun i => (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl)]
  simp_rw [measure_compl (measurable_containsEdges _) (measure_ne_top _ _),
    measure_univ, measure_containsEdges p _ (hn _), hk, Finset.prod_const, Finset.card_univ]

def blockEmbedding {n b K : ℕ} (hn : b * K ≤ n) (i : Fin b) : Fin K ↪ Fin n :=
  ((Function.Embedding.sectR i (Fin K)).trans finProdFinEquiv.toEmbedding).trans
    ⟨Fin.castLE hn, Fin.castLE_injective hn⟩

def blockEdges {n b K : ℕ} (hn : b * K ≤ n) (i : Fin b) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin K)).edgeFinset.map (blockEmbedding hn i).sym2Map

theorem blockEdges_card {n b K : ℕ} (hn : b * K ≤ n) (i : Fin b) :
    (blockEdges hn i).card = K.choose 2 := by
  rw [blockEdges, Finset.card_map, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

theorem blockEdges_nondiagonal {n b K : ℕ} (hn : b * K ≤ n) (i : Fin b)
    {e : Sym2 (Fin n)} (he : e ∈ blockEdges hn i) : ¬ e.IsDiag := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
  exact (Sym2.isDiag_map (blockEmbedding hn i).injective).not.mpr
    ((⊤ : SimpleGraph (Fin K)).not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp hf))

theorem blockEmbeddings_disjoint {n b K : ℕ} (hn : b * K ≤ n) {i j : Fin b}
    (hij : i ≠ j) (x y : Fin K) : blockEmbedding hn i x ≠ blockEmbedding hn j y := by
  intro h
  have he : (i, x) = (j, y) :=
    finProdFinEquiv.injective (Fin.castLE_injective hn h)
  exact hij (congrArg Prod.fst he)

theorem blockEdges_disjoint {n b K : ℕ} (hn : b * K ≤ n) :
    Pairwise fun i j => Disjoint (blockEdges hn i) (blockEdges hn j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro e hi hj
  obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨g, _, he⟩ := Finset.mem_map.mp hj
  induction f using Sym2.ind with
  | h x y =>
    have hmem : blockEmbedding hn i x ∈ g.map (blockEmbedding hn j) := by
      rw [show g.map (blockEmbedding hn j) = s(blockEmbedding hn i x, blockEmbedding hn i y)
        from he]
      simp
    obtain ⟨z, _, hz⟩ := Sym2.mem_map.mp hmem
    exact blockEmbeddings_disjoint hn hij x z hz.symm

theorem block_clique {n b K : ℕ} (hn : b * K ≤ n) (i : Fin b) {G : SimpleGraph (Fin n)}
    (h : G ∈ containsEdges (blockEdges hn i)) : K ≤ G.cliqueNum := by
  let f := blockEmbedding hn i
  let t : Finset (Fin n) := Finset.univ.map f
  have hc : G.IsClique t := by
    intro x hx y hy hne
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b', _, rfl⟩ := Finset.mem_map.mp hy
    apply (SimpleGraph.mem_edgeSet G).mp
    apply h
    apply Finset.mem_map.mpr
    refine ⟨s(a, b'), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (SimpleGraph.top_adj a b').2 (fun h => hne (congrArg f h))
  simpa [t] using hc.card_le_cliqueNum

theorem cliqueNum_failure_le (n K : ℕ) (p : I) :
    SimpleGraph.binomialRandom (Fin n) p {G | G.cliqueNum < K} ≤
      (1 - (toNNReal p : ℝ≥0∞)^(K.choose 2))^(n / K) := by
  let h : n / K * K ≤ n := Nat.div_mul_le_self n K
  calc
    _ ≤ SimpleGraph.binomialRandom (Fin n) p (⋂ i, (containsEdges (blockEdges h i))ᶜ) := by
      apply measure_mono
      intro G hG
      simp only [Set.mem_iInter, Set.mem_compl_iff]
      exact fun i hi => (not_le_of_gt hG) (block_clique h i hi)
    _ = _ := by
      simpa using no_block_probability p (blockEdges h)
        (fun i _ he => blockEdges_nondiagonal h i he) (blockEdges_disjoint h)
        (K.choose 2) (blockEdges_card h)

theorem cliqueNum_failure_tendsto_zero (K : ℕ) (hK : K ≠ 0) (p : I)
    (hp : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ => SimpleGraph.binomialRandom (Fin n) p {G | G.cliqueNum < K})
      atTop (𝓝 0) := by
  have hp' : 0 < (toNNReal p : ℝ≥0∞) := by
    exact ENNReal.coe_pos.mpr (by exact_mod_cast hp)
  have hq : 1 - (toNNReal p : ℝ≥0∞)^(K.choose 2) < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (pow_ne_zero _ hp'.ne')
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq).comp (Nat.tendsto_div_const_atTop hK))
    (fun _ => bot_le) (fun n => cliqueNum_failure_le n K p)

end Jadav42427

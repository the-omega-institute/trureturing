/- GID: D5/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialRoots
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialRoots
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Greatest real roots and induced deletion for independence-polynomial evaluations. -/

import D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! Greatest real roots of finite independence polynomials and induced deletion. -/

set_option autoImplicit false

open scoped BigOperators Classical

namespace D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots

open Finset
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion

variable {V : Type*}

/-- The ordinary independence evaluation on the finite induced vertex domain `U`. -/
noncomputable def independenceEval (G : SimpleGraph V) (U : Finset V) (x : ℝ) : ℝ :=
  partition G U (fun _ => x)

private noncomputable def realPolynomial (G : SimpleGraph V) (U : Finset V) :
    Polynomial ℝ :=
  (independencePolynomial G U).map (Int.castRingHom ℝ)

private theorem realPolynomial_eval (G : SimpleGraph V) (U : Finset V) (x : ℝ) :
    (realPolynomial G U).eval x = independenceEval G U x := by
  rw [realPolynomial, Polynomial.eval_map]
  simpa only [independencePolynomial, independenceEval, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X] using
    map_partition G (Polynomial.eval₂RingHom (Int.castRingHom ℝ) x) U
      (fun _ => (Polynomial.X : Polynomial ℤ))

@[simp] theorem independenceEval_zero (G : SimpleGraph V) (U : Finset V) :
    independenceEval G U 0 = 1 := by
  have hempty : (∅ : Finset V) ∈ configurations G U := by
    simp [configurations, SimpleGraph.IsIndepSet]
  unfold independenceEval partition
  calc
    _ = ∏ v ∈ (∅ : Finset V), (0 : ℝ) := by
      apply Finset.sum_eq_single_of_mem _ hempty
      intro S _ hne
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact Finset.prod_eq_zero hv rfl
    _ = 1 := Finset.prod_empty

@[simp] theorem independenceEval_singleton (G : SimpleGraph V) (v : V) (x : ℝ) :
    independenceEval G {v} x = 1 + x := by
  have hsets : configurations G {v} = {∅, {v}} := by
    ext S
    simp only [configurations, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro (rfl | rfl) <;> simp [SimpleGraph.IsIndepSet]
  rw [independenceEval, partition, hsets, Finset.sum_insert (by simp)]
  simp

private theorem realPolynomial_ne_zero (G : SimpleGraph V) (U : Finset V) :
    realPolynomial G U ≠ 0 := by
  intro hp
  have h := realPolynomial_eval G U 0
  rw [hp, Polynomial.eval_zero, independenceEval_zero] at h
  exact zero_ne_one h

private theorem mem_realPolynomial_roots (G : SimpleGraph V) (U : Finset V) (x : ℝ) :
    x ∈ (realPolynomial G U).roots.toFinset ↔ independenceEval G U x = 0 := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (realPolynomial_ne_zero G U),
    Polynomial.IsRoot.def, realPolynomial_eval]

/-- A singleton supplies a root to the finite union. All members are positive above
the greatest root up to zero, and nonnegative at the endpoint as well. -/
theorem exists_common_root_bound {ι : Type*} (family : Finset ι)
    (graph : ι → SimpleGraph V) (domain : ι → Finset V)
    (hsingle : ∃ i ∈ family, ∃ v, domain i = {v}) :
    ∃ r ∈ Set.Ico (-1 : ℝ) 0,
      IsGreatest {x : ℝ | ∃ i ∈ family, independenceEval (graph i) (domain i) x = 0} r ∧
      (∀ i ∈ family, ∀ x ∈ Set.Ioc r 0, 0 < independenceEval (graph i) (domain i) x) ∧
      (∀ i ∈ family, ∀ x ∈ Set.Icc r 0, 0 ≤ independenceEval (graph i) (domain i) x) := by
  let roots := family.biUnion (fun i => (realPolynomial (graph i) (domain i)).roots.toFinset)
  have hmem (x : ℝ) : x ∈ roots ↔ ∃ i ∈ family, independenceEval (graph i) (domain i) x = 0 := by
    simp only [roots, Finset.mem_biUnion, mem_realPolynomial_roots]
  obtain ⟨i, hi, v, hdomain⟩ := hsingle
  have hminus : (-1 : ℝ) ∈ roots := (hmem _).mpr ⟨i, hi, by rw [hdomain]; simp⟩
  have hroots : roots.Nonempty := ⟨-1, hminus⟩
  let r := roots.max' hroots
  have hgreatest :
      IsGreatest {x : ℝ | ∃ j ∈ family, independenceEval (graph j) (domain j) x = 0} r :=
    ⟨(hmem r).mp (Finset.max'_mem roots hroots),
      fun {x} hx => Finset.le_max' roots x ((hmem x).mpr hx)⟩
  have hr_lt : r < 0 := by
    apply lt_of_not_ge
    intro hr
    obtain ⟨j, _, hzero⟩ := hgreatest.1
    have hval : 1 ≤ independenceEval (graph j) (domain j) r :=
      one_le_partition (graph j) (domain j) (fun _ => r) (fun _ _ => hr)
    rw [hzero] at hval
    exact (not_le_of_gt zero_lt_one) hval
  have hcontinuous (j : ι) : Continuous (independenceEval (graph j) (domain j)) := by
    simpa only [realPolynomial_eval] using (realPolynomial (graph j) (domain j)).continuous
  have hpos : ∀ j ∈ family, ∀ x ∈ Set.Ioc r 0, 0 < independenceEval (graph j) (domain j) x := by
    intro j hj x hx
    by_contra! hn
    have hbetween : (0 : ℝ) ∈ Set.Icc (independenceEval (graph j) (domain j) x)
        (independenceEval (graph j) (domain j) 0) := by
      rw [independenceEval_zero]
      exact ⟨hn, zero_le_one⟩
    obtain ⟨y, hy, hyzero⟩ := intermediate_value_Icc hx.2 (hcontinuous j).continuousOn hbetween
    exact (not_le_of_gt (hx.1.trans_le hy.1)) (hgreatest.2 ⟨j, hj, hyzero⟩)
  refine ⟨r, ⟨Finset.le_max' roots _ hminus, hr_lt⟩, hgreatest, hpos, ?_⟩
  intro j hj x hx
  have hclosed : IsClosed {y : ℝ | 0 ≤ independenceEval (graph j) (domain j) y} :=
    isClosed_le continuous_const (hcontinuous j)
  have hsubset : Set.Ioc r 0 ⊆ {y : ℝ | 0 ≤ independenceEval (graph j) (domain j) y} :=
    fun y hy => (hpos j hj y hy).le
  have hxclosure : x ∈ closure (Set.Ioc r 0) := by
    rwa [closure_Ioc hr_lt.ne]
  exact closure_minimal hsubset hclosed hxclosure

/-- Vertex deletions increase the evaluation at nonpositive activity wherever
every induced subdomain has nonnegative evaluation. -/
theorem independenceEval_le_of_subset (G : SimpleGraph V) {U W : Finset V}
    (hWU : W ⊆ U) {x : ℝ} (hx : x ≤ 0) (hnonneg : ∀ S ⊆ U, 0 ≤ independenceEval G S x) :
    independenceEval G U x ≤ independenceEval G W x := by
  refine Finset.eraseInduction (p := fun T => W ⊆ T →
    (∀ S ⊆ T, 0 ≤ independenceEval G S x) → independenceEval G T x ≤ independenceEval G W x)
    ?_ U hWU hnonneg
  intro T ih hWT hT
  by_cases heq : W = T
  · rw [heq]
  obtain ⟨v, hv, hW⟩ := Finset.ssubset_iff_exists_subset_erase.mp
    (ssubset_of_subset_of_ne hWT heq)
  have hclosedSub : closedComplement G T v ⊆ T :=
    fun _ hu => Finset.mem_of_mem_erase (Finset.mem_filter.mp hu).1
  have hstep : independenceEval G T x ≤ independenceEval G (T.erase v) x := by
    change partition G T (fun _ => x) ≤ partition G (T.erase v) (fun _ => x)
    rw [partition_delete G T v hv]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hx (hT _ hclosedSub))
  exact hstep.trans (ih v hv hW (fun S hS => hT S (hS.trans (Finset.erase_subset _ _))))

/-- The common root maximum for all induced subdomains is attained on the
whole domain. It gives the inclusive vertex-deletion comparison interval. -/
theorem exists_greatest_independence_root (G : SimpleGraph V) (U : Finset V) (hU : U.Nonempty) :
    ∃ r ∈ Set.Ico (-1 : ℝ) 0,
      IsGreatest {x : ℝ | independenceEval G U x = 0} r ∧
      (∀ W ⊆ U, ∀ x ∈ Set.Ioc r 0, 0 < independenceEval G W x) ∧
      (∀ W ⊆ U, ∀ x ∈ Set.Icc r 0, 0 ≤ independenceEval G W x) ∧
      (∀ W ⊆ U, ∀ x ∈ Set.Icc r 0, independenceEval G U x ≤ independenceEval G W x) := by
  obtain ⟨v, hv⟩ := hU
  obtain ⟨r, hr, hgreatest, hpos, hnonneg⟩ :=
    exists_common_root_bound U.powerset (fun _ => G) id
      ⟨{v}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv), v, rfl⟩
  have hnonneg' (W : Finset V) (hW : W ⊆ U) (x : ℝ) (hx : x ∈ Set.Icc r 0) :
      0 ≤ independenceEval G W x := hnonneg W (Finset.mem_powerset.mpr hW) x hx
  have hcompare (W : Finset V) (hW : W ⊆ U) (x : ℝ) (hx : x ∈ Set.Icc r 0) :
      independenceEval G U x ≤ independenceEval G W x :=
    independenceEval_le_of_subset G hW hx.2 (fun S hS => hnonneg' S hS x hx)
  obtain ⟨W, hW, hzero⟩ := hgreatest.1
  have hrcc : r ∈ Set.Icc r 0 := ⟨le_rfl, hr.2.le⟩
  have hroot : independenceEval G U r = 0 :=
    le_antisymm ((hcompare W (Finset.mem_powerset.mp hW) r hrcc).trans_eq hzero)
      (hnonneg' U Subset.rfl r hrcc)
  refine ⟨r, hr, ⟨hroot, ?_⟩, ?_, hnonneg', hcompare⟩
  · intro x hx
    exact hgreatest.2 ⟨U, Finset.mem_powerset.mpr Subset.rfl, hx⟩
  · intro S hS x hx
    exact hpos S (Finset.mem_powerset.mpr hS) x hx

/-- The full subgraph family uses spanning edge restrictions and finite vertex
domains. `hadd` is the constant-real specialization of the edge addition identity. -/
theorem exists_greatest_independence_root_subgraphs [Fintype V]
    (G : SimpleGraph V) (hV : (Finset.univ : Finset V).Nonempty)
    (hadd : ∀ (H : SimpleGraph V) (U : Finset V) (u v : V),
      u ∈ U → v ∈ U → u ≠ v → ¬ H.Adj u v → ∀ x : ℝ,
      independenceEval H U x = independenceEval (H ⊔ SimpleGraph.edge u v) U x +
        x ^ 2 * independenceEval H (closedComplement H U u ∩ closedComplement H U v) x) :
    ∃ r ∈ Set.Ico (-1 : ℝ) 0,
      IsGreatest {x : ℝ | independenceEval G Finset.univ x = 0} r ∧
      (∀ H ≤ G, ∀ W : Finset V, ∀ x ∈ Set.Ioc r 0, 0 < independenceEval H W x) ∧
      (∀ H ≤ G, ∀ W : Finset V, ∀ x ∈ Set.Icc r 0, 0 ≤ independenceEval H W x) ∧
      (∀ H ≤ G, ∀ W : Finset V, ∀ x ∈ Set.Icc r 0,
        independenceEval G Finset.univ x ≤ independenceEval H W x) := by
  let family : Finset (SimpleGraph V × Finset V) :=
    ((Finset.univ : Finset (SimpleGraph V)).filter (fun H => H ≤ G)).product
      (Finset.univ : Finset V).powerset
  have hmem (H : SimpleGraph V) (W : Finset V) : (H, W) ∈ family ↔ H ≤ G := by
    simp [family]
  obtain ⟨v, _⟩ := hV
  have hsingle : ∃ p ∈ family, ∃ w : V, p.2 = {w} :=
    ⟨(G, {v}), (hmem G {v}).mpr le_rfl, v, rfl⟩
  obtain ⟨r, hr, hgreatest, hpos, hnonneg⟩ := exists_common_root_bound family Prod.fst Prod.snd hsingle
  have hnonneg' (H : SimpleGraph V) (hHG : H ≤ G) (W : Finset V) (x : ℝ)
      (hx : x ∈ Set.Icc r 0) : 0 ≤ independenceEval H W x :=
    hnonneg (H, W) ((hmem H W).mpr hHG) x hx
  have hcompare (H : SimpleGraph V) (hHG : H ≤ G) (W : Finset V) (x : ℝ)
      (hx : x ∈ Set.Icc r 0) : independenceEval G Finset.univ x ≤ independenceEval H W x := by
    have hcompareEdges (K : SimpleGraph V) : K ≤ G → H ≤ K →
        independenceEval K Finset.univ x ≤ independenceEval H Finset.univ x := by
      induction K using (measure (fun L : SimpleGraph V => L.edgeSet.ncard)).wf.induction with
      | h K ih =>
        intro hKG hHK
        by_cases heq : K = H
        · rw [heq]
        have hdifference : ∃ a b : V, K.Adj a b ∧ ¬ H.Adj a b := by
          by_contra hn
          apply heq
          refine le_antisymm ?_ hHK
          intro a b hadj
          by_contra hmissing
          exact hn ⟨a, b, hadj, hmissing⟩
        obtain ⟨a, b, hKab, hHab⟩ := hdifference
        let K' := K \ SimpleGraph.edge a b
        have hK'K : K' ≤ K := sdiff_le
        have hK'G : K' ≤ G := hK'K.trans hKG
        have hHK' : H ≤ K' := le_sdiff.mpr ⟨hHK, (SimpleGraph.disjoint_edge H).mpr hHab⟩
        have hrestore : K' ⊔ SimpleGraph.edge a b = K :=
          sdiff_sup_cancel ((SimpleGraph.edge_le_iff K).mpr (Or.inr hKab))
        have hmissing : ¬ K'.Adj a b := by
          simp [K', SimpleGraph.sdiff_adj, SimpleGraph.edge_adj, hKab.ne]
        have hlt : K' < K := by
          calc
            K' < K' ⊔ SimpleGraph.edge a b := K'.lt_sup_edge a b hKab.ne hmissing
            _ = K := hrestore
        have hcard : K'.edgeSet.ncard < K.edgeSet.ncard :=
          Set.ncard_lt_ncard (SimpleGraph.edgeSet_strict_mono hlt) (Set.toFinite _)
        have heval := hadd K' Finset.univ a b (Finset.mem_univ _) (Finset.mem_univ _)
          hKab.ne hmissing x
        rw [hrestore] at heval
        have hstep : independenceEval K Finset.univ x ≤ independenceEval K' Finset.univ x := by
          rw [heval]
          apply le_add_of_nonneg_right
          apply mul_nonneg (sq_nonneg x)
          exact hnonneg' K' hK'G _ x hx
        exact hstep.trans (ih K' hcard hK'G hHK')
    exact (hcompareEdges G le_rfl hHG).trans
      (independenceEval_le_of_subset H (Finset.subset_univ W) hx.2
        (fun S _ => hnonneg' H hHG S x hx))
  obtain ⟨⟨H, W⟩, hHW, hzero⟩ := hgreatest.1
  have hrcc : r ∈ Set.Icc r 0 := ⟨le_rfl, hr.2.le⟩
  have hroot : independenceEval G Finset.univ r = 0 :=
    le_antisymm ((hcompare H ((hmem H W).mp hHW) W r hrcc).trans_eq hzero)
      (hnonneg' G le_rfl Finset.univ r hrcc)
  refine ⟨r, hr, ⟨hroot, ?_⟩, ?_, hnonneg', hcompare⟩
  · intro x hx
    exact hgreatest.2 ⟨(G, Finset.univ), (hmem G Finset.univ).mpr le_rfl, hx⟩
  · intro K hKG S x hx
    exact hpos (K, S) ((hmem K S).mpr hKG) x hx

end D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots

/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/IndexedMargin
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/NormalizedMargin
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Connect indexed degree and betweenness comparisons to native pair counts. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.SparseRemaining

open SimpleGraph Finset MostafaPerfectReversal MostafaSubdivision
open scoped BigOperators

namespace MostafaIndexedMargin

section
variable {V : Type*} [Fintype V] [LinearOrder V]

open private vertexEquiv index_vertexAt from D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.MostafaSparseGeodesics
open private vertexAt fraction from D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.MostafaFastGeodesics

local notation "I" => Fin (Fintype.card V)
local notation "vertices" => MostafaSparseGeodesics.vertexVector
local notation "T" => MostafaFastGeodesics.Table V (Option (ℕ × ℕ))

private theorem vertexAt_eq (i : I) :
    vertexAt i = (vertices V).get i := by
  let vs := (Finset.univ : Finset V).sort (· ≤ ·)
  have hi : i.val < vs.length := by simp [vs]
  change vs[i.val]'hi = vs.toArray[i.val]'(by simpa using hi)
  exact (List.getElem_toArray (xs := vs) (i := i.val) (by simpa using hi)).symm

private theorem vertex_strictMono :
    StrictMono (vertices V).get := by
  intro i j hij
  apply lt_of_le_of_ne
  · let vs := (Finset.univ : Finset V).sort (· ≤ ·)
    have hi : i.val < vs.length := by simp [vs]
    have hj : j.val < vs.length := by simp [vs]
    change vs.toArray[i.val]'(by simpa using hi) ≤ vs.toArray[j.val]'(by simpa using hj)
    rw [List.getElem_toArray, List.getElem_toArray]
    exact (Finset.pairwise_sort _ _).rel_get_of_lt (a := ⟨i,hi⟩) (b := ⟨j,hj⟩) hij
  · exact fun he => hij.ne ((vertexEquiv (V := V)).injective he)

def indexedFraction {n : ℕ} (a : Vector (Vector (Option (ℕ × ℕ)) n) n)
    (x s t : Fin n) : ℚ :=
  match (a.get s).get t, (a.get s).get x, (a.get x).get t with
  | some (d,c), some (e,p), some (f,q) =>
      if e + f = d then ((p*q : ℕ) : ℚ) / c else 0
  | _, _, _ => 0

theorem fraction_eq_indexed (a : T) (x s t : I) :
    fraction a ((vertices V).get x) ((vertices V).get s) ((vertices V).get t) =
      indexedFraction a x s t := by
  simp only [fraction, MostafaFastGeodesics.lookup, index_vertexAt, indexedFraction]
  rfl

def indexedScores {n : ℕ} (a : Vector (Vector (Option (ℕ × ℕ)) n) n) :
    Vector ℚ n :=
  let indices := List.finRange n
  Vector.ofFn fun x => (indices.map fun s =>
    (indices.map fun t =>
      if s < t ∧ s ≠ x ∧ t ≠ x then indexedFraction a x s t else 0).sum).sum

private theorem sum_finRange {n : ℕ} (f : Fin n → ℚ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _)]
  congr 1
  ext i
  simp

theorem scoreVectorFrom_eq_indexed (a : T) :
    MostafaFastGeodesics.scoreVectorFrom a = indexedScores a := by
  apply Vector.ext
  intro x hx
  let i : I := ⟨x,hx⟩
  change (MostafaFastGeodesics.scoreVectorFrom a).get i = (indexedScores a).get i
  let e := vertexEquiv (V := V)
  simp only [MostafaFastGeodesics.scoreVectorFrom, indexedScores, Vector.get_ofFn,
    vertexAt_eq, MostafaGeometry.endpointPairs, Finset.sum_filter,
    sum_finRange]
  rw [← (e.prodCongr e).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  change (if (vertices V).get s < (vertices V).get t ∧
    (vertices V).get s ≠ (vertices V).get i ∧ (vertices V).get t ≠ (vertices V).get i
     then fraction a ((vertices V).get i) ((vertices V).get s) ((vertices V).get t) else 0) = _
  change (if e s < e t ∧ e s ≠ e i ∧ e t ≠ e i then _ else 0) = _
  have eLT (u v : I) : e u < e v ↔ u < v := vertex_strictMono.lt_iff_lt
  simp only [eLT, e.injective.ne_iff, fraction_eq_indexed]

private theorem cardinal_reindex (p : V × V → Prop) [DecidablePred p] :
    ({x ∈ (Finset.univ : Finset (V × V)) | p x}).card =
      ({x ∈ (Finset.univ : Finset (I × I)) |
        p ((vertexEquiv (V := V)).prodCongr (vertexEquiv (V := V)) x)}).card := by
  let e := (vertexEquiv (V := V)).prodCongr (vertexEquiv (V := V))
  symm
  apply Finset.card_bij' (fun x _ => e x) (fun x _ => e.symm x)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change p (e (e.symm x))
    rw [e.apply_symm_apply]
    exact (Finset.mem_filter.mp hx).2
  · intro x hx
    exact e.symm_apply_apply x
  · intro x hx
    exact e.apply_symm_apply x

theorem degree_eq_indexed (G : SimpleGraph V) [DecidableRel G.Adj] (j : I) :
    G.degree ((vertices V).get j) =
      ((MostafaSparseGeodesics.indexedPredecessors G).get j).length := by
  let e := vertexEquiv (V := V)
  rw [MostafaSparseGeodesics.indexedPredecessors_get, ← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  have hU : (List.finRange (Fintype.card V)).toFinset = Finset.univ := by
    ext x
    simp
  rw [List.toFinset_filter, hU]
  apply Finset.card_bij' (fun x _ => e.symm x) (fun x _ => e x)
  · intro x hx
    have h := (G.mem_neighborFinset _ _).mp hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    change G.Adj (e (e.symm x)) (e j)
    rwa [e.apply_symm_apply, adj_comm]
  · intro x hx
    exact (G.mem_neighborFinset _ _).mpr ((of_decide_eq_true (Finset.mem_filter.mp hx).2 : G.Adj (e x) (e j)).symm)
  · intro x hx
    exact e.apply_symm_apply x
  · intro x hx
    exact e.symm_apply_apply x

def countPairs {n : ℕ} (p : Fin n → Fin n → Bool) : ℕ :=
  let indices := List.finRange n
  ((indices.flatMap fun i => indices.map fun j => (i,j)).filter fun x => p x.1 x.2).length

private theorem countPairs_eq {n : ℕ} (p : Fin n → Fin n → Bool) :
    countPairs p = ({x ∈ (Finset.univ : Finset (Fin n × Fin n)) | p x.1 x.2}).card := by
  let xs := (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i,j)
  have hm (x : Fin n × Fin n) : x ∈ xs := by
    apply List.mem_flatMap.mpr
    exact ⟨x.1, List.mem_finRange _, List.mem_map.mpr ⟨x.2, List.mem_finRange _, rfl⟩⟩
  have hn : xs.Nodup := by
    change ((List.finRange n).flatMap (fun i => (List.finRange n).map fun j => (i,j))).Nodup
    rw [List.nodup_flatMap]
    refine ⟨fun _ _ => (List.nodup_finRange _).map (fun _ _ h => congrArg Prod.snd h), ?_⟩
    apply (List.nodup_finRange _).imp
    intro u v huv z hu hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, _, heq⟩ := List.mem_map.mp hv
    exact huv (congrArg Prod.fst heq).symm
  have hU : xs.toFinset = Finset.univ := by
    ext x
    simp [hm x]
  change (xs.filter (fun x => p x.1 x.2)).length = _
  rw [← List.toFinset_card_of_nodup (hn.filter _), List.toFinset_filter, hU]

def indexedComparison {n : ℕ} (d : Fin n → ℕ) (b : Vector ℚ n) (s t : Fin n) : ℚ :=
  ((d s : ℚ) - d t) * (b.get s - b.get t)

theorem concordant_eq_count {d : V → ℕ} (ds : I → ℕ) (b : Vector ℚ (Fintype.card V))
    (hd : ∀ j, d ((vertices V).get j) = ds j) :
    concordant d (fun x => b.get (MostafaFastGeodesics.vertexIndex x)) =
      countPairs (fun x y => decide (x < y ∧ 0 < indexedComparison ds b x y)) := by
  rw [concordant, pairs, Finset.filter_filter, cardinal_reindex, countPairs_eq]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  change ((vertices V).get x.1 < (vertices V).get x.2 ∧
    0 < ((d ((vertices V).get x.1) : ℚ) - d ((vertices V).get x.2)) *
      (b.get (MostafaFastGeodesics.vertexIndex ((vertices V).get x.1)) -
       b.get (MostafaFastGeodesics.vertexIndex ((vertices V).get x.2)))) ↔ _
  simp only [vertex_strictMono.lt_iff_lt, hd, index_vertexAt, indexedComparison]

theorem discordant_eq_count {d : V → ℕ} (ds : I → ℕ) (b : Vector ℚ (Fintype.card V))
    (hd : ∀ j, d ((vertices V).get j) = ds j) :
    discordant d (fun x => b.get (MostafaFastGeodesics.vertexIndex x)) =
      countPairs (fun x y => decide (x < y ∧ indexedComparison ds b x y < 0)) := by
  rw [discordant, pairs, Finset.filter_filter, cardinal_reindex, countPairs_eq]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  change ((vertices V).get x.1 < (vertices V).get x.2 ∧
    ((d ((vertices V).get x.1) : ℚ) - d ((vertices V).get x.2)) *
      (b.get (MostafaFastGeodesics.vertexIndex ((vertices V).get x.1)) -
       b.get (MostafaFastGeodesics.vertexIndex ((vertices V).get x.2))) < 0) ↔ _
  simp only [vertex_strictMono.lt_iff_lt, hd, index_vertexAt, indexedComparison]

end

def strictIndexedMargin {n : ℕ} (adj : Vector (List (Fin n)) n) (b : Vector ℚ n) : Prop :=
  let d := fun j => (adj.get j).length
  4 * countPairs (fun x y => decide (x < y ∧ indexedComparison d b x y < 0)) <
    (n - 6) * countPairs (fun x y => decide (x < y ∧ 0 < indexedComparison d b x y))

instance {n : ℕ} (adj : Vector (List (Fin n)) n) (b : Vector ℚ n) :
    Decidable (strictIndexedMargin adj b) := by
  unfold strictIndexedMargin
  infer_instance

theorem fastCheckCode_of_margin {k : ℕ} (c : Code k (k+1))
    (adj : Vector (List (Fin (Fintype.card c.Vertex))) (Fintype.card c.Vertex))
    (table : MostafaFastGeodesics.Table c.Vertex (Option (ℕ × ℕ)))
    (ha : letI := MostafaLeaf.codeOrder c; adj = MostafaSparseGeodesics.indexedPredecessors c.graph)
    (ht : MostafaSparseGeodesics.geodesicTableFrom adj = table)
    (b : Vector ℚ (Fintype.card c.Vertex))
    (hb : indexedScores table = b)
    (hc : letI := MostafaLeaf.codeOrder c
          let d := fun v => c.graph.degree v
          let s := fun v => b.get (MostafaFastGeodesics.vertexIndex v)
          4 * discordant d s < (Fintype.card c.Vertex - 6) * concordant d s) :
      MostafaLeaf.fastCheckCode c = true := by
  apply MostafaLeaf.fastCheckCode_of_staged c adj table ha ht
  unfold MostafaLeaf.checkWithTable
  split_ifs
  · let := MostafaLeaf.codeOrder c
    rw [scoreVectorFrom_eq_indexed, hb]
    dsimp only at hc ⊢
    simp only [decide_eq_true hc, Bool.or_true]
  · rfl

theorem fastCheckCode_of_indexedMargin {k : ℕ} (c : Code k (k+1))
    (adj : Vector (List (Fin (Fintype.card c.Vertex))) (Fintype.card c.Vertex))
    (table : MostafaFastGeodesics.Table c.Vertex (Option (ℕ × ℕ)))
    (ha : letI := MostafaLeaf.codeOrder c; adj = MostafaSparseGeodesics.indexedPredecessors c.graph)
    (ht : MostafaSparseGeodesics.geodesicTableFrom adj = table)
    (b : Vector ℚ (Fintype.card c.Vertex)) (hb : indexedScores table = b)
    (hc : strictIndexedMargin adj b) : MostafaLeaf.fastCheckCode c = true := by
  apply fastCheckCode_of_margin c adj table ha ht b hb
  let := MostafaLeaf.codeOrder c
  dsimp only
  have hd (j : Fin (Fintype.card c.Vertex)) :=
    degree_eq_indexed c.graph j |>.trans (congrArg (fun v => (v.get j).length) ha.symm)
  rw [concordant_eq_count _ b hd, discordant_eq_count _ b hd]
  exact hc

end MostafaIndexedMargin

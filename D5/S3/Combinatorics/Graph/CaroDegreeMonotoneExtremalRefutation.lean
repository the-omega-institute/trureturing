/- GID: D5/S3/Combinatorics/Graph/CaroDegreeMonotoneExtremalRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CaroDegreeMonotoneExtremalRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/CaroDegreeMonotoneExtremalRefutation.claim; result=D5/S3/Combinatorics/Graph/CaroDegreeMonotoneExtremalRefutation.result; claim=D5/S3/Combinatorics/Graph/CaroDegreeMonotoneExtremalRefutation.claim
   digest: A connected graph of order 49 exceeds the distinct-part benchmark by three edges. -/

/-
admission_basis: open-problem-resolution (#44035).
proof_shape: content. The live witnesses are the degree-rank bound on paths in the deleted-matching
construction and the exhaustive bounded recursion for the two benchmark scores.
Direct frozen dependencies: none. The proof uses pinned Mathlib.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Chain

/-! A counterexample to both proposed universal equalities for degree-monotone paths. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace D5.S3.Combinatorics.Graph.CaroDegreeMonotoneExtremalRefutation

open SimpleGraph

/-- The papers count the vertices of a simple path. Their inequalities use ambient degrees. -/
def HasDegreeMonotonePathBound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : ℕ) : Prop :=
  ∀ (u v : Fin n) (p : G.Walk u v), p.IsPath →
    ((p.support.IsChain fun a b => G.degree a ≤ G.degree b) ∨
      (p.support.IsChain fun a b => G.degree b ≤ G.degree a)) →
    p.support.length ≤ r

/-- Successive half-open intervals have sizes 3, 4, 5, 6, 7, 7, 8 and 9. -/
def part (v : Fin 49) : Fin 8 :=
  if v.val < 3 then 0
  else if v.val < 7 then 1
  else if v.val < 12 then 2
  else if v.val < 18 then 3
  else if v.val < 25 then 4
  else if v.val < 32 then 5
  else if v.val < 40 then 6
  else 7

/-- Endpoints use the starts 25, 32 and 40 for the parts A, B and C. -/
def deletedEdges : List (Fin 49 × Fin 49) :=
  [(25, 32), (26, 33), (27, 34),
   (28, 40), (29, 41), (30, 42), (31, 43),
   (35, 44), (36, 45), (37, 46), (38, 47), (39, 48)]

/-- Complete multipartite adjacency with the indicated matching removed. -/
def graph : SimpleGraph (Fin 49) where
  Adj u v := part u ≠ part v ∧ (u, v) ∉ deletedEdges ∧ (v, u) ∉ deletedEdges
  symm := ⟨fun {_ _} h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel graph.Adj := fun a b => by
  change Decidable (part a ≠ part b ∧ (a, b) ∉ deletedEdges ∧ (b, a) ∉ deletedEdges)
  infer_instance

private theorem degree_eq (v : Fin 49) : graph.degree v = 46 - (part v).val := by
  revert v
  decide +kernel

private theorem degrees_ne_of_adj {a b : Fin 49} (h : graph.Adj a b) :
    graph.degree a ≠ graph.degree b := by
  rw [degree_eq, degree_eq]
  intro he
  have ha := (part a).isLt
  have hb := (part b).isLt
  exact h.1 (Fin.ext (by omega))

private theorem graph_connected : graph.Connected := by
  apply (connected_iff_exists_forall_reachable (G := graph)).mpr
  refine ⟨0, fun v => ?_⟩
  have outside : ∀ w : Fin 49, part w ≠ 0 → graph.Adj 0 w := by decide +kernel
  have inside : ∀ w : Fin 49, part w = 0 → graph.Adj 3 w := by decide +kernel
  by_cases hv : part v = 0
  · exact (outside 3 (by decide)).reachable.trans (inside v hv).reachable
  · exact (outside v hv).reachable

private theorem graph_card_edges : graph.edgeFinset.card = 1024 := by
  have h := graph.sum_degrees_eq_twice_card_edges
  simp only [degree_eq] at h
  have sumDegrees : (∑ v : Fin 49, (46 - (part v).val)) = 2048 := by decide +kernel
  omega

private theorem graph_path_bound : HasDegreeMonotonePathBound graph 8 := by
  intro u v p _ hmono
  have hAdj := List.isChain_iff_getElem.mp p.isChain_adj_support
  have hnodup : (p.support.map part).Nodup := by
    rcases hmono with h | h
    · have hs : (p.support.map part).IsChain (· > ·) := by
        rw [List.isChain_map, List.isChain_iff_getElem]
        intro i hi
        have ht := lt_of_le_of_ne (List.isChain_iff_getElem.mp h i hi)
          (degrees_ne_of_adj (hAdj i hi))
        rw [degree_eq, degree_eq] at ht
        change (part p.support[i + 1]).val < (part p.support[i]).val
        omega
      exact hs.pairwise.imp (fun hgt => ne_of_gt hgt)
    · have hs : (p.support.map part).IsChain (· < ·) := by
        rw [List.isChain_map, List.isChain_iff_getElem]
        intro i hi
        have ht := lt_of_le_of_ne (List.isChain_iff_getElem.mp h i hi)
          (degrees_ne_of_adj (hAdj i hi)).symm
        rw [degree_eq, degree_eq] at ht
        change (part p.support[i]).val < (part p.support[i + 1]).val
        omega
      exact hs.pairwise.imp (fun hlt => ne_of_lt hlt)
  simpa using hnodup.length_le_card

/-- Increasing positive part sizes account for each unordered partition once. -/
def ValidParts (n r : ℕ) (sizes : List ℕ) : Prop :=
  sizes.length = r ∧ sizes.sum = n ∧ sizes.Pairwise (· < ·) ∧
    ∀ a ∈ sizes, 1 ≤ a

/-- Caro–Lauri–Zarb, Proposition 3.4: sum `aᵢ * aⱼ` over `i < j`. -/
def crossEdges : List ℕ → ℕ
  | [] => 0
  | a :: rest => a * rest.sum + crossEdges rest

/-- Caro–Tuza: subtract the within-part pairs from all vertex pairs. -/
def totalMinusWithin (n : ℕ) (sizes : List ℕ) : ℕ :=
  n.choose 2 - (sizes.map (fun a => a.choose 2)).sum

/-- All edge counts of graphs satisfying the path bound and the specified condition. -/
def graphEdgeCounts (n r : ℕ) (condition : SimpleGraph (Fin n) → Prop) : Set ℕ :=
  {m | ∃ (G : SimpleGraph (Fin n)) (d : DecidableRel G.Adj),
    letI := d
    condition G ∧ HasDegreeMonotonePathBound G r ∧ G.edgeFinset.card = m}

/-- The benchmark is the maximum of the chosen score over valid part sizes. -/
def distinctPartEdgeCounts (n r : ℕ) (score : List ℕ → ℕ) : Set ℕ :=
  {m | ∃ sizes, ValidParts n r sizes ∧ score sizes = m}

/-- Caro–Tuza §6(1), the universal equality between their `g` and `f`. -/
def caroTuzaClaim : Prop :=
  ∀ r n : ℕ, 2 ≤ r → (r + 1).choose 2 ≤ n → ∃ m,
    IsGreatest (graphEdgeCounts n r (fun _ => True)) m ∧
    IsGreatest (distinctPartEdgeCounts n r (totalMinusWithin n)) m

/-- Caro–Lauri–Zarb §5, the universal equality between their `f` and `g`. -/
def caroLauriZarbClaim : Prop :=
  ∀ k n : ℕ, 3 ≤ k → (k - 1) * (k + 2) / 2 ≤ n → ∃ m,
    IsGreatest (graphEdgeCounts n (k - 1) SimpleGraph.Connected) m ∧
    IsGreatest (distinctPartEdgeCounts n (k - 1) crossEdges) m

/-- The refutation of this disjunction refutes each published assertion. -/
def claim : Prop := caroTuzaClaim ∨ caroLauriZarbClaim

/-- If there are `count + 1` remaining parts, their first term is at most their average. -/
private def tuples : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, total => if total = 0 then [[]] else []
  | count + 1, lower, total =>
      ((List.range (total / (count + 1) + 1)).filter (fun a => decide (lower ≤ a))).flatMap
        fun a => (tuples count (a + 1) (total - a)).map (a :: ·)

private theorem length_mul_le_sum (xs : List ℕ) (a : ℕ) (h : ∀ x ∈ xs, a ≤ x) :
    xs.length * a ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul, List.sum_cons]
    omega

private theorem mem_tuples (count lower total : ℕ) (xs : List ℕ) :
    xs ∈ tuples count lower total ↔
      xs.length = count ∧ xs.sum = total ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, lower ≤ x := by
  induction count generalizing lower total xs with
  | zero => cases xs <;> simp [tuples, eq_comm]
  | succ count ih =>
    constructor
    · intro h
      simp only [tuples, List.mem_flatMap, List.mem_filter, List.mem_range,
        decide_eq_true_eq, List.mem_map] at h
      obtain ⟨a, ⟨haUpper, haLower⟩, rest, hr, rfl⟩ := h
      obtain ⟨hlen, hsum, hpair, hmin⟩ := (ih _ _ _).mp hr
      have haTotal : a ≤ total := (Nat.lt_succ_iff.mp haUpper).trans (Nat.div_le_self ..)
      refine ⟨by simp [hlen], by simp only [List.sum_cons]; omega, ?_, ?_⟩
      · exact List.pairwise_cons.mpr ⟨fun b hb => hmin b hb, hpair⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact haLower
        · exact haLower.trans ((Nat.le_succ a).trans (hmin b hb))
    · rintro ⟨hlen, hsum, hpair, hmin⟩
      cases xs with
      | nil => simp at hlen
      | cons a rest =>
        obtain ⟨haRest, hpairRest⟩ := List.pairwise_cons.mp hpair
        have haLower := hmin a (by simp)
        have hm := length_mul_le_sum (a :: rest) a (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact (haRest x hx).le)
        rw [hlen, hsum] at hm
        have haUpper : a ≤ total / (count + 1) :=
          (Nat.le_div_iff_mul_le (by omega)).2 (by simpa [Nat.mul_comm] using hm)
        have hrest : rest ∈ tuples count (a + 1) (total - a) := by
          apply (ih _ _ _).mpr
          simp only [List.length_cons, List.sum_cons] at hlen hsum
          exact ⟨by omega, by omega, hpairRest, haRest⟩
        simp only [tuples, List.mem_flatMap, List.mem_filter, List.mem_range,
          decide_eq_true_eq, List.mem_map]
        exact ⟨a, ⟨by omega, haLower⟩, rest, hrest, rfl⟩

private def benchmarkParts : List (List ℕ) := tuples 8 1 49

private def attainer : List ℕ := [2, 3, 4, 6, 7, 8, 9, 10]

private def squareSum (sizes : List ℕ) : ℕ := (sizes.map (fun a => a ^ 2)).sum

private theorem benchmark_values :
    benchmarkParts.toFinset.card = 89 ∧ attainer ∈ benchmarkParts ∧
      squareSum attainer = 359 ∧ totalMinusWithin 49 attainer = 1021 ∧
      crossEdges attainer = 1021 ∧
      benchmarkParts.all (fun sizes => decide (359 ≤ squareSum sizes ∧
        totalMinusWithin 49 sizes ≤ 1021 ∧ crossEdges sizes ≤ 1021)) = true := by
  decide +kernel

private theorem benchmark_maxima :
    IsGreatest (distinctPartEdgeCounts 49 8 (totalMinusWithin 49)) 1021 ∧
    IsGreatest (distinctPartEdgeCounts 49 8 crossEdges) 1021 := by
  obtain ⟨_, hatt, _, hnew, hold, hall⟩ := benchmark_values
  have attValid : ValidParts 49 8 attainer := (mem_tuples 8 1 49 attainer).mp hatt
  have bounds : ∀ sizes, ValidParts 49 8 sizes →
      totalMinusWithin 49 sizes ≤ 1021 ∧ crossEdges sizes ≤ 1021 := by
    intro sizes hsizes
    have hmem : sizes ∈ benchmarkParts := (mem_tuples 8 1 49 sizes).mpr hsizes
    exact (decide_eq_true_eq.mp (List.all_eq_true.mp hall sizes hmem)).2
  exact ⟨⟨⟨attainer, attValid, hnew⟩, fun _ ⟨sizes, hsizes, hscore⟩ =>
      hscore ▸ (bounds sizes hsizes).1⟩,
    ⟨⟨attainer, attValid, hold⟩, fun _ ⟨sizes, hsizes, hscore⟩ =>
      hscore ▸ (bounds sizes hsizes).2⟩⟩

/-- Both universal equalities fail at order 49 with maximum allowed path order eight. -/
theorem result : ¬ claim := by
  intro h
  rcases h with h | h
  · obtain ⟨m, hgraphs, hparts⟩ := h 8 49 (by decide) (by decide)
    have hGraph : 1024 ∈ graphEdgeCounts 49 8 (fun _ => True) :=
      ⟨graph, inferInstance, trivial, graph_path_bound, graph_card_edges⟩
    have hlow := hgraphs.2 hGraph
    have hhigh := benchmark_maxima.1.2 hparts.1
    omega
  · obtain ⟨m, hgraphs, hparts⟩ := h 9 49 (by decide) (by decide)
    have hGraph : 1024 ∈ graphEdgeCounts 49 8 SimpleGraph.Connected :=
      ⟨graph, inferInstance, graph_connected, graph_path_bound, graph_card_edges⟩
    have hlow := hgraphs.2 hGraph
    have hhigh := benchmark_maxima.2.2 hparts.1
    omega

end D5.S3.Combinatorics.Graph.CaroDegreeMonotoneExtremalRefutation

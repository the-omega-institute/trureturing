/- GID: D5/S3/Combinatorics/Graph/Conductance/LowerCertificate
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Conductance/LowerInterval.exists_goodLowerCut_of_order_ge_seven; instance=D5/S3/Combinatorics/Graph/Conductance/LowerCertificate.checkOrder_seven
   digest: A finite certificate gives a two-thirds cut for dense graphs below the rounding bound. -/

import D5.S3.Combinatorics.Graph.Conductance.LowerRounding
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

/-! A failed rounding threshold bounds the order of a dense graph. Enumerating sorted
degree profiles then finds a cut of conductance at most two thirds. -/

namespace ConductanceLower

private def chooseTwo (s : ℕ) : ℕ := s * (s - 1) / 2

/-- The four degree lists exclude the maximum-degree vertex. -/
private structure Groups where
  cliqueNeighbors : List ℕ
  cliqueNonneighbors : List ℕ
  outsideNeighbors : List ℕ
  outsideNonneighbors : List ℕ

private def degreeList (lo hi : ℕ) : List ℕ → Prop
  | [] => True
  | d :: ds => lo ≤ d ∧ d ≤ hi ∧ degreeList d hi ds

private def vertexCount (inside : Bool) : ℕ := if inside then 1 else 0

private def groupSum (g : Groups) : ℕ :=
  g.cliqueNeighbors.sum + g.cliqueNonneighbors.sum +
    g.outsideNeighbors.sum + g.outsideNonneighbors.sum

private structure Parameters (n k D m : ℕ) : Prop where
  order : 7 ≤ n
  clique : 1 ≤ k
  clique_le : k ≤ n
  degree_le : D < n
  density : 6 * n ≤ 2 * m + 14
  violation : 2 * m < 4 * D + 3 * (k - 1)
  clique_edges : chooseTwo k ≤ m

/-- The group sizes and degree bounds that a graph supplies. -/
private structure Valid (n k D m : ℕ) (inside : Bool) (g : Groups) : Prop where
  order : g.cliqueNeighbors.length + g.cliqueNonneighbors.length +
    g.outsideNeighbors.length + g.outsideNonneighbors.length + 1 = n
  clique : g.cliqueNeighbors.length + g.cliqueNonneighbors.length + vertexCount inside = k
  inside_neighbors : inside = true → g.cliqueNonneighbors = []
  degree : g.cliqueNeighbors.length + g.outsideNeighbors.length = D
  known_edges : chooseTwo k + D ≤ m + (if inside then k - 1 else 0)
  cliqueNeighbors : degreeList (max 2 (k - vertexCount inside)) D g.cliqueNeighbors
  cliqueNonneighbors : degreeList (max 2 (k - 1)) D g.cliqueNonneighbors
  outsideNeighbors : degreeList 2 D g.outsideNeighbors
  outsideNonneighbors : degreeList 2 D g.outsideNonneighbors
  total_degrees : D + groupSum g = 2 * m

private def cutVolume (D : ℕ) (g : Groups) (takeV : Bool) (i j p : ℕ) : ℕ :=
  (g.cliqueNeighbors.take i).sum + (g.cliqueNonneighbors.take j).sum +
    (g.outsideNeighbors.take p).sum + vertexCount takeV * D

private def cutEdges (takeV : Bool) (i j p : ℕ) : ℕ :=
  chooseTwo (i + j) + vertexCount takeV * (i + p)

private def HasCut (D m : ℕ) (g : Groups) : Prop :=
  ∃ (takeV : Bool) (i j p : ℕ),
    i ≤ g.cliqueNeighbors.length ∧ j ≤ g.cliqueNonneighbors.length ∧
    p ≤ g.outsideNeighbors.length ∧
    0 < cutVolume D g takeV i j p ∧ cutVolume D g takeV i j p ≤ m ∧
    cutVolume D g takeV i j p ≤ 6 * cutEdges takeV i j p

private theorem chooseTwo_twice (k : ℕ) : 2 * chooseTwo k = k * (k - 1) := by
  have h : k * (k - 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    have h₁ : (k - 1) % 2 = 0 ∨ k % 2 = 0 := by omega
    rcases h₁ with h | h <;> simp [h]
  unfold chooseTwo
  omega

private theorem order_le_eighteen {n k D m : ℕ} (h : Parameters n k D m) : n ≤ 18 := by
  have hc := h.clique
  have hd := h.degree_le
  have hden := h.density
  have hv := h.violation
  have he : k * (k - 1) ≤ 2 * m := by
    rw [← chooseTwo_twice]
    exact Nat.mul_le_mul_left _ h.clique_edges
  have hk : k ≤ 10 := by
    by_contra! hn
    have hmul := Nat.mul_le_mul_left k (show 10 ≤ k - 1 by omega)
    omega
  omega

/-- Enumerate sorted lists with the given length and a ceiling on their sum. -/
private def degreeLists (hi : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | count + 1, lo, budget =>
    (List.range' lo (min hi (budget / (count + 1)) + 1 - lo)).flatMap fun d =>
      (degreeLists hi count d (budget - d)).map (d :: ·)

private theorem degreeList_sum_lower {xs : List ℕ} {lo hi : ℕ}
    (h : degreeList lo hi xs) : xs.length * lo ≤ xs.sum := by
  induction xs generalizing lo with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨hl, _, ht⟩ := h
    have hm := Nat.mul_le_mul_left ds.length hl
    have hs := ih ht
    simp only [List.length_cons, List.sum_cons, Nat.add_mul]
    omega

private theorem degreeLists_complete {hi lo budget : ℕ} {xs : List ℕ}
    (h : degreeList lo hi xs) (hs : xs.sum ≤ budget) :
    xs ∈ degreeLists hi xs.length lo budget := by
  induction xs generalizing lo budget with
  | nil => simp [degreeLists]
  | cons d ds ih =>
    obtain ⟨hlo, hhi, ht⟩ := h
    have hmin := degreeList_sum_lower ht
    simp only [List.sum_cons] at hs
    have hcap : d ≤ budget / (ds.length + 1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      rw [Nat.mul_add, Nat.mul_comm d ds.length]
      omega
    simp only [List.length_cons, degreeLists, List.mem_flatMap, List.mem_map]
    refine ⟨d, ?_, ds, ih ht (by omega), rfl⟩
    simp only [List.mem_range'_1]
    omega

private theorem degreeList_sum_upper {xs : List ℕ} {lo hi : ℕ}
    (h : degreeList lo hi xs) : xs.sum ≤ xs.length * hi := by
  induction xs generalizing lo with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨_, hh, ht⟩ := h
    have hs := ih ht
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

private def minimumSum (shape : List (ℕ × ℕ)) : ℕ :=
  (shape.map fun (count, lo) => count * lo).sum

private def maximumSum (D : ℕ) (shape : List (ℕ × ℕ)) : ℕ :=
  (shape.map fun (count, _) => count * D).sum

/-- Enumerate consecutive groups at an exact combined sum. -/
private def groupLists (D : ℕ) : List (ℕ × ℕ) → ℕ → List (List (List ℕ))
  | [], budget => if budget = 0 then [[]] else []
  | (count, lo) :: rest, budget =>
    if budget < minimumSum ((count, lo) :: rest) ||
       maximumSum D ((count, lo) :: rest) < budget then []
    else
      (degreeLists D count lo (budget - minimumSum rest)).flatMap fun xs =>
        (groupLists D rest (budget - xs.sum)).map (xs :: ·)

private theorem groupLists_sum_bounds {D : ℕ} {shape : List (ℕ × ℕ)}
    {xss : List (List ℕ)}
    (h : List.Forall₂ (fun (xs : List ℕ) (spec : ℕ × ℕ) =>
      xs.length = spec.1 ∧ degreeList spec.2 D xs) xss shape) :
    minimumSum shape ≤ (xss.map List.sum).sum ∧
      (xss.map List.sum).sum ≤ maximumSum D shape := by
  induction h with
  | nil => simp [minimumSum, maximumSum]
  | @cons xs spec xss shape hx _ ih =>
    obtain ⟨hlen, hrange⟩ := hx
    have hlo := degreeList_sum_lower hrange
    have hhi := degreeList_sum_upper hrange
    rw [hlen] at hlo hhi
    simpa only [minimumSum, maximumSum, List.map_cons, List.sum_cons] using
      And.intro (Nat.add_le_add hlo ih.1) (Nat.add_le_add hhi ih.2)

private theorem groupLists_complete {D budget : ℕ} {shape : List (ℕ × ℕ)}
    {xss : List (List ℕ)}
    (h : List.Forall₂ (fun (xs : List ℕ) (spec : ℕ × ℕ) =>
      xs.length = spec.1 ∧ degreeList spec.2 D xs) xss shape)
    (hs : (xss.map List.sum).sum = budget) :
    xss ∈ groupLists D shape budget := by
  induction h generalizing budget with
  | nil => simp_all [groupLists]
  | @cons xs spec xss shape hx htail ih =>
    rcases spec with ⟨count, lo⟩
    obtain ⟨hlen, hrange⟩ := hx
    have hbounds := groupLists_sum_bounds (List.Forall₂.cons ⟨hlen, hrange⟩ htail)
    have hminTail := (groupLists_sum_bounds htail).1
    rw [hs] at hbounds
    have hg : ¬ ((budget < minimumSum ((count, lo) :: shape)) ||
        (maximumSum D ((count, lo) :: shape) < budget)) = true := by
      simp [hbounds.1, hbounds.2]
    rw [groupLists, ite_eq_right hg]
    simp only [List.mem_flatMap, List.mem_map, List.map_cons, List.sum_cons] at hs ⊢
    refine ⟨xs, ?_, xss, ?_, rfl⟩
    · change xs.length = count at hlen
      rw [← hlen]
      exact degreeLists_complete hrange (by omega)
    · exact ih (by omega)

private def groupShape (n k D : ℕ) (inside : Bool) (a : ℕ) : List (ℕ × ℕ) :=
  let b := k - vertexCount inside - a
  let p := D - a
  [(a, max 2 (k - vertexCount inside)), (b, max 2 (k - 1)),
   (p, 2), (n - 1 - a - b - p, 2)]

private def checkCut (D m : ℕ) (g : Groups) : Bool :=
  [false, true].any fun takeV =>
    (List.range (g.cliqueNeighbors.length + 1)).any fun i =>
      (List.range (g.cliqueNonneighbors.length + 1)).any fun j =>
        (List.range (g.outsideNeighbors.length + 1)).any fun p =>
          let vol := cutVolume D g takeV i j p
          0 < vol && vol ≤ m && vol ≤ 6 * cutEdges takeV i j p

private theorem hasCut_of_checkCut {D m : ℕ} {g : Groups} (h : checkCut D m g = true) :
    HasCut D m g := by
  simp only [checkCut, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨takeV, _, i, hi, j, hj, p, hp, ⟨hpos, hvol⟩, he⟩ := h
  exact ⟨takeV, i, j, p, by omega, by omega, by omega, hpos, hvol, he⟩

private def parameterList (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (n + 1)).flatMap fun k =>
    (List.range n).flatMap fun D =>
      (List.range' (3 * n - 7) (n + 7)).filterMap fun m =>
        if 0 < k && 2 * m < 4 * D + 3 * (k - 1) && chooseTwo k ≤ m &&
          2 * m ≤ n * D then some (k, D, m) else none

private def groupChoices (n k D m : ℕ) (inside : Bool) : List ℕ :=
  (List.range (k + 1)).filter fun a =>
    a + vertexCount inside ≤ k && a ≤ D &&
    k - vertexCount inside + (D - a) + 1 ≤ n &&
    (!inside || a + 1 == k) &&
    chooseTwo k + D ≤ m + (if inside then k - 1 else 0)

private def groupVectors (n k D m : ℕ) (inside : Bool) (a : ℕ) :=
  groupLists D (groupShape n k D inside a) (2 * m - D)

private def checkBlock (n k D m : ℕ) : Bool :=
  [false, true].all fun inside =>
    (groupChoices n k D m inside).all fun a =>
      (groupVectors n k D m inside a).all fun
        | [as, bs, ps, qs] => checkCut D m ⟨as, bs, ps, qs⟩
        | _ => false

private def checkOrder (n : ℕ) : Bool :=
  (parameterList n).all fun (k, D, m) => checkBlock n k D m

private theorem parameterList_complete {n k D m : ℕ} {inside : Bool} {g : Groups}
    (h : Parameters n k D m) (hg : Valid n k D m inside g) :
    (k, D, m) ∈ parameterList n := by
  have h₁ := degreeList_sum_upper hg.cliqueNeighbors
  have h₂ := degreeList_sum_upper hg.cliqueNonneighbors
  have h₃ := degreeList_sum_upper hg.outsideNeighbors
  have h₄ := degreeList_sum_upper hg.outsideNonneighbors
  have hsum := hg.total_degrees
  have ho := hg.order
  have hmul := congrArg (· * D) ho
  simp only [Nat.add_mul, Nat.one_mul] at hmul
  have hmax : 2 * m ≤ n * D := by
    unfold groupSum at hsum
    omega
  have hd := h.density
  have hv := h.violation
  have hD := h.degree_le
  have hk := h.clique_le
  simp only [parameterList, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨k, by omega, D, hD, m, ?_, ?_⟩
  · rw [List.mem_range'_1]
    omega
  · simp [show 0 < k by exact h.clique, hv, h.clique_edges, hmax]

private theorem groupChoices_complete {n k D m : ℕ} {inside : Bool} {g : Groups}
    (hg : Valid n k D m inside g) :
    g.cliqueNeighbors.length ∈ groupChoices n k D m inside := by
  have ho := hg.order
  have hk := hg.clique
  have hd := hg.degree
  have he := hg.known_edges
  have hi := hg.inside_neighbors
  cases inside with
  | false =>
    simp [groupChoices, vertexCount] at hk he ⊢
    omega
  | true =>
    have hb : g.cliqueNonneighbors.length = 0 := by rw [hi rfl]; rfl
    simp [vertexCount] at hk he
    have ha : g.cliqueNeighbors.length + 1 = k := by omega
    have hasub : k - 1 = g.cliqueNeighbors.length := by omega
    simp only [groupChoices, List.mem_filter, List.mem_range, vertexCount, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_true, Bool.false_or, beq_iff_eq, ↓reduceIte]
    rw [hasub]
    omega

private theorem groupVectors_complete {n k D m : ℕ} {inside : Bool} {g : Groups}
    (hg : Valid n k D m inside g) :
    [g.cliqueNeighbors, g.cliqueNonneighbors, g.outsideNeighbors, g.outsideNonneighbors] ∈
      groupVectors n k D m inside g.cliqueNeighbors.length := by
  have ho := hg.order
  have hk := hg.clique
  have hd := hg.degree
  have hb : k - vertexCount inside - g.cliqueNeighbors.length = g.cliqueNonneighbors.length := by
    omega
  have hp : D - g.cliqueNeighbors.length = g.outsideNeighbors.length := by omega
  have hq : n - 1 - g.cliqueNeighbors.length - g.cliqueNonneighbors.length -
      g.outsideNeighbors.length = g.outsideNonneighbors.length := by omega
  unfold groupVectors groupShape
  dsimp only
  rw [hb, hp, hq]
  apply groupLists_complete
  · exact .cons ⟨rfl, hg.cliqueNeighbors⟩ (.cons ⟨rfl, hg.cliqueNonneighbors⟩
      (.cons ⟨rfl, hg.outsideNeighbors⟩ (.cons ⟨rfl, hg.outsideNonneighbors⟩ .nil)))
  · have hs := hg.total_degrees
    simp only [groupSum] at hs
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private theorem hasCut_of_checkOrder {n k D m : ℕ} {inside : Bool} {g : Groups}
    (h : Parameters n k D m) (hg : Valid n k D m inside g) (hc : checkOrder n = true) :
    HasCut D m g := by
  have hb : checkBlock n k D m = true :=
    List.all_eq_true.mp hc _ (parameterList_complete h hg)
  have hi : inside ∈ [false, true] := by cases inside <;> simp
  have ha := List.all_eq_true.mp hb inside hi
  have hs := List.all_eq_true.mp ha _ (groupChoices_complete hg)
  have hcut : checkCut D m ⟨g.cliqueNeighbors, g.cliqueNonneighbors,
      g.outsideNeighbors, g.outsideNonneighbors⟩ = true :=
    List.all_eq_true.mp hs _ (groupVectors_complete hg)
  cases g
  exact hasCut_of_checkCut hcut

set_option maxHeartbeats 0 in
-- Kernel reduction checks the admissible degree profiles at order seven.
set_option maxRecDepth 8192 in
private theorem checkOrder_seven : checkOrder 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Kernel reduction checks the remaining admissible degree profiles through order eighteen.
set_option maxRecDepth 8192 in
/-- Each order is reduced separately by the kernel. -/
private theorem checkOrder_eq_true (n : ℕ) (h₇ : 7 ≤ n) (h₁₈ : n ≤ 18) :
    checkOrder n = true := by
  interval_cases n
  · exact checkOrder_seven
  all_goals decide +kernel

/-- Every admissible profile in the rounding-violation branch has a positive-volume
prefix cut. The order is unrestricted above because the hypotheses force it to be at
most eighteen. -/
private theorem exists_prefix_cut {n k D m : ℕ} {inside : Bool} {g : Groups}
    (h : Parameters n k D m) (hg : Valid n k D m inside g) : HasCut D m g :=
  hasCut_of_checkOrder h hg (checkOrder_eq_true n h.order (order_le_eighteen h))

open Finset
open scoped BigOperators Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem chooseTwo_eq_choose (k : ℕ) : chooseTwo k = k.choose 2 :=
  (Nat.choose_two_right k).symm

omit [Fintype V] [DecidableEq V] in
private theorem internal_clique {C : Finset V} (hC : G.IsClique (C : Set V)) :
    ConductanceUpper.internal G C = chooseTwo C.card := by
  classical
  delta ConductanceUpper.internal
  have heq := SimpleGraph.induce_eq_top.mpr hC
  have he : (G.induce (C : Set V)).edgeFinset = (⊤ : SimpleGraph (C : Set V)).edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, heq]
  rw [he, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  exact congrArg (·.choose 2) (Fintype.card_coe C) |>.trans (chooseTwo_eq_choose _).symm

omit [DecidableEq V] in
private theorem clique_and_star_edges {C T S : Finset V} {v : V}
    (hC : G.IsClique (C : Set V)) (hvC : v ∉ C) (hCS : C ⊆ S)
    (hTS : T ⊆ S) (hT : T ⊆ G.neighborFinset v) (hvS : T.Nonempty → v ∈ S) :
    chooseTwo C.card + T.card ≤ ConductanceUpper.internal G S := by
  classical
  let cliqueEdges := G.edgeFinset.filter fun e => e.toFinset ⊆ C
  let starEdges := T.map ⟨fun w => s(v,w), fun _ _ h => Sym2.congr_right.mp h⟩
  have hc : cliqueEdges.card = chooseTwo C.card :=
    (G.card_filter_edgeFinset_toFinset_subset C).trans (internal_clique G hC)
  have hdis : Disjoint cliqueEdges starEdges := by
    apply Finset.disjoint_left.mpr
    intro e he hs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hs
    exact hvC ((Finset.mem_filter.mp he).2 (by change v ∈ s(v,w).toFinset; simp))
  have hsub : cliqueEdges ∪ starEdges ⊆ G.edgeFinset.filter fun e => e.toFinset ⊆ S := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨hg, hends⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hg, hends.trans hCS⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_filter.mpr ⟨by change s(v,w) ∈ G.edgeFinset; simpa using hT hw,
        by
          change s(v,w).toFinset ⊆ S
          intro x hx
          rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact hvS ⟨w, hw⟩
          · exact hTS hw⟩
  have h := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hdis, hc, Finset.card_map,
    G.card_filter_edgeFinset_toFinset_subset S] at h

omit [DecidableEq V] in
section

private noncomputable def sortedVertices (S : Finset V) : List V :=
  S.toList.mergeSort fun a b => decide (G.degree a ≤ G.degree b)

private theorem sortedVertices_perm (S : Finset V) :
    (sortedVertices G S).Perm S.toList :=
  List.mergeSort_perm _ _

private theorem sortedVertices_length (S : Finset V) :
    (sortedVertices G S).length = S.card := by
  rw [(sortedVertices_perm G S).length_eq, Finset.length_toList]

private theorem sortedVertices_mem {S : Finset V} {v : V} :
    v ∈ sortedVertices G S ↔ v ∈ S :=
  (sortedVertices_perm G S).mem_iff.trans Finset.mem_toList

private theorem degreeList_of_pairwise {lo D : ℕ} {xs : List ℕ}
    (hs : xs.Pairwise (· ≤ ·)) (hlo : ∀ d ∈ xs, lo ≤ d) (hD : ∀ d ∈ xs, d ≤ D) :
    degreeList lo D xs := by
  induction xs generalizing lo with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hds⟩ := List.pairwise_cons.mp hs
    exact ⟨hlo d (by simp), hD d (by simp), ih hds hd (fun e he => hD e (by simp [he]))⟩

private theorem sortedVertices_degreeList {S : Finset V} {lo D : ℕ}
    (hlo : ∀ w ∈ S, lo ≤ G.degree w) (hD : ∀ w ∈ S, G.degree w ≤ D) :
    degreeList lo D ((sortedVertices G S).map (fun w => G.degree w)) := by
  apply degreeList_of_pairwise
  · rw [List.pairwise_map]
    let leDegree (a b : V) := decide (G.degree a ≤ G.degree b)
    have htrans (a b c : V) (hab : leDegree a b) (hbc : leDegree b c) : leDegree a c :=
      decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    have htotal (a b : V) : leDegree a b || leDegree b a := by
      simpa [leDegree] using le_total (G.degree a) (G.degree b)
    have hsorted := List.pairwise_mergeSort (le := leDegree) htrans htotal S.toList
    exact hsorted.imp (fun h => of_decide_eq_true h)
  · intro d hd
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
    exact hlo w ((sortedVertices_mem G).mp hw)
  · intro d hd
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
    exact hD w ((sortedVertices_mem G).mp hw)

end

private noncomputable def vertexPrefix (S : Finset V) (i : ℕ) : Finset V :=
  ((sortedVertices G S).take i).toFinset

private theorem prefix_subset (S : Finset V) (i : ℕ) : vertexPrefix G S i ⊆ S := by
  intro w hw
  exact (sortedVertices_mem G).mp (List.mem_of_mem_take (List.mem_toFinset.mp hw))

omit [DecidableEq V] in
private theorem prefix_nodup (S : Finset V) (i : ℕ) :
    ((sortedVertices G S).take i).Nodup :=
  ((sortedVertices_perm G S).nodup_iff.mpr S.nodup_toList).sublist (List.take_sublist _ _)

private theorem prefix_card {S : Finset V} {i : ℕ} (hi : i ≤ S.card) :
    (vertexPrefix G S i).card = i := by
  rw [vertexPrefix, List.toFinset_card_of_nodup (prefix_nodup G S i), List.length_take,
    sortedVertices_length, min_eq_left hi]

private theorem volume_prefix (S : Finset V) (i : ℕ) :
    ConductanceUpper.volume G (vertexPrefix G S i) =
      (((sortedVertices G S).map (fun w => G.degree w)).take i).sum := by
  unfold ConductanceUpper.volume vertexPrefix
  rw [← List.map_take]
  change (∑ x ∈ (((sortedVertices G S).take i : List V) : Multiset V).toFinset, G.degree x) = _
  have hn : (((sortedVertices G S).take i : List V) : Multiset V).Nodup :=
    Multiset.coe_nodup.mpr (prefix_nodup G S i)
  rw [← Multiset.toFinset_eq hn]
  rfl

omit [DecidableEq V] in
private theorem clique_degree_lower {C : Finset V} (hC : G.IsClique (C : Set V))
    {w : V} (hw : w ∈ C) : C.card - 1 ≤ G.degree w := by
  classical
  have hsub : C.erase w ⊆ G.neighborFinset w := by
    intro x hx
    exact (G.mem_neighborFinset _ _).mpr
      (hC hw (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm)
  simpa only [Finset.card_erase_of_mem hw, SimpleGraph.card_neighborFinset_eq_degree] using
    Finset.card_le_card hsub

omit [DecidableEq V] in
private theorem clique_neighbor_degree_lower {C : Finset V} (hC : G.IsClique (C : Set V))
    {v w : V} (hv : v ∉ C) (hw : w ∈ C) (ha : G.Adj v w) : C.card ≤ G.degree w := by
  classical
  have hsub : insert v (C.erase w) ⊆ G.neighborFinset w := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (G.mem_neighborFinset _ _).mpr ha.symm
    · exact (G.mem_neighborFinset _ _).mpr
        (hC hw (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm)
  have h := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun hx => hv (Finset.mem_of_mem_erase hx)),
    Finset.card_erase_of_mem hw, SimpleGraph.card_neighborFinset_eq_degree] at h
  have := Finset.card_pos.mpr ⟨w, hw⟩
  omega

/-- The finite certificate applied to a clique and a maximum-degree vertex. -/
theorem graph_cut_of_rounding_violation
    (v : V) (hv : ∀ w, G.degree w ≤ G.degree v)
    (C : Finset V) (hC : G.IsClique (C : Set V)) (hc : C.Nonempty)
    (hn : 7 ≤ Fintype.card V)
    (hd : ∀ w, 2 ≤ G.degree w)
    (hden : 6 * Fintype.card V ≤ 2 * G.edgeFinset.card + 14)
    (hvio : 2 * G.edgeFinset.card < 4 * G.degree v + 3 * (C.card - 1)) :
    ∃ S : Finset V, GoodLowerCut G S := by
  classical
  let D := G.degree v
  let m := G.edgeFinset.card
  let inside := decide (v ∈ C)
  let A := (C.erase v).filter (G.Adj v)
  let B := (C.erase v).filter (fun w => ¬ G.Adj v w)
  let P := (Cᶜ.erase v).filter (G.Adj v)
  let Q := (Cᶜ.erase v).filter (fun w => ¬ G.Adj v w)
  have hAB : A ∪ B = C.erase v := by
    ext w
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    tauto
  have hPQ : P ∪ Q = Cᶜ.erase v := by
    ext w
    simp only [P, Q, Finset.mem_union, Finset.mem_filter]
    tauto
  have hab : Disjoint A B := by
    rw [Finset.disjoint_left]
    simp [A, B]
    tauto
  have hpq : Disjoint P Q := by
    rw [Finset.disjoint_left]
    simp [P, Q]
    tauto
  have hap : Disjoint A P := by
    rw [Finset.disjoint_left]
    simp [A, P]
    tauto
  have hcl : Disjoint (C.erase v) (Cᶜ.erase v) := by
    rw [Finset.disjoint_left]
    simp
    tauto
  have hN : A ∪ P = G.neighborFinset v := by
    ext w
    simp only [A, P, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_compl,
      SimpleGraph.mem_neighborFinset]
    by_cases he : w = v
    · subst w
      simp
    · simp [he, ← or_and_right, em]
  have hD : A.card + P.card = D := by
    rw [← Finset.card_union_of_disjoint hap, hN, SimpleGraph.card_neighborFinset_eq_degree]
  have hpow : C.erase v ∪ Cᶜ.erase v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, and_true]
    tauto
  have hcardAB : A.card + B.card = (C.erase v).card := by
    rw [← Finset.card_union_of_disjoint hab, hAB]
  have hcardPQ : P.card + Q.card = (Cᶜ.erase v).card := by
    rw [← Finset.card_union_of_disjoint hpq, hPQ]
  have htotal : A.card + B.card + P.card + Q.card + 1 = Fintype.card V := by
    have htt := Finset.card_union_of_disjoint hcl
    rw [hpow, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      ← hcardAB, ← hcardPQ] at htt
    omega
  have hclCard : A.card + B.card + vertexCount inside = C.card := by
    rw [hcardAB]
    by_cases h : v ∈ C
    · have := Finset.card_pos.mpr ⟨v, h⟩
      simp [inside, vertexCount, h, Finset.card_erase_of_mem h]
      omega
    · simp [inside, vertexCount, h]
  have hknown : chooseTwo C.card + D ≤ m + (if inside then C.card - 1 else 0) := by
    have hh := clique_and_star_edges G (hC.subset (show (↑(C.erase v) : Set V) ⊆ ↑C from
      Finset.erase_subset _ _)) (Finset.notMem_erase v C)
      (Finset.subset_univ _) (Finset.subset_univ _) (Subset.rfl : G.neighborFinset v ⊆ _)
      (fun _ => Finset.mem_univ v)
    have huniv : ConductanceUpper.internal G Finset.univ ≤ m := by
      delta ConductanceUpper.internal
      rw [← G.card_filter_edgeFinset_toFinset_subset]
      exact Finset.card_filter_le _ _
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hh
    by_cases h : v ∈ C
    · have hpos := Finset.card_pos.mpr ⟨v, h⟩
      rw [Finset.card_erase_of_mem h, chooseTwo_eq_choose] at hh
      rw [chooseTwo_eq_choose]
      have hp : C.card = (C.card - 1) + 1 := by omega
      conv_lhs => rw [hp, Nat.choose_succ_succ, Nat.choose_one_right]
      simp [inside, h]
      dsimp [D]
      omega
    · rw [Finset.erase_eq_of_notMem h] at hh
      simpa [inside, h, D] using hh.trans huniv
  let degrees (S : Finset V) := (sortedVertices G S).map (fun w => G.degree w)
  have hlen (S : Finset V) : (degrees S).length = S.card := by
    simp [degrees, sortedVertices_length]
  have hsum (S : Finset V) : (degrees S).sum = ConductanceUpper.volume G S := by
    have hpre : vertexPrefix G S S.card = S := by
      apply Finset.eq_of_subset_of_card_le (prefix_subset G S S.card)
      rw [prefix_card G le_rfl]
    have hh := volume_prefix G S S.card
    rw [hpre] at hh
    change ConductanceUpper.volume G S = ((degrees S).take S.card).sum at hh
    rw [← hlen S, List.take_length] at hh
    exact hh.symm
  let g : Groups := ⟨degrees A, degrees B, degrees P, degrees Q⟩
  have hparams : Parameters (Fintype.card V) C.card D m :=
    ⟨hn, Finset.card_pos.mpr hc, Finset.card_le_univ C, G.degree_lt_card_verts v, hden, hvio,
      (internal_clique G hC).ge.trans (by
        delta ConductanceUpper.internal
        rw [← G.card_filter_edgeFinset_toFinset_subset]
        exact Finset.card_filter_le _ _)⟩
  have hg : Valid (Fintype.card V) C.card D m inside g := by
    constructor
    · simpa [g, hlen] using htotal
    · simpa [g, hlen] using hclCard
    · intro h
      have hvC : v ∈ C := of_decide_eq_true h
      have hb : B = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        have hw' := Finset.mem_filter.mp hw
        exact hw'.2 (hC hvC (Finset.mem_of_mem_erase hw'.1) (Finset.ne_of_mem_erase hw'.1).symm)
      apply List.length_eq_zero_iff.mp
      simp [g, hlen, hb]
    · simpa [g, hlen] using hD
    · exact hknown
    · apply sortedVertices_degreeList G _ (fun w _ => hv w)
      intro w hw
      obtain ⟨hwC, ha⟩ := Finset.mem_filter.mp hw
      refine max_le (hd w) ?_
      by_cases h : v ∈ C
      · simpa [inside, vertexCount, h] using clique_degree_lower G hC (Finset.mem_of_mem_erase hwC)
      · simpa [inside, vertexCount, h] using
          clique_neighbor_degree_lower G hC h (Finset.mem_of_mem_erase hwC) ha
    · apply sortedVertices_degreeList G _ (fun w _ => hv w)
      intro w hw
      exact max_le (hd w)
        (clique_degree_lower G hC (Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1))
    · exact sortedVertices_degreeList G (fun w _ => hd w) (fun w _ => hv w)
    · exact sortedVertices_degreeList G (fun w _ => hd w) (fun w _ => hv w)
    · simp only [groupSum, g, hsum, ConductanceUpper.volume]
      rw [add_assoc (∑ x ∈ A, G.degree x + ∑ x ∈ B, G.degree x),
        ← Finset.sum_union hab, ← Finset.sum_union hpq, hAB, hPQ,
        ← Finset.sum_union hcl, hpow,
        ← Finset.sum_insert (f := fun w => G.degree w) (Finset.notMem_erase v Finset.univ),
        Finset.insert_erase (Finset.mem_univ v)]
      exact G.sum_degrees_eq_twice_card_edges
  obtain ⟨takeV, i, j, p, hi, hj, hp, hpos, hvol, hcut⟩ := exists_prefix_cut hparams hg
  let X := vertexPrefix G A i
  let Y := vertexPrefix G B j
  let Z := vertexPrefix G P p
  let T := X ∪ Y ∪ Z
  let S := if takeV then insert v T else T
  have hx := prefix_subset G A i
  have hy := prefix_subset G B j
  have hz := prefix_subset G P p
  have hxy : Disjoint X Y := hab.mono hx hy
  have hxyz : Disjoint (X ∪ Y) Z := hcl.mono
    ((Finset.union_subset_union hx hy).trans (by rw [hAB])) (hz.trans (Finset.filter_subset _ _))
  have hvT : v ∉ T := by
    simp [T, show v ∉ X from fun h => by simpa [A] using hx h,
      show v ∉ Y from fun h => by simpa [B] using hy h,
      show v ∉ Z from fun h => by simpa [P] using hz h]
  have hxcard : X.card = i := prefix_card G (by simpa [g, hlen] using hi)
  have hycard : Y.card = j := prefix_card G (by simpa [g, hlen] using hj)
  have hzcard : Z.card = p := prefix_card G (by simpa [g, hlen] using hp)
  have hvolT : ConductanceUpper.volume G T =
      ((degrees A).take i).sum + ((degrees B).take j).sum + ((degrees P).take p).sum := by
    unfold T ConductanceUpper.volume
    rw [Finset.sum_union hxyz, Finset.sum_union hxy]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (volume_prefix G A i) (volume_prefix G B j))
      (volume_prefix G P p)
  have hVol : ConductanceUpper.volume G S = cutVolume D g takeV i j p := by
    cases takeV
    · simpa [S, cutVolume, vertexCount, g] using hvolT
    · have h := Finset.sum_insert (f := fun w => G.degree w) hvT
      change ConductanceUpper.volume G (insert v T) =
        G.degree v + ConductanceUpper.volume G T at h
      simp [S, cutVolume, vertexCount, g, D, h, hvolT, Nat.add_comm]
  have hXY : G.IsClique (↑(X ∪ Y) : Set V) := hC.subset <| show X ∪ Y ⊆ C from
    (Finset.union_subset_union hx hy).trans (hAB ▸ Finset.erase_subset _ _)
  have hSsub : T ⊆ S := by cases takeV <;> simp [S, Finset.subset_insert]
  have hXYsub : X ∪ Y ⊆ S := (Finset.subset_union_left).trans hSsub
  have hcountXY : (X ∪ Y).card = i + j := by rw [Finset.card_union_of_disjoint hxy, hxcard, hycard]
  have hEdges : cutEdges takeV i j p ≤ ConductanceUpper.internal G S := by
    have hvXY : v ∉ X ∪ Y := fun h => hvT (Finset.mem_union_left _ h)
    cases takeV
    · have h := clique_and_star_edges G hXY hvXY hXYsub (T := ∅)
        (Finset.empty_subset _) (Finset.empty_subset _) (by simp)
      simpa [cutEdges, vertexCount, hcountXY] using h
    · have hXZsub : X ∪ Z ⊆ S := (Finset.union_subset
        ((Finset.subset_union_left.trans Finset.subset_union_left) : X ⊆ T)
        Finset.subset_union_right).trans hSsub
      have hXZneighbors : X ∪ Z ⊆ G.neighborFinset v :=
        (Finset.union_subset_union hx hz).trans (by rw [hN])
      have h := clique_and_star_edges G hXY hvXY hXYsub hXZsub hXZneighbors (by simp [S])
      have hxz : Disjoint X Z := hap.mono hx hz
      rw [Finset.card_union_of_disjoint hxz, hxcard, hzcard, hcountXY] at h
      simpa [cutEdges, vertexCount] using h
  rw [← hVol] at hpos hvol hcut
  have htots : ConductanceUpper.volume G S + ConductanceUpper.volume G Sᶜ = 2 * m :=
    (Finset.sum_add_sum_compl S fun w => G.degree w).trans G.sum_degrees_eq_twice_card_edges
  have hvolCompl : 0 < ConductanceUpper.volume G Sᶜ := by omega
  have hnonempty (U : Finset V) (hU : 0 < ConductanceUpper.volume G U) : U.Nonempty := by
    by_contra! hn
    simp [hn, ConductanceUpper.volume] at hU
  refine ⟨S, ?_⟩
  unfold GoodLowerCut
  refine ⟨hnonempty _ hpos, hnonempty _ hvolCompl, ?_⟩
  rw [min_eq_left (by omega : ConductanceUpper.volume G S ≤ ConductanceUpper.volume G Sᶜ)]
  have hi := ConductanceUpper.volume_eq_twice_internal_add_crossing G S
  omega

end ConductanceLower

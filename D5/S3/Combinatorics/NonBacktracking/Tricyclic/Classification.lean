/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/Classification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Perm]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.exists_coreLabel; instance=D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.classified_edge_equiv
   digest: The tricyclic table covers the finite connected core encodings. -/

import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Core
import Mathlib.Data.Fintype.Perm

/-! With at most four branch vertices, a core is an edge multiset of size at most six.
The finite classification enumerates multiset representatives by nondecreasing endpoint codes,
including repeated codes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

/-- All unordered endpoint pairs on four labeled vertices, including loops. -/
def codedEndpoints (i : Fin 10) : Fin 4 × Fin 4 :=
  (![ (0, 0), (0, 1), (0, 2), (0, 3), (1, 1),
      (1, 2), (1, 3), (2, 2), (2, 3), (3, 3) ] : Fin 10 → Fin 4 × Fin 4) i

def relabelEdge (σ : Equiv.Perm (Fin 4)) (e : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  (min (σ e.1) (σ e.2), max (σ e.1) (σ e.2))

/-- With vertices labeled from zero through `v`, the support is connected exactly
when every nonempty proper cut contains a crossing edge. Each loop contributes twice
to the incidence count. The masks enumerate these cuts. -/
def coreConditions (v : Fin 4) (edges : List (Fin 4 × Fin 4)) : Bool :=
  edges.all (fun e => e.1 ≤ v && e.2 ≤ v) &&
    (List.range (v.val + 1)).all (fun k =>
      3 ≤ (edges.filter (fun e => e.1.val = k)).length +
        (edges.filter (fun e => e.2.val = k)).length) &&
    (List.range' 1 (2 ^ (v.val + 1) - 2)).all (fun mask =>
      edges.any (fun e => mask.testBit e.1.val != mask.testBit e.2.val))

private def candidates : ℕ → Fin 10 → List (List (Fin 10))
  | 0, _ => [[]]
  | n + 1, lower => (List.finRange 10).flatMap fun i =>
      if lower ≤ i then (candidates n i).map (i :: ·) else []

private theorem mem_candidates (l : List (Fin 10)) (lower : Fin 10)
    (hmin : ∀ i ∈ l, lower ≤ i) (hs : l.Pairwise (· ≤ ·)) :
    l ∈ candidates l.length lower := by
  induction l generalizing lower with
  | nil => simp [candidates]
  | cons i tail ih =>
    rw [List.pairwise_cons] at hs
    simp only [List.length_cons, candidates, List.mem_flatMap]
    refine ⟨i, by simp, ?_⟩
    simp only [hmin i (by simp), ite_true]
    exact List.mem_map.mpr ⟨tail, ih i hs.1 hs.2, rfl⟩

private def covered (edges : List (Fin 4 × Fin 4)) : Prop :=
  ∃ c : Core, ∃ σ : Equiv.Perm (Fin 4),
    ((endpoints c).toList.map (relabelEdge σ)).Perm edges

private instance (edges : List (Fin 4 × Fin 4)) : Decidable (covered edges) := by
  unfold covered
  infer_instance

private def checkCandidates (v : Fin 4) (first : Fin 10) : Bool :=
  (candidates (v.val + 2) first).all fun tail =>
    let edges := (first :: tail).map codedEndpoints
    if coreConditions v edges then decide (covered edges) else true

set_option maxRecDepth 20000 in
private theorem candidates_checked (v : Fin 4) (first : Fin 10) :
    checkCandidates v first = true := by
  fin_cases v <;> fin_cases first <;> decide +kernel

/-- All connected core encodings of excess two and minimum degree three occur
in the table, up to relabeling vertices and permuting the unoriented edges.
The endpoint codes are nondecreasing and can repeat. -/
theorem classified (v : Fin 4) (l : List (Fin 10)) (hs : l.Pairwise (· ≤ ·))
    (hm : l.length = v.val + 3) (h : coreConditions v (l.map codedEndpoints) = true) :
    ∃ c : Core, ∃ σ : Equiv.Perm (Fin 4),
      ((endpoints c).toList.map (relabelEdge σ)).Perm (l.map codedEndpoints) := by
  cases l with
  | nil => simp at hm
  | cons e tail =>
    rw [List.pairwise_cons] at hs
    have htail := mem_candidates tail e hs.1 hs.2
    have hl : tail.length = v.val + 2 := by simp only [List.length_cons] at hm; omega
    rw [hl] at htail
    have hcheck := List.all_eq_true.mp (candidates_checked v e) tail htail
    have hcovered : decide (covered ((e :: tail).map codedEndpoints)) = true := by
      change (if coreConditions v ((e :: tail).map codedEndpoints) = true
        then decide (covered ((e :: tail).map codedEndpoints)) else true) = true at hcheck
      simpa only [h, ite_true] using hcheck
    exact of_decide_eq_true hcovered

private theorem has_code (e : Fin 4 × Fin 4) (he : e.1 ≤ e.2) :
    ∃ i, codedEndpoints i = e := by
  rcases e with ⟨a, b⟩
  revert he
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem conditions_perm (v : Fin 4) {l r : List (Fin 4 × Fin 4)}
    (hp : l.Perm r) : coreConditions v l = coreConditions v r := by
  have hall (p : Fin 4 × Fin 4 → Bool) : l.all p = r.all p := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    simp_rw [hp.mem_iff]
  have hany (p : Fin 4 × Fin 4 → Bool) : l.any p = r.any p := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    simp_rw [hp.mem_iff]
  have hcount (p : Fin 4 × Fin 4 → Bool) : (l.filter p).length = (r.filter p).length :=
    (hp.filter p).length_eq
  simp only [coreConditions, hall, hany, hcount]

/-- Classification of canonically oriented endpoint lists, in any edge order. -/
theorem classified_endpoints (v : Fin 4) (edges : List (Fin 4 × Fin 4))
    (hordered : ∀ e ∈ edges, e.1 ≤ e.2) (hm : edges.length = v.val + 3)
    (h : coreConditions v edges = true) :
    ∃ c : Core, ∃ σ : Equiv.Perm (Fin 4),
      ((endpoints c).toList.map (relabelEdge σ)).Perm edges := by
  let encode (e : Fin 4 × Fin 4) : Fin 10 :=
    if he : e.1 ≤ e.2 then Classical.choose (has_code e he) else 0
  let codes := (edges.map encode).mergeSort (fun a b => a ≤ b)
  have hperm : codes.Perm (edges.map encode) := List.mergeSort_perm _ _
  have hdecode : (edges.map encode).map codedEndpoints = edges := by
    rw [List.map_map]
    calc
      _ = edges.map id := by
        apply List.map_congr_left
        intro e he
        have he' := hordered e he
        simpa [encode, he'] using Classical.choose_spec (has_code e he')
      _ = edges := List.map_id edges
  have hequiv : (codes.map codedEndpoints).Perm edges :=
    hdecode ▸ hperm.map codedEndpoints
  have hsorted : codes.Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have hlength : codes.length = v.val + 3 := by
    rw [hperm.length_eq, List.length_map, hm]
  have hvalid : coreConditions v (codes.map codedEndpoints) = true :=
    (conditions_perm v hequiv).trans h
  obtain ⟨c, σ, hc⟩ := classified v codes hsorted hlength hvalid
  exact ⟨c, σ, hc.trans hequiv⟩

/-- Each row itself satisfies the edge count, incidence, and cut conditions. -/
theorem listed_core_conditions (c : Core) :
    ∃ v : Fin 4, (endpoints c).size = v.val + 3 ∧
      coreConditions v (endpoints c).toList = true := by
  fin_cases c <;> decide +kernel

private def rowIsomorphic (c d : Core) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), ((endpoints c).toList.map (relabelEdge σ)).Perm (endpoints d).toList

private instance (c d : Core) : Decidable (rowIsomorphic c d) := by
  unfold rowIsomorphic
  infer_instance

set_option maxRecDepth 20000 in
private theorem row_unique (c d : Core) : rowIsomorphic c d → c = d := by
  revert d
  fin_cases c <;> decide +kernel

/-- The fifteen endpoint rows represent distinct cores. -/
theorem listed_cores_distinct (c d : Core) (σ : Equiv.Perm (Fin 4))
    (h : ((endpoints c).toList.map (relabelEdge σ)).Perm (endpoints d).toList) :
    c = d :=
  row_unique c d ⟨σ, h⟩

private theorem fiber_card_ofFn {α : Type*} [DecidableEq α] {n : ℕ}
    (f : Fin n → α) (v : α) :
    Fintype.card {i : Fin n // f i = v} = (List.ofFn f).count v := by
  classical
  rw [Fintype.card_subtype, ← Multiset.coe_count, ← Fin.univ_val_map,
    Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  unfold Finset.card
  rw [Finset.filter_val]
  congr 1
  ext i
  simp [eq_comm]

/-- A multiset equality of endpoint lists can be lifted to a bijection of edge
indices, so every occurrence of a parallel edge retains its own label. -/
theorem endpoint_index_equiv {α : Type*} [DecidableEq α] {m n : ℕ}
    (f : Fin m → α) (g : Fin n → α) (h : (List.ofFn f).Perm (List.ofFn g)) :
    ∃ σ : Fin m ≃ Fin n, ∀ e, g (σ e) = f e := by
  classical
  let E (v : α) : {i : Fin m // f i = v} ≃ {j : Fin n // g j = v} :=
    Fintype.equivOfCardEq (by rw [fiber_card_ofFn, fiber_card_ofFn, h.count_eq v])
  exact ⟨Equiv.ofFiberEquiv E, Equiv.ofFiberEquiv_map E⟩

/-- The finite classification can return an actual edge-index equivalence in
addition to the vertex permutation, with canonically ordered endpoint labels. -/
theorem classified_edge_equiv (v : Fin 4) {n : ℕ} (es : Fin n → Fin 4 × Fin 4)
    (hordered : ∀ e, (es e).1 ≤ (es e).2) (hm : n = v.val + 3)
    (h : coreConditions v (List.ofFn es) = true) :
    ∃ c : Core, ∃ τ : Equiv.Perm (Fin 4), ∃ σ : Edge c ≃ Fin n,
      ∀ e, es (σ e) = relabelEdge τ (ends c e) := by
  obtain ⟨c, τ, hc⟩ := classified_endpoints v (List.ofFn es)
    (by intro p hp; obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hp; exact hordered e)
    (by simpa using hm) h
  have hlist : (endpoints c).toList = List.ofFn (ends c) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp [ends]
  rw [hlist, List.map_ofFn] at hc
  obtain ⟨σ, hσ⟩ := endpoint_index_equiv (relabelEdge τ ∘ ends c) es hc
  exact ⟨c, τ, σ, hσ⟩

end D5.S3.Combinatorics.NonBacktracking.Tricyclic

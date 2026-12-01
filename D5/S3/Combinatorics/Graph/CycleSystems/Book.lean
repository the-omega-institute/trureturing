/- GID: D5/S3/Combinatorics/Graph/CycleSystems/Book
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CycleSystems/Book
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A circuit of the book is the union of two distinct spine-to-spine paths. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none (pinned Mathlib only).
book: proof_shape: content; escape_witness: book; consumers: bookEquivTrees, bookLabelFamily, bookOn, bookToTree, bookToTree_injective, book_adj_tip, book_circuit_iff, book_connected, book_corank, book_count, book_count_exact, book_edges, book_label_card, book_label_card_two, book_label_image, book_label_twoUnique, book_member_blocks, page_pair_circuit, page_saturated, treeToBook, treeToBook_rightInverse.
bookOn: proof_shape: bind-only; escape_witness: none; consumers: Conjecture65Maximality, book_count_exact, claim, maximality_false, result, windmill24_beats_book49, actual, evidence, registration.
spoke: proof_shape: bind-only; escape_witness: none; consumers: book_circuit_iff, book_corank, book_edges, book_label_twoUnique, book_member_blocks, page, page_nonempty, page_saturated, spoke_mem_page.
page: proof_shape: content; escape_witness: page; consumers: bookLabelFamily, bookToTree_injective, book_circuit_iff, book_corank, book_edges, book_label_card, book_label_image, book_label_twoUnique, book_member_blocks, page_disjoint, page_nonempty, page_pair_circuit, page_saturated, spoke_mem_page, treeToBook, treeToBook_rightInverse.
spoke_mem_page: proof_shape: bind-only; escape_witness: none; consumers: book_edges, book_label_twoUnique, book_member_blocks, page_nonempty.
page_nonempty: proof_shape: bind-only; escape_witness: none; consumers: book_label_card, book_label_twoUnique, treeToBook, treeToBook_rightInverse.
page_disjoint: proof_shape: bind-only; escape_witness: none; consumers: book_corank, book_label_card, book_label_twoUnique, book_member_blocks, treeToBook, treeToBook_rightInverse.
book_connected: proof_shape: content; escape_witness: book_connected; consumers: book_corank.
book_edges: proof_shape: content; escape_witness: book_edges; consumers: book_circuit_iff, book_corank.
book_vertices: proof_shape: bind-only; escape_witness: none; consumers: book_corank.
book_corank: proof_shape: content; escape_witness: book_connected; consumers: book_label_card, treeToBook.
book_adj_tip: proof_shape: bind-only; escape_witness: none; consumers: page_saturated.
page_saturated: proof_shape: content; escape_witness: page_saturated; consumers: book_circuit_iff.
page_pair_circuit: proof_shape: content; escape_witness: quadrilateral_circuit; consumers: book_circuit_iff, treeToBook.
book_circuit_iff: proof_shape: content; escape_witness: page_saturated; consumers: book_label_twoUnique, book_member_blocks.
book_member_blocks: proof_shape: content; escape_witness: book_circuit_iff; consumers: book_label_image.
-/

import D5.S3.Combinatorics.Graph.CycleSystems.GraphicCycleSystem
import Batteries.Tactic.OpenPrivate

/-! Books with a common spine edge, their path blocks and their circuits. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CorryCycleSystems

open private corank_connected circuit_subgraph triangle_circuit quadrilateral_circuit blocks mem_blocks mem_blocks_iff
  from D5.S3.Combinatorics.Graph.CycleSystems.GraphicCycleSystem

open SimpleGraph
open scoped Sym2

def book (m : ℕ) : SimpleGraph (Option (Option (Fin m))) where
  Adj x y :=
    match x, y with
    | none, none => False
    | none, some _ | some _, none => True
    | some i, some j => (i = none ↔ j ≠ none)
  symm.symm := by
    rintro (_ | i) (_ | j) h <;> try trivial
    change (i = none ↔ j ≠ none) at h
    change (j = none ↔ i ≠ none)
    tauto
  loopless.irrefl := by
    rintro (_ | i) h
    · exact h
    · change (i = none ↔ i ≠ none) at h
      tauto

/-- The book on n vertices, with n−2 triangular pages. -/
abbrev bookOn (n : ℕ) : SimpleGraph (Option (Option (Fin (n-2)))) := book (n-2)

private def spoke {m : ℕ} (i : Option (Fin m)) : Sym2 (Option (Option (Fin m))) := s(none, some i)

private def page {m : ℕ} : Option (Fin m) → Finset (Sym2 (Option (Option (Fin m))))
  | none => {spoke none}
  | some i => {spoke (some i), s(some none, some (some i))}

private theorem spoke_mem_page {m : ℕ} (i : Option (Fin m)) : spoke i ∈ page i := by
  cases i <;> simp [page]

private theorem page_nonempty {m : ℕ} (i : Option (Fin m)) : (page i).Nonempty :=
  ⟨spoke i, spoke_mem_page i⟩

private theorem page_disjoint {m : ℕ} : Pairwise (fun i j : Option (Fin m) => Disjoint (page i) (page j)) := by
  intro i j hij
  cases i <;> cases j <;> simp_all [page, spoke, Finset.disjoint_left]

private theorem book_connected (m : ℕ) : (book m).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨none, ?_⟩
  rintro (_ | i)
  · rfl
  · exact ⟨.cons (by trivial) .nil⟩

private theorem book_edges (m : ℕ) :
    (book m).edgeSet = (blocks page (Finset.univ : Finset (Option (Fin m))) : Set _) := by
  ext e
  obtain ⟨x,y⟩ := e
  change (book m).Adj x y ↔ s(x,y) ∈ blocks page Finset.univ
  simp only [mem_blocks, Finset.mem_univ, true_and]
  cases x with
  | none =>
    cases y with
    | none =>
      simp only [book, false_iff, not_exists]
      rintro (_ | i) <;> simp [page, spoke]
    | some i => exact ⟨fun _ => ⟨i, spoke_mem_page i⟩, fun _ => trivial⟩
  | some i =>
    cases y with
    | none => rw [Sym2.eq_swap]; exact ⟨fun _ => ⟨i, spoke_mem_page i⟩, fun _ => trivial⟩
    | some j =>
      rcases i with _ | i <;> rcases j with _ | j
      · simp [book]
        rintro (_ | k) <;> simp [page, spoke]
      · refine ⟨fun _ => ⟨some j, by simp [page]⟩, fun _ => ?_⟩
        simp [book]
      · rw [Sym2.eq_swap]
        refine ⟨fun _ => ⟨some i, by simp [page]⟩, fun _ => ?_⟩
        simp [book]
      · simp [book]
        rintro (_ | k) <;> simp [page, spoke]

private theorem book_vertices (m : ℕ) : Nat.card (Option (Option (Fin m))) = m + 2 := by
  simp [Nat.card_eq_fintype_card]

private theorem book_corank (m : ℕ) : corank (book m) = m := by
  rw [corank_connected (book_connected m), book_edges, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, book_vertices]
  change (Finset.univ.biUnion page).card + 1 - (m + 2) = m
  rw [Finset.card_biUnion]
  · rw [Fintype.sum_option]
    have h : ∀ i : Fin m, (page (some i)).card = 2 := by
      intro i
      simp [page, spoke, Finset.card_insert_of_notMem]
    simp only [page, Finset.card_singleton]
    change 1 + (∑ i : Fin m, (page (some i)).card) + 1 - (m + 2) = m
    simp [h]
    omega
  · intro i _ j _ hij
    exact page_disjoint hij

private theorem book_adj_tip {m : ℕ} {i : Fin m} {v : Option (Option (Fin m))}
    (h : (book m).Adj (some (some i)) v) : v = none ∨ v = some none := by
  rcases v with _ | (_ | j) <;> simp_all [book]

private theorem page_saturated {m : ℕ} {H : SimpleGraph (Option (Option (Fin m)))} (hH : H ≤ book m)
    (hc : H.IsCycles) {i : Option (Fin m)} {e : Sym2 (Option (Option (Fin m)))} (he : e ∈ page i) :
    e ∈ H.edgeSet ↔ spoke i ∈ H.edgeSet := by
  cases i with
  | none => rw [show e = spoke none from Finset.mem_singleton.mp he]
  | some k =>
    simp only [page, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · rfl
    · change H.Adj (some none) (some (some k)) ↔ H.Adj none (some (some k))
      constructor <;> intro h
      · obtain ⟨v, hne, hv⟩ := hc.other_adj_of_adj h.symm
        rcases book_adj_tip (hH hv) with rfl | rfl
        · exact hv.symm
        · exact (hne rfl).elim
      · obtain ⟨v, hne, hv⟩ := hc.other_adj_of_adj h.symm
        rcases book_adj_tip (hH hv) with rfl | rfl
        · exact (hne rfl).elim
        · exact hv.symm

private theorem page_pair_circuit {m : ℕ} {i j : Option (Fin m)} (hij : i ≠ j) :
    Circuit (book m) (blocks page {i,j}) := by
  have hpair (a b : Option (Fin m)) : blocks page {a,b} = page a ∪ page b := by
    ext e
    simp [mem_blocks, or_and_right, exists_or]
  rw [hpair]
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j =>
      have h : Circuit (book m)
          {s(none, some none), s(some none, some (some j)), s(some (some j), none)} :=
        triangle_circuit (by trivial) (by simp [book]) (by trivial)
      convert h using 1
      ext e
      simp [page, spoke, Sym2.eq_swap (a := (some (some j) : Option (Option (Fin m)))) (b := none), or_comm]
      tauto
  | some i =>
    cases j with
    | none =>
      rw [Finset.union_comm]
      have h : Circuit (book m)
          {s(none, some none), s(some none, some (some i)), s(some (some i), none)} :=
        triangle_circuit (by trivial) (by simp [book]) (by trivial)
      convert h using 1
      ext e
      simp [page, spoke, Sym2.eq_swap (a := (some (some i) : Option (Option (Fin m)))) (b := none), or_comm]
      tauto
    | some j =>
      have h : Circuit (book m)
          {s(none, some (some i)), s(some (some i), some none),
            s(some none, some (some j)), s(some (some j), none)} :=
        quadrilateral_circuit (by trivial) (by simp [book]) (by simp [book]) (by trivial)
          (by simp) (by simpa using hij)
      convert h using 1
      ext e
      rw [show s((some (some i) : Option (Option (Fin m))), some none) = s(some none, some (some i)) from Sym2.eq_swap,
        show s((some (some j) : Option (Option (Fin m))), none) = s(none, some (some j)) from Sym2.eq_swap]
      simp only [page, spoke, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto

private theorem book_circuit_iff {m : ℕ} {C : Finset (Sym2 (Option (Option (Fin m))))} :
    Circuit (book m) C ↔ ∃ i j : Option (Fin m), i ≠ j ∧ C = blocks page {i,j} := by
  classical
  refine ⟨?_, fun ⟨i,j,hij,hC⟩ => hC.symm ▸ page_pair_circuit hij⟩
  intro hc
  obtain ⟨H, hH, hC, hd, hne⟩ := circuit_subgraph hc
  let T := (Finset.univ : Finset (Option (Fin m))).filter fun i => H.Adj none (some i)
  have hT : ∀ i, i ∈ T ↔ H.Adj none (some i) := by intro i; simp [T]
  have hblocks : C = blocks page T := by
    ext e
    change e ∈ (C : Set _) ↔ e ∈ blocks page T
    rw [← hC]
    constructor
    · intro he
      have he' := edgeSet_subset_edgeSet.mpr hH he
      rw [book_edges] at he'
      obtain ⟨i, _, hi⟩ := mem_blocks.mp he'
      exact mem_blocks.mpr ⟨i, (hT i).mpr ((page_saturated hH hd hi).mp he), hi⟩
    · intro he
      obtain ⟨i, hi, hei⟩ := mem_blocks.mp he
      exact (page_saturated hH hd hei).mpr ((hT i).mp hi)
  have hTne : T.Nonempty := by
    obtain ⟨e, he⟩ := hne
    rw [hblocks] at he
    obtain ⟨i, hi, _⟩ := mem_blocks.mp he
    exact ⟨i, hi⟩
  have hn : H.neighborSet none = (T.image some : Set (Option (Option (Fin m)))) := by
    ext v
    cases v with
    | none => simp
    | some i => simp [hT]
  have hcard := hd (show (H.neighborSet none).Nonempty by
    obtain ⟨i, hi⟩ := hTne
    exact ⟨some i, (hT i).mp hi⟩)
  rw [hn, Set.ncard_coe_finset, Finset.card_image_of_injective _ (Option.some_injective _)] at hcard
  obtain ⟨i, j, hij, hTij⟩ := Finset.card_eq_two.mp hcard
  exact ⟨i, j, hij, hblocks.trans (congrArg (blocks page) hTij)⟩

private theorem book_member_blocks {m : ℕ} {A : Finset (Sym2 (Option (Option (Fin m))))}
    (hA : IsUnionOfCircuits (book m) A) : ∃ T : Finset (Option (Fin m)), A = blocks page T := by
  let T := (Finset.univ : Finset (Option (Fin m))).filter fun i => spoke i ∈ A
  refine ⟨T, ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨C, hCA, hc, heC⟩ := hA e he
    obtain ⟨i,j,_,rfl⟩ := book_circuit_iff.mp hc
    obtain ⟨k, hk, hek⟩ := mem_blocks.mp heC
    have hsp := hCA (mem_blocks.mpr ⟨k, hk, spoke_mem_page k⟩)
    exact mem_blocks.mpr ⟨k, by simp [T, hsp], hek⟩
  · intro he
    obtain ⟨i, hi, hei⟩ := mem_blocks.mp he
    have hsp : spoke i ∈ A := (Finset.mem_filter.mp hi).2
    obtain ⟨C, hCA, hc, hspC⟩ := hA _ hsp
    obtain ⟨j,k,_,rfl⟩ := book_circuit_iff.mp hc
    have hm := (mem_blocks_iff page_disjoint (spoke_mem_page i)).mp hspC
    exact hCA (mem_blocks.mpr ⟨i, hm, hei⟩)

end D5.S3.Combinatorics.Graph.CorryCycleSystems

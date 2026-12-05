/- GID: D5/S3/Combinatorics/Graph/StarDecompositions/FiniteReduction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/StarDecompositions/FiniteReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transfer of checked scores to multipartite graphs and threshold-preserving deletion. -/

import D5.S3.Combinatorics.Graph.StarDecompositions.CertificatesFourToSix
import D5.S3.Combinatorics.Graph.StarDecompositions.CertificatesSeven
import D5.S3.Combinatorics.Graph.StarDecompositions.CertificatesEight
import D5.S3.Combinatorics.Graph.StarDecompositions.Orientations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.NodupEquivFin

/-! Transfer of checked scores to multipartite graphs and threshold-preserving deletion. -/

section

namespace D5.S3.Combinatorics.Graph.StarDecompositions.Finite

/-- A descending positive part list in one of the finite branches admits
a checked score table unless a threshold-preserving deletion is available. -/
private theorem finite_scores {k size : Nat} {parts : List Nat}
    (hk₁ : 4 ≤ k) (hk₂ : k ≤ 8)
    (hpos : ∀ a ∈ parts, 0 < a) (hsort : parts.Pairwise (· ≥ ·))
    (hc : candidate k size parts = true) (hd : deletable k parts = false) :
    ∃ rows, checkScores k parts rows = true := by
  have hb := mem_batch hpos hsort hc hd
  rcases parts with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · simp [candidate] at hc
  · simp [candidate] at hc
  · simp [candidate] at hc
  by_cases hk : k = 4
  · subst k
    simp only [candidate, ite_true, decide_eq_true_eq] at hc
    obtain ⟨hsum, hhi, _, _⟩ := hc
    have hlen := length_le_sum_of_pos hpos
    rw [hsum] at hlen
    simp only [List.length_cons] at hlen
    exact checked4 (by omega) hhi hb
  · simp only [candidate, hk, ite_false, decide_eq_true_eq] at hc
    obtain ⟨_, hl, hu, _, _⟩ := hc
    have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hk' with rfl | rfl | rfl | rfl
    · exact checked5 (by omega) (by omega) hb
    · exact checked6 (by omega) (by omega) hb
    · exact checked7 (by omega) (by omega) hb
    · exact checked8 (by omega) (by omega) hb

end D5.S3.Combinatorics.Graph.StarDecompositions.Finite

end

section

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.StarDecompositions.Finite

private theorem sum_ofFn {n : Nat} (f : Fin n → Nat) :
    (List.ofFn f).sum = ∑ i, f i := by
  rw [List.ofFn_eq_map, ← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]

private theorem degree_multipartite {n : Nat} (β : Fin n → Type)
    [∀ i, Fintype (β i)] (v : Sigma β) :
    (SimpleGraph.completeMultipartiteGraph β).degree v =
      ∑ j : Fin n, if v.1 = j then 0 else Fintype.card (β j) := by
  classical
  let G := SimpleGraph.completeMultipartiteGraph β
  change G.degree v = _
  have hn : G.neighborFinset v =
      (univ.filter (fun j => v.1 ≠ j)).sigma (fun j => (univ : Finset (β j))) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, mem_sigma, mem_filter, mem_univ, true_and,
      and_true]
    rfl
  rw [← G.card_neighborFinset_eq_degree, hn, card_sigma, sum_filter]
  simp only [card_univ]
  apply sum_congr rfl
  intro j _
  by_cases h : v.1 = j <;> simp [h]

/-- Every vertex in part `i` is adjacent to exactly the vertices outside `i`. -/
theorem degree_eq_order_sub_part {n : Nat} (parts : Fin n → Nat)
    (v : Σ i, Fin (parts i)) :
    (SimpleGraph.completeMultipartiteGraph (fun i => Fin (parts i))).degree v =
      (List.ofFn parts).sum - parts v.1 := by
  classical
  rw [degree_multipartite, sum_ofFn]
  simp only [Fintype.card_fin]
  have h : (∑ j, if v.1 = j then 0 else parts j) + parts v.1 = ∑ j, parts j := by
    have hf : (∑ j, if v.1 = j then 0 else parts j) =
        ∑ j ∈ (univ.erase v.1), parts j := by
      rw [show univ.erase v.1 = univ.filter (fun j => v.1 ≠ j) by
        ext j
        simp [ne_comm], sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases ht : v.1 = j <;> simp [ht]
    rw [hf, sum_erase_add _ _ (mem_univ _)]
  omega

private theorem degreeSum_add_first_two {n : Nat} (parts : Fin (n + 2) → Nat) :
    degreeSum (List.ofFn parts) + parts 0 + parts 1 = 2 * (List.ofFn parts).sum := by
  unfold degreeSum
  rw [List.ofFn_succ, List.ofFn_succ]
  simp
  omega

private theorem part_le_order {n : Nat} (parts : Fin n → Nat) (i : Fin n) :
    parts i ≤ (List.ofFn parts).sum :=
  List.le_sum_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- The first two part sizes give a lower bound for all adjacent degree
sums of a graph with descending part sizes, with empty parts allowed. -/
private theorem degreeSum_le_adjacent {n : Nat} (parts : Fin (n + 2) → Nat)
    (hsort : (List.ofFn parts).Pairwise (· ≥ ·))
    {u v : Σ i, Fin (parts i)}
    (huv : (SimpleGraph.completeMultipartiteGraph (fun i => Fin (parts i))).Adj u v) :
    degreeSum (List.ofFn parts) ≤
      (SimpleGraph.completeMultipartiteGraph (fun i => Fin (parts i))).degree u +
        (SimpleGraph.completeMultipartiteGraph (fun i => Fin (parts i))).degree v := by
  have hanti : ∀ ⦃i j⦄, i ≤ j → parts j ≤ parts i := by
    intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · exact List.pairwise_ofFn.mp hsort h
    · exact Nat.le_refl _
  have h0 (i : Fin (n + 2)) : parts i ≤ parts 0 := hanti (Fin.zero_le i)
  have h1 (i : Fin (n + 2)) (hi : i ≠ 0) : parts i ≤ parts 1 :=
    hanti (by
      have hip : 0 < i.val := by
        by_contra! hz
        exact hi (Fin.ext (by simpa using hz))
      exact hip)
  change u.1 ≠ v.1 at huv
  have hs : parts u.1 + parts v.1 ≤ parts 0 + parts 1 := by
    by_cases hu : u.1 = 0
    · have hv : v.1 ≠ 0 := hu ▸ huv.symm
      simpa only [hu] using Nat.add_le_add_left (h1 v.1 hv) (parts 0)
    · exact (Nat.add_le_add (h1 u.1 hu) (h0 v.1)).trans_eq (Nat.add_comm _ _)
  rw [degree_eq_order_sub_part, degree_eq_order_sub_part]
  have ha := part_le_order parts u.1
  have hb := part_le_order parts v.1
  have hds := degreeSum_add_first_two parts
  omega

/-- In descending order, the first two positive parts attain the minimum
degree sum over all edges. Later parts may have size zero. -/
theorem threshold_iff_degreeSum {n bound : Nat} (parts : Fin (n + 2) → Nat)
    (hsort : (List.ofFn parts).Pairwise (· ≥ ·)) (hsecond : 0 < parts 1) :
    (∀ u v : Σ i, Fin (parts i),
      (SimpleGraph.completeMultipartiteGraph (fun i => Fin (parts i))).Adj u v →
        bound ≤ (SimpleGraph.completeMultipartiteGraph (fun i => Fin (parts i))).degree u +
          (SimpleGraph.completeMultipartiteGraph (fun i => Fin (parts i))).degree v) ↔
      bound ≤ degreeSum (List.ofFn parts) := by
  constructor
  · intro h
    have hz : 0 < parts 0 := hsecond.trans_le (List.pairwise_ofFn.mp hsort (by simp : (0 : Fin (n + 2)) < 1))
    have hm := h ⟨0, ⟨0, hz⟩⟩ ⟨1, ⟨0, hsecond⟩⟩ (by
      change (0 : Fin (n + 2)) ≠ 1
      intro he
      have := congrArg Fin.val he
      simp at this)
    rw [degree_eq_order_sub_part, degree_eq_order_sub_part] at hm
    change bound ≤ ((List.ofFn parts).sum - parts 0) + ((List.ofFn parts).sum - parts 1) at hm
    have ha := part_le_order parts 0
    have hb := part_le_order parts 1
    have hds := degreeSum_add_first_two parts
    omega
  · exact fun hb _ _ huv => hb.trans (degreeSum_le_adjacent parts hsort huv)

private def twiceCross {n : Nat} (a : Fin n → Nat) : Nat :=
  ∑ i, ∑ j, if i = j then 0 else a i * a j

private theorem twiceCross_eq {n : Nat} (a : Fin n → Nat) :
    twiceCross a = 2 * edgeCount (List.ofFn a) := by
  induction n with
  | zero => simp [twiceCross, edgeCount]
  | succ n ih =>
    have h0 : (∑ j : Fin (n + 1), if 0 = j then 0 else a 0 * a j) =
        a 0 * ∑ j : Fin n, a j.succ := by
      rw [Fin.sum_univ_succ, mul_sum]
      simp [Ne.symm (Fin.succ_ne_zero _)]
    have ht (i : Fin n) :
        (∑ j : Fin (n + 1), if i.succ = j then 0 else a i.succ * a j) =
          a i.succ * a 0 + ∑ j : Fin n, if i = j then 0 else a i.succ * a j.succ := by
      rw [Fin.sum_univ_succ]
      simp
    rw [twiceCross, Fin.sum_univ_succ, h0]
    simp_rw [ht]
    rw [sum_add_distrib, ← sum_mul]
    change a 0 * (∑ j : Fin n, a j.succ) +
      ((∑ j : Fin n, a j.succ) * a 0 + twiceCross (fun j => a j.succ)) = _
    rw [ih]
    rw [List.ofFn_succ, edgeCount, sum_ofFn]
    ring

private theorem card_edges_multipartite {n : Nat} (β : Fin n → Type)
    [∀ i, Fintype (β i)] :
    (SimpleGraph.completeMultipartiteGraph β).edgeFinset.card =
      edgeCount (List.ofFn fun i => Fintype.card (β i)) := by
  classical
  let G := SimpleGraph.completeMultipartiteGraph β
  let a (i : Fin n) := Fintype.card (β i)
  suffices h : 2 * G.edgeFinset.card = twiceCross a by
    rw [twiceCross_eq] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  rw [← G.sum_degrees_eq_twice_card_edges, ← univ_sigma_univ, ← sum_sigma' _ _ (fun i v => G.degree ⟨i, v⟩)]
  simp_rw [show ∀ i (v : β i), G.degree ⟨i, v⟩ = ∑ j, if i = j then 0 else a j from
    fun i v => degree_multipartite β ⟨i, v⟩]
  simp only [sum_const, card_univ, nsmul_eq_mul, twiceCross]
  apply sum_congr rfl
  intro i _
  change a i * (∑ j, if i = j then 0 else a j) = _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j <;> simp [h]

private theorem selection_ofFn {n : Nat} (selected full : Fin n → List Nat)
    (h : ∀ i, (selected i).Sublist (full i)) :
    Selection (List.ofFn selected) (List.ofFn full) := by
  induction n with
  | zero => simpa using (Selection.nil)
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact Selection.cons (h 0) (ih _ _ fun i => h i.succ)

/-- Transfer the list checker to Mathlib's multipartite graph and the
prescribed-outdegree criterion. Part order and score order are immaterial. -/
private theorem decomposition_of_checkScores {n k : Nat} (parts : Fin n → Nat)
    (hk : 0 < k) {rows : Rows} (h : checkScores k (List.ofFn parts) rows = true) :
    Nonempty (StarDecomposition
      (SimpleGraph.completeMultipartiteGraph (fun i => Fin (parts i))) k) := by
  classical
  obtain ⟨hsizes, hallowed, htotal, hsubset⟩ := checkScores_sound h
  have hlen : rows.length = n := by simpa using congrArg List.length hsizes
  let row (i : Fin n) : List Nat := rows.get (Fin.cast hlen.symm i)
  have hrows : List.ofFn row = rows := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    simp [row]
  have hrowlen (i : Fin n) : (row i).length = parts i := by
    have hi : i.val < (rows.map List.length).length := by simp [hlen]
    have hg := congrArg (fun xs : List Nat => xs[i.val]?) hsizes
    rw [List.getElem?_eq_getElem hi, List.getElem_map,
      List.getElem?_eq_getElem (by simp), List.getElem_ofFn] at hg
    exact Option.some.inj hg
  let scoreAt (i : Fin n) (j : Fin (parts i)) : Nat :=
    (row i).get (Fin.cast (hrowlen i).symm j)
  have hrow (i : Fin n) : List.ofFn (scoreAt i) = row i := by
    apply List.ext_getElem (by simp [hrowlen])
    intro j hj _
    simp [scoreAt]
  let β (i : Fin n) := Fin (parts i)
  let G := SimpleGraph.completeMultipartiteGraph β
  let score (v : Sigma β) := scoreAt v.1 v.2
  have htotal' : (∑ v, score v) = G.edgeFinset.card := by
    rw [card_edges_multipartite, ← univ_sigma_univ, ← sum_sigma' _ _ scoreAt]
    simp only [β, Fintype.card_fin]
    calc
      _ = ∑ i, (row i).sum := by
        apply sum_congr rfl
        intro i _
        rw [← sum_ofFn, hrow]
      _ = _ := by
        rw [← sum_ofFn (fun i => (row i).sum)]
        change (List.ofFn (List.sum ∘ row)).sum = _
        rw [← List.map_ofFn (f := row) (g := List.sum), hrows, htotal]
  have hall (X : Finset (Sigma β)) :
      (G.induce (X : Set (Sigma β))).edgeFinset.card ≤ ∑ v ∈ X, score v := by
    let selectedIdx (i : Fin n) := (List.finRange (parts i)).filter fun j =>
      decide ((⟨i, j⟩ : Sigma β) ∈ X)
    let selected (i : Fin n) := (selectedIdx i).map (scoreAt i)
    let fiber (i : Fin n) := { j : β i // (⟨i, j⟩ : Sigma β) ∈ X }
    let e : (G.induce (X : Set (Sigma β))) ≃g SimpleGraph.completeMultipartiteGraph fiber :=
      { toFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
        invFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }
    have hfiber (i : Fin n) :
        (selectedIdx i).toFinset = univ.filter (fun j : β i => (⟨i, j⟩ : Sigma β) ∈ X) := by
      ext j
      simp [selectedIdx, β]
    have hnodup (i : Fin n) : (selectedIdx i).Nodup :=
      (List.nodup_finRange _).sublist (List.filter_sublist)
    have hcard (i : Fin n) : (selected i).length = Fintype.card (fiber i) := by
      rw [Fintype.card_subtype, ← hfiber, List.toFinset_card_of_nodup (hnodup i)]
      simp [selected]
    have hs : Selection (List.ofFn selected) rows := by
      rw [← hrows]
      apply selection_ofFn
      intro i
      rw [← hrow i, List.ofFn_eq_map]
      exact List.filter_sublist.map _
    have hscores (i : Fin n) :
        (selected i).sum = ∑ j ∈ univ.filter (fun j : β i => (⟨i, j⟩ : Sigma β) ∈ X),
          scoreAt i j := by
      rw [← hfiber, List.sum_toFinset _ (hnodup i)]
    have hX : X = univ.sigma fun i => univ.filter (fun j : β i => (⟨i, j⟩ : Sigma β) ∈ X) := by
      ext v
      simp
    rw [e.card_edgeFinset_eq, card_edges_multipartite]
    have hsum : (∑ v ∈ X, score v) = (List.ofFn fun i => (selected i).sum).sum := by
      calc
        _ = ∑ v ∈ univ.sigma (fun i => univ.filter
              (fun j : β i => (⟨i, j⟩ : Sigma β) ∈ X)), score v :=
          congrArg (fun S => ∑ v ∈ S, score v) hX
        _ = _ := by
          rw [← sum_sigma' _ _ scoreAt, sum_ofFn]
          simp_rw [hscores]
          rfl
    rw [hsum]
    simpa only [List.map_ofFn, Function.comp_def, hcard] using hsubset _ hs
  obtain ⟨o, ho⟩ := (exists_orientation_outdegree_iff (G := G) score).mpr ⟨htotal', hall⟩
  apply (starDecomposition_iff_orientation (G := G) k).mpr
  refine ⟨o, fun v => ?_⟩
  rw [ho]
  apply (starScore_iff_mod_le_div hk).mpr
  apply hallowed (row v.1)
  · rw [← hrows]
    exact List.mem_ofFn.mpr ⟨v.1, rfl⟩
  · exact List.getElem_mem _

/-- The entire reduced finite domain of Lee's Question 6(i). -/
private theorem finite_decomposition {n k size : Nat} (parts : Fin n → Nat)
    (hk₁ : 4 ≤ k) (hk₂ : k ≤ 8) (hpos : ∀ a ∈ List.ofFn parts, 0 < a)
    (hsort : (List.ofFn parts).Pairwise (· ≥ ·))
    (hc : candidate k size (List.ofFn parts) = true)
    (hd : deletable k (List.ofFn parts) = false) :
    Nonempty (StarDecomposition
      (SimpleGraph.completeMultipartiteGraph (fun i => Fin (parts i))) k) := by
  obtain ⟨rows, h⟩ := finite_scores hk₁ hk₂ hpos hsort hc hd
  exact decomposition_of_checkScores parts (by omega) h

end D5.S3.Combinatorics.Graph.StarDecompositions.Finite

end

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions.Finite

/-- The complete multipartite graph with indexed part sizes. -/
abbrev multipartite {n : Nat} (parts : Fin n → Nat) :=
  SimpleGraph.completeMultipartiteGraph (fun i => Fin (parts i))

/-- The degree threshold is required on every edge. -/
def Threshold {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (bound : Nat) : Prop :=
  ∀ u v, G.Adj u v → bound ≤ G.degree u + G.degree v

private theorem threshold_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {bound : Nat} (e : G ≃g H) (h : Threshold H bound) :
    Threshold G bound := by
  intro u v huv
  have h' := h (e u) (e v) (e.map_rel_iff.mpr huv)
  simpa only [e.degree_eq] using h'

private theorem sorted_reindex {n : Nat} (sizes : Fin n → Nat) :
    ∃ sorted : Fin n → Nat,
      List.ofFn sorted = (List.ofFn sizes).insertionSort (· ≥ ·) ∧
        Nonempty (multipartite sizes ≃g multipartite sorted) := by
  let rel (i j : Fin n) := sizes i ≥ sizes j
  let _ : DecidableRel rel := fun i j => inferInstanceAs (Decidable (sizes i ≥ sizes j))
  let indices := (List.finRange n).insertionSort rel
  have hp : indices.Perm (List.finRange n) := List.perm_insertionSort _ _
  have hl : indices.length = n := by simpa using hp.length_eq
  let getIndex (i : Fin n) := indices.get (Fin.cast hl.symm i)
  have he : Function.Bijective getIndex :=
    ⟨fun i j h => Fin.cast_injective _ ((hp.nodup_iff.mpr
        (List.nodup_finRange n)).injective_get h),
      fun i => by
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hp.mem_iff.mpr (List.mem_finRange i))
        exact ⟨Fin.cast hl j, hj⟩⟩
  let e := Equiv.ofBijective getIndex he
  let sorted := sizes ∘ e
  refine ⟨sorted, ?_, ?_⟩
  · have hidx : List.ofFn getIndex = indices := by
      apply List.ext_getElem (by simp [hl])
      intro i hi _
      simp [getIndex]
    change List.ofFn (sizes ∘ getIndex) = _
    rw [← List.map_ofFn, hidx, List.ofFn_eq_map]
    exact List.map_insertionSort _ _ _ _ (fun _ _ _ _ => Iff.rfl)
  · exact ⟨{
      toEquiv := (Equiv.sigmaCongr e (fun _ => Equiv.refl _)).symm
      map_rel_iff' := by
        intro u v
        change e.symm u.1 ≠ e.symm v.1 ↔ u.1 ≠ v.1
        exact e.symm.injective.ne_iff }⟩

private theorem induced_delete_iso {n : Nat} (parts : Fin n → Nat)
    (v : Σ i, Fin (parts i)) :
    Nonempty ((multipartite parts).induce {w | w ≠ v} ≃g
      multipartite (fun i => if i = v.1 then parts i - 1 else parts i)) := by
  classical
  let fiber (i : Fin n) := { j : Fin (parts i) // (⟨i, j⟩ : Σ i, Fin (parts i)) ≠ v }
  have hcard (i : Fin n) : Fintype.card (fiber i) =
      if i = v.1 then parts i - 1 else parts i := by
    by_cases hi : i = v.1
    · subst i
      simp only [ite_true]
      have heq (j : Fin (parts v.1)) : (⟨v.1, j⟩ : Σ i, Fin (parts i)) ≠ v ↔ j ≠ v.2 := by
        rw [not_iff_not]
        constructor
        · cases v
          exact fun h => eq_of_heq (Sigma.mk.inj h).2
        · intro h
          cases v
          cases h
          rfl
      rw [Fintype.card_subtype]
      simp_rw [heq, filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    · simp only [hi, ite_false]
      rw [Fintype.card_subtype]
      have hpred (j : Fin (parts i)) : (⟨i, j⟩ : Σ i, Fin (parts i)) ≠ v :=
        fun h => hi (congrArg Sigma.fst h)
      simp [hpred]
  let e₁ : ((multipartite parts).induce {w | w ≠ v}) ≃g
      SimpleGraph.completeMultipartiteGraph fiber :=
    { toFun := fun w => ⟨w.1.1, w.1.2, w.2⟩
      invFun := fun w => ⟨⟨w.1, w.2.1⟩, w.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl
      map_rel_iff' := fun {_ _} => Iff.rfl }
  let e₂ : SimpleGraph.completeMultipartiteGraph fiber ≃g
      multipartite (fun i => if i = v.1 then parts i - 1 else parts i) :=
    { toEquiv := Equiv.sigmaCongrRight (fun i => Fintype.equivFinOfCardEq (hcard i))
      map_rel_iff' := fun {_ _} => Iff.rfl }
  exact ⟨e₁.trans e₂⟩

private theorem ofFn_decrement {n : Nat} (parts : Fin n → Nat) (i : Fin n) :
    List.ofFn (fun j => if j = i then parts j - 1 else parts j) =
      (List.ofFn parts).modify i.val (· - 1) := by
  apply List.ext_getElem (by simp)
  intro j _ hj
  rw [List.getElem_modify, List.getElem_ofFn, List.getElem_ofFn]
  by_cases he : i.val = j
  · subst j
    simp
  · have hne : (⟨j, by simpa using hj⟩ : Fin n) ≠ i :=
      fun h => he (congrArg Fin.val h).symm
    simp [he, hne]

/-- Every deletion skipped by the finite checker corresponds to a vertex
whose original degree can be restored in stars and whose deletion retains
the adjacent degree threshold. -/
private theorem deletable_sound {n k : Nat} (parts : Fin (n + 2) → Nat)
    (hk : 0 < k) (hpos : ∀ i, 0 < parts i)
    (h : deletable k (List.ofFn parts) = true) :
    ∃ v : Σ i, Fin (parts i), StarScore k ((multipartite parts).degree v) ∧
      Threshold ((multipartite parts).induce {w | w ≠ v}) (k * k) := by
  obtain ⟨i, hi, hcheck⟩ := List.any_eq_true.mp h
  have hi' : i < n + 2 := by simpa only [List.length_ofFn] using List.mem_range.mp hi
  let j : Fin (n + 2) := ⟨i, hi'⟩
  let v : Σ i, Fin (parts i) := ⟨j, ⟨0, hpos j⟩⟩
  have hget : (List.ofFn parts)[i]! = parts j :=
    List.getElem!_of_getElem? (by simp only [List.getElem?_ofFn, hi', dite_true, j])
  simp only [Bool.and_eq_true, decide_eq_true_eq, allowed, hget] at hcheck
  refine ⟨v, ?_, ?_⟩
  · rw [degree_eq_order_sub_part]
    exact (starScore_iff_mod_le_div hk).mpr hcheck.1
  · let sizes (l : Fin (n + 2)) := if l = j then parts l - 1 else parts l
    obtain ⟨e⟩ := induced_delete_iso parts v
    obtain ⟨sorted, hs, ⟨f⟩⟩ := sorted_reindex sizes
    have hlist : List.ofFn sorted = deleteVertex (List.ofFn parts) i := by
      rw [hs, ofFn_decrement parts j]
      rfl
    have hsort : (List.ofFn sorted).Pairwise (· ≥ ·) := by
      rw [hs]
      exact List.pairwise_insertionSort _ _
    apply threshold_of_iso (e.trans f)
    intro u w huw
    exact (hlist.symm ▸ hcheck.2).trans (degreeSum_le_adjacent sorted hsort huw)

/-- Close the bounded branches whenever every strictly smaller induced graph
that retains the threshold already admits a decomposition. -/
private theorem finite_decomposition_of_smaller {n k size : Nat} (parts : Fin (n + 2) → Nat)
    (hk₁ : 4 ≤ k) (hk₂ : k ≤ 8) (hpos : ∀ i, 0 < parts i)
    (hsort : (List.ofFn parts).Pairwise (· ≥ ·))
    (hc : candidate k size (List.ofFn parts) = true)
    (smaller : ∀ v : Σ i, Fin (parts i),
      Threshold ((multipartite parts).induce {w | w ≠ v}) (k * k) →
        Nonempty (StarDecomposition ((multipartite parts).induce {w | w ≠ v}) k)) :
    Nonempty (StarDecomposition (multipartite parts) k) := by
  cases hd : deletable k (List.ofFn parts) with
  | true =>
    obtain ⟨v, hs, ht⟩ := deletable_sound parts (by omega) hpos hd
    exact starDecomposition_of_deleteVertex v hs (smaller v ht)
  | false =>
    apply finite_decomposition parts hk₁ hk₂ _ hsort hc hd
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hpos i

/-- The finite branch with its order and part-size bounds stated directly.
The smaller-graph hypothesis supplies the induction step for a valid deletion. -/
theorem bounded_decomposition {n k : Nat} (parts : Fin (n + 3) → Nat)
    (hk₁ : 4 ≤ k) (hk₂ : k ≤ 8) (hpos : ∀ i, 0 < parts i)
    (hsort : (List.ofFn parts).Pairwise (· ≥ ·))
    (hthreshold : Threshold (multipartite parts) (k * k))
    (horder :
      if k = 4 then (List.ofFn parts).sum ≤ 15 ∧ parts 0 < 12
      else k < ((List.ofFn parts).drop 1).sum ∧
        ((List.ofFn parts).drop 1).sum < 2 * k ∧ parts 0 < k * (k - 2))
    (smaller : ∀ v : Σ i, Fin (parts i),
      Threshold ((multipartite parts).induce {w | w ≠ v}) (k * k) →
        Nonempty (StarDecomposition ((multipartite parts).induce {w | w ≠ v}) k)) :
    Nonempty (StarDecomposition (multipartite parts) k) := by
  have hmin : k * k ≤ degreeSum (List.ofFn parts) :=
    (threshold_iff_degreeSum (n := n + 1) parts hsort (hpos 1)).mp hthreshold
  have hhead : List.ofFn parts = parts 0 :: parts 1 :: parts 2 ::
      List.ofFn (fun j : Fin n => parts j.succ.succ.succ) := by
    conv_lhs => rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    rfl
  let size := if k = 4 then (List.ofFn parts).sum else ((List.ofFn parts).drop 1).sum
  apply finite_decomposition_of_smaller parts hk₁ hk₂ hpos hsort (size := size) ?_ smaller
  by_cases hk : k = 4
  · subst k
    simp only [ite_true] at horder
    simp only [size, ite_true, hhead, candidate, decide_eq_true_eq] at *
    exact ⟨True.intro, horder.1, horder.2, hmin⟩
  · simp only [hk, ite_false] at horder
    simp only [size, hk, ite_false, hhead, candidate, decide_eq_true_eq] at *
    exact ⟨True.intro, horder.1, horder.2.1, horder.2.2, hmin⟩

end D5.S3.Combinatorics.Graph.StarDecompositions.Finite

end

section

namespace D5.S3.Combinatorics.Graph.StarDecompositions.Finite

/-- List the nonadjacency classes of a finite complete multipartite graph by
descending cardinality and identify each class with its finite ordinal. -/
theorem exists_sorted_multipartite_model {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : G.IsCompleteMultipartite) :
    ∃ (n : ℕ) (parts : Fin n → ℕ), (∀ i, 0 < parts i) ∧
      (List.ofFn parts).Pairwise (· ≥ ·) ∧ Nonempty (G ≃g multipartite parts) := by
  classical
  let Q := Quotient hm.setoid
  let fiber (q : Q) := {v // hm.setoid.r q.out v}
  let size (q : Q) := Fintype.card (fiber q)
  let rel (q r : Q) := size q ≥ size r
  let : DecidableRel rel := fun q r => inferInstanceAs (Decidable (size q ≥ size r))
  let : IsTrans Q rel := ⟨fun _ _ _ h₁ h₂ => Nat.le_trans h₂ h₁⟩
  let : Std.Total rel := ⟨fun q r => le_total (size r) (size q)⟩
  let : Fintype Q := Fintype.ofFinite Q
  let classes := (Finset.univ : Finset Q).toList
  let sorted := classes.insertionSort rel
  have hperm : sorted.Perm classes := List.perm_insertionSort _ _
  have hnd : sorted.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hmem (q : Q) : q ∈ sorted := hperm.mem_iff.mpr (by simp [classes])
  let e := List.Nodup.getEquivOfForallMemList sorted hnd hmem
  let parts := size ∘ e
  refine ⟨sorted.length, parts, ?_, ?_, ?_⟩
  · intro i
    exact Fintype.card_pos_iff.mpr ⟨⟨(e i).out, hm.setoid.refl _⟩⟩
  · change (List.ofFn (size ∘ sorted.get)).Pairwise (· ≥ ·)
    rw [← List.map_ofFn, List.ofFn_get, List.pairwise_map]
    exact List.pairwise_insertionSort _ _
  · let indexIso : SimpleGraph.completeMultipartiteGraph fiber ≃g
        SimpleGraph.completeMultipartiteGraph (fun i => fiber (e i)) :=
      { toEquiv := (Equiv.sigmaCongr e (fun _ => Equiv.refl _)).symm
        map_rel_iff' := fun {_ _} => e.symm.injective.ne_iff }
    let fiberIso : SimpleGraph.completeMultipartiteGraph (fun i => fiber (e i)) ≃g
        multipartite parts :=
      { toEquiv := Equiv.sigmaCongrRight (fun _ => Fintype.equivFin _)
        map_rel_iff' := Iff.rfl }
    exact ⟨hm.iso.trans (indexIso.trans fiberIso)⟩


end D5.S3.Combinatorics.Graph.StarDecompositions.Finite

end

/- GID: D5/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp adjacent degree-sum threshold for Lee’s star decomposition question. -/

import D5.S3.Combinatorics.Graph.StarDecompositions.Orientations
import D5.S3.Combinatorics.Graph.StarDecompositions.LowDegree
import D5.S3.Combinatorics.Graph.StarDecompositions.LargePart
import D5.S3.Combinatorics.Graph.StarDecompositions.FiniteReduction
import D5.S3.Combinatorics.Graph.StarDecompositions.HighDegree
import Mathlib.Data.Fin.VecNotation

/-! The sharp adjacent degree-sum threshold for Lee’s star decomposition question. -/

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Transport a star partition along a bijection preserving adjacency. -/
private theorem starDecomposition_transport {k : ℕ} (f : V ≃ W)
    (h : ∀ u v, H.Adj (f u) (f v) ↔ G.Adj u v)
    (hs : Nonempty (StarDecomposition G k)) : Nonempty (StarDecomposition H k) := by
  classical
  obtain ⟨o, ho⟩ := (starDecomposition_iff_orientation (G := G) k).mp hs
  let arc (u v : W) := o.Arc (f.symm u) (f.symm v)
  have hadj (u v : W) : H.Adj u v ↔ G.Adj (f.symm u) (f.symm v) := by
    simpa using h (f.symm u) (f.symm v)
  obtain ⟨out, hout⟩ := Orientation.exists_of_arcs (G := H) arc
    (fun u v hx => (hadj u v).mpr hx.choose)
    (fun u v hx => o.arc_xor ((hadj u v).mp hx))
  apply (starDecomposition_iff_orientation (G := H) k).mpr
  refine ⟨out, fun w => ?_⟩
  have heq : out.outdegree w = o.outdegree (f.symm w) := by
    rw [out.outdegree_eq_card_arcs, o.outdegree_eq_card_arcs,
      ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (f.symm.subtypeEquiv (hout w))
  rw [heq]
  exact ho (f.symm w)

omit [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
/-- An edgeless graph admits the empty star partition. -/
private theorem starDecomposition_of_edgeless (k : ℕ) (he : ∀ u v, ¬ G.Adj u v) :
    Nonempty (StarDecomposition G k) := by
  classical
  have empty : IsEmpty G.edgeSet := ⟨fun e => by
    have h : G.Adj e.val.out.1 e.val.out.2 := G.mem_edgeSet.mp (by
      rw [Sym2.mk_fst_out_snd_out]; exact e.property)
    exact he _ _ h⟩
  let o : Orientation G := ⟨isEmptyElim, fun e => isEmptyElim e⟩
  apply (starDecomposition_iff_orientation (G := G) k).mpr
  exact ⟨o, fun w => ⟨0,0,by simp [Orientation.outdegree]⟩⟩

/-- Reduce a complete bipartite graph on arbitrary finite vertex types to
the earlier cyclic theorem on two finite ordinal types. -/
private theorem starDecomposition_of_two_parts {k : ℕ} (hk : 4 ≤ k)
    (hm : G.IsCompleteMultipartite)
    (hsigma : ∀ u v, G.Adj u v → k*k ≤ G.degree u + G.degree v)
    (pivot : V) (hpos : 0 < G.degree pivot)
    (htwo : ∀ u v, G.Adj u pivot → G.Adj v pivot → ¬ G.Adj u v) :
    Nonempty (StarDecomposition G k) := by
  classical
  let A := univ.filter fun v => ¬ G.Adj v pivot
  let B := ↥((↑A : Set V)ᶜ)
  let a := A.card
  let b := Fintype.card B
  obtain ⟨_, hA, hcross⟩ := part_properties hm pivot
  have hb (w : V) : w ∉ A ↔ G.Adj w pivot := by simp [A]
  have hB (u v : B) : ¬ G.Adj u.val v.val :=
    htwo _ _ ((hb _).mp u.property) ((hb _).mp v.property)
  have hcount := (part_adjacentDegreeSum_bound pivot hpos hsigma).1
  change b = G.degree pivot at hcount
  have hb0 : 0 < b := hcount ▸ hpos
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp hb0
  have hw : G.degree w.val ≤ a := by
    rw [← G.card_neighborFinset_eq_degree]
    apply card_le_card
    intro z hz
    by_contra hn
    exact hB w ⟨z,hn⟩ ((G.mem_neighborFinset _ _).mp hz)
  have hsum := hsigma w.val pivot ((hb _).mp w.property)
  have hab : k*k-1 ≤ a+b := by omega
  let f : Fin a ⊕ Fin b ≃ V :=
    (Equiv.sumCongr A.equivFin (Fintype.equivFin B)).symm.trans (Equiv.Set.sumCompl (↑A : Set V))
  have hfL (i : Fin a) : f (.inl i) = (A.equivFin.symm i).val := by
    rfl
  have hfR (i : Fin b) : f (.inr i) = ((Fintype.equivFin B).symm i).val := by
    rfl
  have hf (u v : Fin a ⊕ Fin b) :
      G.Adj (f u) (f v) ↔ (completeBipartiteGraph (Fin a) (Fin b)).Adj u v := by
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        rw [hfL, hfL]
        simpa [completeBipartiteGraph_adj] using
          hA _ _ (A.equivFin.symm i).property (A.equivFin.symm j).property
      | inr j =>
        rw [hfL, hfR]
        simpa [completeBipartiteGraph_adj] using
          hcross _ _ (A.equivFin.symm i).property ((Fintype.equivFin B).symm j).property
    | inr i =>
      cases v with
      | inl j =>
        rw [hfR, hfL]
        simpa [completeBipartiteGraph_adj] using
          (hcross _ _ (A.equivFin.symm j).property ((Fintype.equivFin B).symm i).property).symm
      | inr j =>
        rw [hfR, hfR]
        simpa [completeBipartiteGraph_adj] using
          hB ((Fintype.equivFin B).symm i) ((Fintype.equivFin B).symm j)
  apply starDecomposition_transport f hf
  by_cases hba : b ≤ a
  · exact starDecomposition_completeBipartite hk hba hab
  · apply starDecomposition_transport (G := completeBipartiteGraph (Fin b) (Fin a)) (Equiv.sumComm (Fin b) (Fin a))
      (fun u v => by cases u <;> cases v <;> simp [completeBipartiteGraph_adj])
    exact starDecomposition_completeBipartite hk (by omega) (by omega)

/-- The entire large-part branch, including the bipartite exceptional case. -/
private theorem starDecomposition_of_part_near_conductor {k : ℕ} (hk : 4 ≤ k)
    (hm : G.IsCompleteMultipartite)
    (hsigma : ∀ u v, G.Adj u v → k*k ≤ G.degree u + G.degree v)
    (pivot : V) (hpos : 0 < G.degree pivot)
    (hsize : k*(k-1)-k ≤ (univ.filter fun v => ¬ G.Adj v pivot).card) :
    Nonempty (StarDecomposition G k) := by
  set a := (univ.filter fun v => ¬ G.Adj v pivot).card with ha
  set C := k*(k-1)
  change C-k ≤ a at hsize
  by_cases hge : C ≤ a
  · exact starDecomposition_of_largePart (by omega) hm pivot hge
  by_cases hlast : a = C-1
  · by_cases hEdge : ∃ u v, G.Adj u pivot ∧ G.Adj v pivot ∧ G.Adj u v
    · exact starDecomposition_of_largePart_exceptional hk hm hsigma pivot hlast hEdge
    · exact starDecomposition_of_two_parts hk hm hsigma pivot hpos
        (fun u v hu hv h => hEdge ⟨u,v,hu,hv,h⟩)
  · exact starDecomposition_of_largePart_parity hk hm hsigma pivot hpos hsize (by omega)

/-- For `k ≥ 9`, Lee's conclusion holds when the graph has a vertex of
degree below `2k`. This includes the edgeless case. -/
private theorem starDecomposition_of_lowDegree {k : ℕ} (hk : 9 ≤ k)
    (hm : G.IsCompleteMultipartite)
    (hsigma : ∀ u v, G.Adj u v → k*k ≤ G.degree u + G.degree v)
    (pivot : V) (hhi : G.degree pivot < 2*k) :
    Nonempty (StarDecomposition G k) := by
  classical
  by_cases hpos : 0 < G.degree pivot
  swap
  · have hIso := (G.degree_eq_zero pivot).mp (by omega)
    exact starDecomposition_of_edgeless k (fun u v h => by
      rcases multipartite_dominating_pair hm h pivot with h' | h'
      · exact hIso _ h'
      · exact hIso _ h')
  by_cases hlo : k+1 ≤ G.degree pivot
  · exact starDecomposition_of_lowDegree_cyclic hk hm hsigma pivot hlo hhi
  let A := univ.filter fun v => ¬ G.Adj v pivot
  let B := ↥((↑A : Set V)ᶜ)
  set C := k*(k-1) with hCd
  have hC : C+k = k*k := by
    rw [show C+k = k*((k-1)+1) by simp [hCd, Nat.mul_add]]
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega)]
  have ⟨hc,has⟩ := part_adjacentDegreeSum_bound pivot hpos hsigma
  change Fintype.card B = G.degree pivot at hc
  change k*k ≤ A.card+2*Fintype.card B-1 at has
  apply starDecomposition_of_part_near_conductor (by omega) hm hsigma pivot hpos
  change C-k ≤ A.card
  omega


end D5.S3.Combinatorics.Graph.StarDecompositions

end

section

namespace D5.S3.Combinatorics.Graph.StarDecompositions

universe u

/-- The exact affirmative answer sought in Lee's Question 6(i). -/
def LeeQuestion6i : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    4 ≤ k →
    G.IsCompleteMultipartite →
    (∀ u v, G.Adj u v → k * k ≤ G.degree u + G.degree v) →
    Nonempty (StarDecomposition G k)


end D5.S3.Combinatorics.Graph.StarDecompositions

end

section

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.StarDecompositions
namespace Finite

private theorem part_le_first {n : ℕ} (parts : Fin (n + 1) → ℕ)
    (hsort : (List.ofFn parts).Pairwise (· ≥ ·)) (i : Fin (n + 1)) :
    parts i ≤ parts 0 := by
  rcases lt_or_eq_of_le (Fin.zero_le i) with hi | rfl
  · exact List.pairwise_ofFn.mp hsort hi
  · rfl

private theorem card_nonNeighbors_eq_part {n : ℕ} (parts : Fin n → ℕ)
    (v : Σ i, Fin (parts i)) :
    (univ.filter fun w => ¬ (multipartite parts).Adj w v).card = parts v.1 := by
  classical
  let G := multipartite parts
  have hfilter : (univ.filter fun w => ¬ G.Adj w v) = (G.neighborFinset v)ᶜ := by
    ext w
    simp [G.adj_comm]
  have hcard : Fintype.card (Σ i, Fin (parts i)) = (List.ofFn parts).sum := by
    rw [Fintype.card_sigma, Fin.sum_ofFn]
    simp
  have hle : parts v.1 ≤ (List.ofFn parts).sum :=
    List.le_sum_of_mem (List.mem_ofFn.mpr ⟨v.1, rfl⟩)
  rw [hfilter, card_compl, G.card_neighborFinset_eq_degree, hcard, degree_eq_order_sub_part]
  omega

/-- With every part below size eight, order at least sixteen gives degree at least nine.
If no vertex can be deleted and restored, every degree is the only gap at or above
nine, namely eleven. Three or more equal parts of size `N - 11` rule that out. -/
private theorem small_order_or_decompose {n : ℕ} (parts : Fin (n + 3) → ℕ)
    (hsort : (List.ofFn parts).Pairwise (· ≥ ·))
    (hsmall : parts 0 < 8)
    (smaller : ∀ v : Σ i, Fin (parts i),
      Threshold ((multipartite parts).induce {w | w ≠ v}) 16 →
        Nonempty (StarDecomposition ((multipartite parts).induce {w | w ≠ v}) 4))
    (hpos : ∀ i, 0 < parts i) :
    (List.ofFn parts).sum ≤ 15 ∨ Nonempty (StarDecomposition (multipartite parts) 4) := by
  classical
  let N := (List.ofFn parts).sum
  by_cases hN : N ≤ 15
  · exact Or.inl hN
  have hdegree (v : Σ i, Fin (parts i)) : 9 ≤ (multipartite parts).degree v := by
    rw [degree_eq_order_sub_part]
    have h := part_le_first parts hsort v.1
    change 9 ≤ N - parts v.1
    omega
  by_cases hallowed : ∃ v, StarScore 4 ((multipartite parts).degree v)
  · right
    obtain ⟨v, hv⟩ := hallowed
    apply starDecomposition_of_deleteVertex v hv
    apply smaller v
    intro u w huw
    apply deleteVertex_adjacentDegreeSum (bound := 16) v _ huw
    intro x y _
    have hx := hdegree x
    have hy := hdegree y
    omega
  · have hflat (i : Fin (n + 3)) : parts i = N - 11 := by
      let v : Σ j, Fin (parts j) := ⟨i, 0, hpos i⟩
      have hlo := hdegree v
      have hg : ¬ ((multipartite parts).degree v % 4 ≤ (multipartite parts).degree v / 4) :=
        fun h => hallowed ⟨v, (starScore_iff_mod_le_div (by decide)).mpr h⟩
      have hd : (multipartite parts).degree v = 11 := by omega
      rw [degree_eq_order_sub_part] at hd
      change N - parts i = 11 at hd
      omega
    have htotal : N = (n + 3) * (N - 11) := calc
      N = ∑ i, parts i := Fin.sum_ofFn parts
      _ = (n + 3) * (N - 11) := by simp_rw [hflat]; simp
    have hthree := Nat.mul_le_mul_right (N - 11) (show 3 ≤ n + 3 by omega)
    have h16 : N = 16 := by omega
    rw [h16] at htotal
    omega

private theorem decompose_three_or_more {n k : ℕ} (parts : Fin (n + 3) → ℕ)
    (hk : 4 ≤ k) (hpos : ∀ i, 0 < parts i)
    (hsort : (List.ofFn parts).Pairwise (· ≥ ·))
    (ht : Threshold (multipartite parts) (k * k))
    (smaller : ∀ v : Σ i, Fin (parts i),
      Threshold ((multipartite parts).induce {w | w ≠ v}) (k * k) →
        Nonempty (StarDecomposition ((multipartite parts).induce {w | w ≠ v}) k)) :
    Nonempty (StarDecomposition (multipartite parts) k) := by
  classical
  let G := multipartite parts
  have hm : G.IsCompleteMultipartite := SimpleGraph.completeMultipartiteGraph.isCompleteMultipartite _
  let pivot : Σ i, Fin (parts i) := ⟨0, 0, hpos 0⟩
  let other : Σ i, Fin (parts i) := ⟨1, 0, hpos 1⟩
  have hAdj : G.Adj pivot other := by
    change (0 : Fin (n + 3)) ≠ 1
    exact Fin.ne_of_val_ne (by simp)
  have hp : 0 < G.degree pivot := hAdj.degree_pos_left
  by_cases hlarge : k * (k - 1) - k ≤ parts 0
  · apply starDecomposition_of_part_near_conductor hk hm ht pivot hp
    rwa [card_nonNeighbors_eq_part]
  by_cases heq : k = 4
  · subst k
    have hs : parts 0 < 8 := by omega
    rcases small_order_or_decompose parts hsort hs smaller hpos with horder | hdone
    · exact bounded_decomposition parts hk (by decide) hpos hsort ht
        (by simpa only [ite_true] using ⟨horder, show parts 0 < 12 by omega⟩) smaller
    · exact hdone
  have hk₅ : 5 ≤ k := by omega
  by_cases hhigh : 2 * k ≤ G.degree pivot
  · apply starDecomposition_of_highMinDegree G hk₅ hm _
      (fun {_ _} huv => by simpa only [pow_two] using ht _ _ huv)
    intro v
    have h := part_le_first parts hsort v.1
    dsimp [G] at hhigh ⊢
    rw [degree_eq_order_sub_part] at hhigh ⊢
    change 2 * k ≤ (List.ofFn parts).sum - parts 0 at hhigh
    omega
  by_cases hk₉ : 9 ≤ k
  · exact starDecomposition_of_lowDegree hk₉ hm ht pivot (Nat.lt_of_not_ge hhigh)
  apply bounded_decomposition parts hk (by omega) hpos hsort ht _ smaller
  let tail := ((List.ofFn parts).drop 1).sum
  have hsplit : (List.ofFn parts).sum = parts 0 + tail := by
    conv_lhs => rw [List.ofFn_succ]
    simp [tail, List.ofFn_succ]
  have htail : G.degree pivot = tail := by
    rw [degree_eq_order_sub_part, hsplit]
    simp [pivot]
  have hother : G.degree other ≤ parts 0 + tail - 1 := by
    rw [degree_eq_order_sub_part, hsplit]
    have h := hpos 1
    change _ - parts 1 ≤ _
    omega
  have hsum := ht pivot other hAdj
  change k * k ≤ G.degree pivot + G.degree other at hsum
  rw [htail] at hsum hhigh
  have hk₁ : k * (k - 1) + k = k * k := by
    rw [← Nat.mul_succ, show (k - 1).succ = k by omega]
  have hk₂ : k * (k - 2) + k = k * (k - 1) := by
    rw [← Nat.mul_succ, show (k - 2).succ = k - 1 by omega]
  simp only [heq, ite_false]
  change k < tail ∧ tail < 2 * k ∧ parts 0 < k * (k - 2)
  omega

private theorem decompose_via_sorted_model {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hm : G.IsCompleteMultipartite)
    (ht : Threshold G (k * k))
    (solve : ∀ {n : ℕ} (parts : Fin n → ℕ), (∀ i, 0 < parts i) →
      (List.ofFn parts).Pairwise (· ≥ ·) →
      Fintype.card (Σ i, Fin (parts i)) = Fintype.card V →
      Threshold (multipartite parts) (k * k) →
      Nonempty (StarDecomposition (multipartite parts) k)) :
    Nonempty (StarDecomposition G k) := by
  classical
  obtain ⟨n, parts, hpos, hsort, ⟨e⟩⟩ := exists_sorted_multipartite_model hm
  apply starDecomposition_transport e.symm.toEquiv (fun _ _ => e.symm.map_rel_iff)
  apply solve parts hpos hsort (Fintype.card_congr e.symm.toEquiv)
  intro a b hab
  simpa only [e.symm.degree_eq] using ht (e.symm a) (e.symm b) (e.symm.map_rel_iff.mpr hab)

end Finite

open D5.S3.Combinatorics.Graph.StarDecompositions.Finite

/-- Juho Lee, arXiv:2611.24973v1, Question 6(i). -/
theorem leeQuestion6i : LeeQuestion6i.{u} := by
  classical
  intro V _ G _ k hk hm ht
  -- The sorted model has vertices in Type 0, and vertex deletion stays in Type 0.
  let AtOrder (N : ℕ) := ∀ (W : Type) [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj], Fintype.card W = N → H.IsCompleteMultipartite →
      Threshold H (k * k) → Nonempty (StarDecomposition H k)
  have allOrders (N : ℕ) : AtOrder N := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro W _ H _ hW hmulti hthreshold
      apply decompose_via_sorted_model hmulti hthreshold
      intro n parts hpos hsort hmodel ht'
      rcases n with _ | _ | _ | n
      · exact starDecomposition_of_edgeless k (fun a => Fin.elim0 a.1)
      · apply starDecomposition_of_edgeless k
        intro a b h
        exact h ((Fin.eq_zero a.1).trans (Fin.eq_zero b.1).symm)
      · let pivot : Σ i, Fin (parts i) := ⟨0, 0, hpos 0⟩
        let other : Σ i, Fin (parts i) := ⟨1, 0, hpos 1⟩
        have hadj : (multipartite parts).Adj pivot other := by
          change (0 : Fin 2) ≠ 1
          decide
        apply starDecomposition_of_two_parts hk
          (SimpleGraph.completeMultipartiteGraph.isCompleteMultipartite _) ht' pivot
          hadj.degree_pos_left
        intro a b ha hb hab
        exact hab ((Fin.eq_one_of_ne_zero a.1 ha).trans (Fin.eq_one_of_ne_zero b.1 hb).symm)
      · apply decompose_three_or_more parts hk hpos hsort ht'
        intro v hdel
        let W' := {w : (Σ i, Fin (parts i)) // w ≠ v}
        have hlt : Fintype.card W' < N := calc
          Fintype.card W' < Fintype.card (Σ i, Fin (parts i)) :=
            Fintype.card_subtype_lt (x := v) (not_not_intro rfl)
          _ = N := hmodel.trans hW
        exact ih _ hlt W' _ rfl
          ((SimpleGraph.completeMultipartiteGraph.isCompleteMultipartite _).induce) hdel
  apply decompose_via_sorted_model hm ht
  intro n parts _ _ _ hthreshold
  exact allOrders _ _ (multipartite parts) rfl
    (SimpleGraph.completeMultipartiteGraph.isCompleteMultipartite _) hthreshold


end D5.S3.Combinatorics.Graph.StarDecompositions

end

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions.Finite

/-- The part sizes in Lee's arXiv:2611.24973v1, Proposition 4.6. -/
def sharpnessParts (k : ℕ) : Fin 3 → ℕ := ![k * (k - 1) - 1, k - 2, 1]

/-- The published tripartite example attains minimum adjacent degree sum
`k * k - 1` and has no decomposition of the required kind. -/
theorem sharpness_tripartite {k : ℕ} (hk : 3 ≤ k) :
    Threshold (multipartite (sharpnessParts k)) (k * k - 1) ∧
      (∃ a b, (multipartite (sharpnessParts k)).Adj a b ∧
        (multipartite (sharpnessParts k)).degree a +
          (multipartite (sharpnessParts k)).degree b = k * k - 1) ∧
      ¬ Nonempty (StarDecomposition (multipartite (sharpnessParts k)) k) := by
  classical
  let L := k * (k - 1) - 1
  let parts := sharpnessParts k
  let V := Σ i, Fin (parts i)
  let G := multipartite parts
  change Threshold G (k * k - 1) ∧
    (∃ a b, G.Adj a b ∧ G.degree a + G.degree b = k * k - 1) ∧
    ¬ Nonempty (StarDecomposition G k)
  have hC : k * (k - 1) + k = k * k := by
    rw [← Nat.mul_succ, show (k - 1).succ = k by omega]
  have hprev : (k - 2) * k + k = k * (k - 1) := by
    rw [Nat.mul_comm (k - 2), ← Nat.mul_succ, show (k - 2).succ = k - 1 by omega]
  have hrep : L = (k - 1) + (k - 2) * k := by omega
  have hmul : k ≤ (k - 2) * k := by
    simpa only [one_mul] using Nat.mul_le_mul_right k (by omega : 1 ≤ k - 2)
  have hgap : ¬ StarScore k L := by
    rw [starScore_iff_mod_le_div (by omega), hrep,
      Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by omega),
      Nat.mod_eq_of_lt (by omega : k - 1 < k), Nat.div_eq_of_lt (by omega : k - 1 < k)]
    omega
  have hlist : List.ofFn parts = [L, k - 2, 1] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    rfl
  have hsort : (List.ofFn parts).Pairwise (· ≥ ·) := by
    rw [hlist]
    have hL : k - 2 ≤ L := by omega
    have hk2 : 1 ≤ k - 2 := by omega
    simp [List.pairwise_cons, hL, hk2, hk2.trans hL]
  have hmin : degreeSum (List.ofFn parts) = k * k - 1 := by
    simp only [hlist, degreeSum, List.sum_cons, List.sum_nil, List.drop_succ_cons,
      List.drop_zero, Nat.add_zero]
    omega
  have ha (a : V) (h : a.1 = 0) : G.degree a = k - 1 := by
    rw [degree_eq_order_sub_part, hlist, h]
    change L + (k - 2 + (1 + 0)) - L = k - 1
    omega
  have hb (b : V) (h : b.1 = 1) : G.degree b = L + 1 := by
    rw [degree_eq_order_sub_part, hlist, h]
    change L + (k - 2 + (1 + 0)) - (k - 2) = L + 1
    omega
  let a : V := ⟨0, 0, by change 0 < L; omega⟩
  let b : V := ⟨1, 0, by change 0 < k - 2; omega⟩
  let z : V := ⟨2, 0, by change 0 < 1; omega⟩
  refine ⟨(threshold_iff_degreeSum parts hsort (by change 0 < k - 2; omega)).mpr hmin.ge,
    ⟨a, b, by change (0 : Fin 3) ≠ 1; decide, ?_⟩, ?_⟩
  · rw [ha a rfl, hb b rfl]
    omega
  intro hs
  obtain ⟨o, ho⟩ := (starDecomposition_iff_orientation (G := G) k).mp hs
  have card_arcs_le (v : V) : o.outdegree v ≤ G.degree v := by
    rw [o.outdegree_eq_card_arcs, ← G.card_neighborFinset_eq_degree]
    exact card_le_card fun w hw => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hw).2.choose
  have no_arc_from_a (v w : V) (hv : v.1 = 0) : ¬ o.Arc v w := by
    intro harc
    have hcap := (card_arcs_le v).trans_eq (ha v hv)
    have hpos : 0 < o.outdegree v := by
      rw [o.outdegree_eq_card_arcs]
      exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, harc⟩⟩
    have hsmall := (starScore_iff_mod_le_div (by omega)).mp (ho v)
    rw [Nat.mod_eq_of_lt (by omega : o.outdegree v < k),
      Nat.div_eq_of_lt (by omega : o.outdegree v < k)] at hsmall
    omega
  have into_a (v w : V) (hv : v.1 ≠ 0) (hw : w.1 = 0) : o.Arc v w :=
    (o.arc_xor (show G.Adj v w from fun h => hv (h.trans hw))).mpr (no_arc_from_a w v hw)
  have outdegree_of_only_a (v : V) (h : ∀ w, o.Arc v w ↔ w.1 = 0) : o.outdegree v = L := by
    let e : Fin (parts 0) ↪ V := ⟨fun i => ⟨0, i⟩, fun i j h => by
      cases h
      rfl⟩
    have hf : (univ.filter (o.Arc v)) = univ.map e := by
      ext w
      simp only [mem_filter, mem_univ, true_and, h, mem_map]
      rcases w with ⟨i, w⟩
      constructor
      · intro hi
        have hi0 : i = 0 := hi
        subst i
        exact ⟨w, rfl⟩
      · rintro ⟨j, hj⟩
        exact (congrArg Sigma.fst hj).symm
    rw [o.outdegree_eq_card_arcs, hf, card_map, card_univ, Fintype.card_fin]
    rfl
  have part_two_unique (w : V) (hw : w.1 = 2) : w = z := by
    rcases w with ⟨i, w⟩
    change i = 2 at hw
    subst i
    have hz : w = z.2 := Fin.eq_zero w
    exact congrArg (fun j => Sigma.mk (β := fun i => Fin (parts i)) 2 j) hz
  have part_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    simp only [Fin.ext_iff]
    omega
  have b_to_z (v : V) (hv : v.1 = 1) : o.Arc v z := by
    by_contra hn
    apply hgap
    suffices h : ∀ w, o.Arc v w ↔ w.1 = 0 by
      simpa only [outdegree_of_only_a v h] using ho v
    intro w
    refine ⟨fun aw => ?_, into_a v w (by simp [hv])⟩
    rcases part_cases w.1 with h | h | h
    · exact h
    · exact (aw.choose (hv.trans h.symm)).elim
    · exact (hn (part_two_unique w h ▸ aw)).elim
  apply hgap
  suffices h : ∀ w, o.Arc z w ↔ w.1 = 0 by
    simpa only [outdegree_of_only_a z h] using ho z
  intro w
  refine ⟨fun aw => ?_, into_a z w (by change (2 : Fin 3) ≠ 0; decide)⟩
  rcases part_cases w.1 with h | h | h
  · exact h
  · have hz : z.1 ≠ w.1 := by simp [z, h]
    exact ((o.arc_xor hz).mp aw (b_to_z w h)).elim
  · exact (aw.choose (show z.1 = w.1 from h.symm)).elim


end D5.S3.Combinatorics.Graph.StarDecompositions.Finite

end

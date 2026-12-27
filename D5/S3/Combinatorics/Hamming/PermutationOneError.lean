/- GID: D5/S3/Combinatorics/Hamming/PermutationOneError
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/PermutationOneError
   mirror-E: none(waiver:symbolic-finite-matching)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming, mathlib/module/Mathlib.Combinatorics.Hall.Basic]
   utility: none
   digest: The exact number of distinct one-error reports in a finite permutation family. -/

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.InformationTheory.Hamming
import Mathlib.GroupTheory.Perm.Cycle.Type

open Equiv Finset
open scoped BigOperators

noncomputable section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Hamming.PermutationOneError

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem hamming_support (p q : Perm I) :
    hammingDist (p : I → I) (q : I → I) = (p⁻¹ * q).support.card := by
  unfold hammingDist
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Perm.mem_support, Perm.mul_apply]
  change p i ≠ q i ↔ p.symm (q i) ≠ i
  exact not_congr ⟨fun h => p.symm_apply_eq.mpr h.symm,
    fun h => (p.symm_apply_eq.mp h).symm⟩

private theorem two_le {p q : Perm I} (hne : p ≠ q) :
    2 ≤ hammingDist (p : I → I) (q : I → I) := by
  rw [hamming_support]
  apply Perm.two_le_card_support_of_ne_one
  exact fun h => hne (inv_mul_eq_one.mp h)

private theorem sign_ne_of_dist_two {p q : Perm I}
    (h : hammingDist (p : I → I) (q : I → I) = 2) :
    p.sign ≠ q.sign := by
  have hs : (p⁻¹ * q).IsSwap := Perm.card_support_eq_two.mp ((hamming_support p q).symm.trans h)
  obtain ⟨i, j, hij, hp⟩ := hs
  intro eq
  have hsign := congrArg Perm.sign hp
  rw [map_mul, map_inv, eq, inv_mul_cancel, Perm.sign_swap hij] at hsign
  exact (by decide : (1 : ℤˣ) ≠ -1) hsign

private theorem dist_two_of_common {p q : Perm I} (hne : p ≠ q) (r : I → I)
    (hp : hammingDist r (p : I → I) ≤ 1) (hq : hammingDist r (q : I → I) ≤ 1) :
    hammingDist (p : I → I) (q : I → I) = 2 := by
  have h := (hammingDist_triangle_left p q r).trans (add_le_add hp hq)
  exact le_antisymm h (two_le hne)

private theorem pair_report {p q : Perm I} (h : hammingDist (p : I → I) (q : I → I) = 2) :
    ∃ r : I → I, hammingDist r (p : I → I) ≤ 1 ∧ hammingDist r (q : I → I) ≤ 1 := by
  classical
  obtain ⟨i, j, hn, hij⟩ := card_eq_two.mp h
  let r (a : I) := if a = i then q a else p a
  refine ⟨r, ?_, ?_⟩
  · unfold hammingDist
    calc
      _ ≤ ({i} : Finset I).card := card_le_card (fun a ha => by
        have ha := (mem_filter.mp ha).2
        by_contra hn
        have hai : a ≠ i := by simpa using hn
        exact ha (by simp [r, hai]))
      _ = 1 := card_singleton i
  · unfold hammingDist
    calc
      _ ≤ ({j} : Finset I).card := card_le_card (fun a ha => by
        have ha := (mem_filter.mp ha).2
        have hi : a ≠ i := fun eq => ha (by simp [r, eq])
        have hpq : p a ≠ q a := by simpa [r, hi] using ha
        have hmem : a ∈ (univ.filter fun a => p a ≠ q a) := mem_filter.mpr ⟨mem_univ _, hpq⟩
        simpa [hij, hi] using hmem)
      _ = 1 := card_singleton j

-- Pad the right side by the maximum Hall deficiency and keep the original edges.
private theorem bipartite_witnesses {L R : Type*} [Fintype L] [Fintype R] (edge : L → R → Prop) :
    ∃ (S : Finset L) (matchRight : S ↪ R) (A : Finset L) (B : Finset R),
      (∀ v : S, edge v (matchRight v)) ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬edge a b) ∧
      Fintype.card L + Fintype.card R ≤ S.card + (A.card + B.card) := by
  classical
  let neighbors (A : Finset L) : Finset R := univ.filter fun r => ∃ a ∈ A, edge a r
  let deficiency (A : Finset L) := A.card - (neighbors A).card
  let d := (univ : Finset L).powerset.sup deficiency
  have hd (A : Finset L) : deficiency A ≤ d :=
    le_sup (f := deficiency) (mem_powerset.mpr (subset_univ A))
  have hne : ((univ : Finset L).powerset).Nonempty := ⟨∅, by simp⟩
  obtain ⟨A, hA, hle⟩ : ∃ A : Finset L, d = deficiency A ∧
      (neighbors A).card ≤ A.card := by
    by_cases hz : d = 0
    · exact ⟨∅, by simp [hz, deficiency], by simp [neighbors]⟩
    · obtain ⟨C, _, hEq⟩ := exists_mem_eq_sup _ hne deficiency
      exact ⟨C, hEq, by
        by_contra! hlt
        exact hz (hEq.trans (Nat.sub_eq_zero_of_le hlt.le))⟩
  let extended (l : L) (z : R ⊕ Fin d) : Prop := z.elim (edge l) (fun _ => True)
  have padded := (Fintype.all_card_le_filter_rel_iff_exists_injective extended).mp
  obtain ⟨g, hg, hallowed⟩ := padded (by
    intro T
    by_cases hT : T.Nonempty
    · have hset : (univ.filter fun z => ∃ a ∈ T, extended a z) =
          (neighbors T).disjSum (univ : Finset (Fin d)) := by
        ext z
        cases z <;> simp [extended, neighbors, Finset.nonempty_def.mp hT]
      rw [hset, card_disjSum, card_univ, Fintype.card_fin]
      have := hd T
      dsimp [deficiency] at this
      omega
    · simp [not_nonempty_iff_eq_empty.mp hT])
  let S : Finset L := univ.filter fun l => ∃ r, g l = Sum.inl r
  have hgLeft (l : S) : ∃ r, g l = Sum.inl r := (mem_filter.mp l.property).2
  let matchRight : S ↪ R :=
    ⟨fun l => (hgLeft l).choose, fun l l' h => Subtype.ext (hg
      ((hgLeft l).choose_spec.trans (congrArg Sum.inl h |>.trans (hgLeft l').choose_spec.symm)))⟩
  have hrest (l : (Sᶜ : Finset L)) : ∃ z, g l = Sum.inr z := by
    have hl : ¬∃ r, g l = Sum.inl r := by simpa [S] using l.property
    cases he : g l with
    | inl r => exact (hl ⟨r, he⟩).elim
    | inr z => exact ⟨z, rfl⟩
  have hS : Fintype.card L ≤ S.card + d := by
    have hc := Fintype.card_le_of_injective (fun l : (Sᶜ : Finset L) => (hrest l).choose) (by
      intro l l' h
      exact Subtype.ext (hg ((hrest l).choose_spec.trans
        (congrArg Sum.inr h |>.trans (hrest l').choose_spec.symm))))
    rw [Fintype.card_coe, Fintype.card_fin] at hc
    rw [← card_add_card_compl S]
    omega
  refine ⟨S, matchRight, A, (neighbors A)ᶜ, ?_, ?_, ?_⟩
  · intro l
    have h := hallowed l
    rw [(hgLeft l).choose_spec] at h
    exact h
  · intro a ha b hb hab
    exact (mem_compl.mp hb) (mem_filter.mpr ⟨mem_univ _, a, ha, hab⟩)
  · have h := card_add_card_compl (neighbors A)
    dsimp [deficiency] at hA
    omega


/-- The graph of pairs of distinct permutations that differ in two positions. -/
def distanceTwo (S : Finset (Perm I)) : SimpleGraph S where
  Adj p q := hammingDist (p.val : I → I) (q.val : I → I) = 2
  symm := ⟨fun _ _ h => (hammingDist_comm ..).trans h⟩
  loopless := ⟨fun p h => by simp at h⟩

variable {S : Finset (Perm I)}

private theorem positive_exactly_one {p q : S} (h : (distanceTwo S).Adj p q) :
    (p.val.sign = 1 ∧ q.val.sign ≠ 1) ∨ (q.val.sign = 1 ∧ p.val.sign ≠ 1) := by
  have hsign := sign_ne_of_dist_two h
  rcases Int.units_eq_one_or p.val.sign with hp | hp <;>
    rcases Int.units_eq_one_or q.val.sign with hq | hq <;>
      simp_all

private def positiveToEdge {M : (distanceTwo S).Subgraph} (hM : M.IsMatching)
    (p : {p : S // p ∈ M.verts ∧ p.val.sign = 1}) : M.edgeSet :=
  hM.toEdge ⟨p.val, p.property.1⟩

-- An edge has a unique positive endpoint, and a matched endpoint has a unique edge.
private theorem positiveToEdge_bijective {M : (distanceTwo S).Subgraph} (hM : M.IsMatching) :
    Function.Bijective (positiveToEdge hM) := by
  constructor
  · intro p q h
    have hmem : q.val ∈ (positiveToEdge hM p).val := h.symm ▸ hM.mem_coe_toEdge q.property.1
    let r := (hM p.property.1).choose
    have edge : M.Adj p.val r := (hM p.property.1).choose_spec.1
    have heq : (positiveToEdge hM p).val = s(p.val, r) :=
      congrArg Subtype.val (hM.toEdge_eq_of_adj edge)
    rw [heq, Sym2.mem_iff] at hmem
    apply Subtype.ext
    rcases hmem with hp | hr
    · exact hp.symm
    · have hadj := M.adj_sub edge
      exact (sign_ne_of_dist_two hadj (p.property.2.trans (hr ▸ q.property.2).symm)).elim
  · rintro ⟨⟨p, q⟩, h⟩
    have edge : M.Adj p q := h
    rcases positive_exactly_one (M.adj_sub edge) with ⟨hp, _⟩ | ⟨hq, _⟩
    · exact ⟨⟨p, edge.fst_mem, hp⟩, hM.toEdge_eq_of_adj edge⟩
    · refine ⟨⟨q, edge.snd_mem, hq⟩, ?_⟩
      apply Subtype.ext
      exact (congrArg Subtype.val (hM.toEdge_eq_of_adj edge.symm)).trans Sym2.eq_swap

/-- Choose one radius-one answer for each permutation in the family. -/
def IsReport (S : Finset (Perm I)) (report : S → I → I) : Prop :=
  ∀ p : S, hammingDist (report p) (p.val : I → I) ≤ 1

private theorem independent_le_report {report : S → I → I} (hr : IsReport S report)
    {T : Finset S} (hT : (distanceTwo S).IsIndepSet T) :
    T.card ≤ (univ.image report).card := by
  classical
  apply card_le_card_of_injOn report (fun p _ => mem_image_of_mem report (mem_univ p))
  intro p hp q hq heq
  by_contra hne
  have hd := dist_two_of_common (fun h => hne (Subtype.ext h)) (report p) (hr p)
    (heq.symm ▸ hr q)
  exact hT hp hq hne hd

private theorem edge_report {M : (distanceTwo S).Subgraph} (e : M.edgeSet) :
    ∃ r : I → I, ∀ p ∈ e.val, hammingDist r (p.val : I → I) ≤ 1 := by
  obtain ⟨⟨p, q⟩, hpq⟩ := e
  have edge : M.Adj p q := hpq
  obtain ⟨r, hp, hq⟩ := pair_report (M.adj_sub edge)
  refine ⟨r, fun v hv => ?_⟩
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact hp
  · exact hq

private theorem card_positiveToEdge {M : (distanceTwo S).Subgraph} (hM : M.IsMatching) :
    Nat.card {p : S // p ∈ M.verts ∧ p.val.sign = 1} = Nat.card M.edgeSet :=
  Nat.card_congr (Equiv.ofBijective (positiveToEdge hM) (positiveToEdge_bijective hM))

private theorem report_of_matching {M : (distanceTwo S).Subgraph} (hM : M.IsMatching) :
    Nat.card M.edgeSet ≤ S.card ∧ ∃ report : S → I → I, IsReport S report ∧
      (univ.image report).card ≤ S.card - Nat.card M.edgeSet := by
  classical
  let Q : Finset S := univ.filter fun p => p ∈ M.verts ∧ p.val.sign = 1
  let qEquiv : Q ≃ {p : S // p ∈ M.verts ∧ p.val.sign = 1} :=
    Equiv.subtypeEquivRight (fun p => by simp [Q])
  have hQ : Q.card = Nat.card M.edgeSet := by
    rw [← card_positiveToEdge hM, ← Nat.card_congr qEquiv, Nat.card_eq_fintype_card,
      Fintype.card_coe]
  refine ⟨hQ ▸ (card_le_univ Q).trans_eq (Fintype.card_coe S), ?_⟩
  let answer (e : M.edgeSet) := (edge_report e).choose
  let report (p : S) := if h : p ∈ M.verts then answer (hM.toEdge ⟨p, h⟩) else p.val
  refine ⟨report, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ M.verts
    · simpa [report, hp, answer] using (edge_report (hM.toEdge ⟨p, hp⟩)).choose_spec
        p (hM.mem_coe_toEdge hp)
    · simp [report, hp]
  -- Removing the positive endpoint of each matched edge leaves the same report image.
  have hsame : univ.image report = (Qᶜ : Finset S).image report := by
    ext r
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨p, rfl⟩
      by_cases hp : p ∈ Q
      · have hp' : p ∈ M.verts ∧ p.val.sign = 1 := (qEquiv ⟨p, hp⟩).property
        obtain ⟨q, edge, -⟩ := hM hp'.1
        have hq : q ∈ (Qᶜ : Finset S) := by
          refine mem_compl.mpr ?_
          intro hq
          have hq' : q.val.sign = 1 := (qEquiv ⟨q, hq⟩).property.2
          exact sign_ne_of_dist_two (M.adj_sub edge) (hp'.2.trans hq'.symm)
        refine ⟨q, hq, ?_⟩
        simp only [report, edge.fst_mem, edge.snd_mem, dite_true]
        exact congrArg answer (hM.toEdge_eq_toEdge_of_adj edge).symm
      · exact ⟨p, mem_compl.mpr hp, rfl⟩
    · rintro ⟨p, _, rfl⟩
      exact ⟨p, rfl⟩
  rw [hsame]
  refine card_image_le.trans ?_
  simp [card_compl, hQ]

private theorem matching_independent (S : Finset (Perm I)) :
    ∃ (M : (distanceTwo S).Subgraph) (T : Finset S),
      M.IsMatching ∧ (distanceTwo S).IsIndepSet T ∧
      S.card ≤ Nat.card M.edgeSet + T.card := by
  classical
  let P : Set S := {p | p.val.sign = 1}
  let R : Set S := Pᶜ
  let adjacent (p : P) (q : R) := (distanceTwo S).Adj p.val q.val
  obtain ⟨U, pair, A, B, hpair, hab, htotal⟩ := bipartite_witnesses adjacent
  let left : U ↪ S := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  let right : U ↪ S := pair.trans (Function.Embedding.subtype _)
  have hleft (i : U) : (left i).val.sign = 1 := i.val.property
  have hright (i : U) : (right i).val.sign ≠ 1 := (pair i).property
  have hdisj : Disjoint (Set.range left) (Set.range right) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    exact hright j (h.symm ▸ hleft i)
  let assign : Set.range left ≃ Set.range right :=
    (Equiv.ofInjective left left.injective).symm.trans (Equiv.ofInjective right right.injective)
  obtain ⟨M, hverts, hM⟩ := SimpleGraph.Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
    hdisj assign (by
      intro p
      let i := (Equiv.ofInjective left left.injective).symm p
      have hp : left i = p.val := congrArg Subtype.val
        ((Equiv.ofInjective left left.injective).apply_symm_apply p)
      change (distanceTwo S).Adj p.val (right i)
      rw [← hp]
      exact hpair i)
  have hpos : {p : S | p ∈ M.verts ∧ p.val.sign = 1} = Set.range left := by
    ext p
    simp only [Set.mem_ofPred_eq, hverts, Set.mem_union]
    exact ⟨fun ⟨h, hsign⟩ => h.elim id (fun ⟨i, hi⟩ => (hright i (hi ▸ hsign)).elim),
      fun ⟨i, hi⟩ => ⟨Or.inl ⟨i, hi⟩, hi ▸ hleft i⟩⟩
  have hcard : Nat.card M.edgeSet = U.card := by
    rw [← card_positiveToEdge hM]
    change Nat.card (↥{p : S | p ∈ M.verts ∧ p.val.sign = 1}) = U.card
    rw [hpos, ← Nat.card_congr (Equiv.ofInjective left left.injective),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  let A' : Finset S := A.map (Function.Embedding.subtype _)
  let B' : Finset S := B.map (Function.Embedding.subtype _)
  have hA (p : S) (hp : p ∈ A') : ∃ h : p.val.sign = 1, (⟨p, h⟩ : P) ∈ A := by
    obtain ⟨p', hp', rfl⟩ := mem_map.mp hp
    exact ⟨p'.property, hp'⟩
  have hB (p : S) (hp : p ∈ B') : ∃ h : p.val.sign ≠ 1, (⟨p, h⟩ : R) ∈ B := by
    obtain ⟨p', hp', rfl⟩ := mem_map.mp hp
    exact ⟨p'.property, hp'⟩
  have hAB : Disjoint A' B' := Finset.disjoint_left.mpr fun p ha hb =>
    (hB p hb).choose (hA p ha).choose
  refine ⟨M, A' ∪ B', hM, ?_, ?_⟩
  · intro p hp q hq _ edge
    rcases mem_union.mp hp with ha | hb <;> rcases mem_union.mp hq with ha' | hb'
    · exact sign_ne_of_dist_two edge ((hA p ha).choose.trans (hA q ha').choose.symm)
    · exact hab _ (hA p ha).choose_spec _ (hB q hb').choose_spec edge
    · exact hab _ (hA q ha').choose_spec _ (hB p hb).choose_spec ((hammingDist_comm ..).trans edge)
    · rcases positive_exactly_one edge with ⟨hp', _⟩ | ⟨hq', _⟩
      · exact (hB p hb).choose hp'
      · exact (hB q hb').choose hq'
  · have hs : Fintype.card P + Fintype.card R = S.card := by
      rw [← Fintype.card_sum, Fintype.card_congr (Equiv.Set.sumCompl P), Fintype.card_coe]
    rw [hs] at htotal
    rw [hcard, card_union_of_disjoint hAB]
    simpa only [A', B', card_map] using htotal

/-- The matching optimum and the independence number certify the exact minimum number of
distinct radius-one reports. The optima are attained even for an empty family. -/
theorem sharp_report_count (S : Finset (Perm I)) :
    ∃ k : ℕ,
      IsGreatest {m | ∃ M : (distanceTwo S).Subgraph, M.IsMatching ∧ Nat.card M.edgeSet = m} k ∧
      IsLeast {r | ∃ f : S → I → I, IsReport S f ∧ (univ.image f).card = r} (S.card - k) ∧
      (distanceTwo S).indepNum = S.card - k := by
  classical
  obtain ⟨M, T, hM, hT, hbalance⟩ := matching_independent S
  obtain ⟨hm, f, hf, hfbound⟩ := report_of_matching hM
  have hlower := independent_le_report hf hT
  have ht : T.card = S.card - Nat.card M.edgeSet := by omega
  have hcount : (univ.image f).card = S.card - Nat.card M.edgeSet := by omega
  refine ⟨Nat.card M.edgeSet, ⟨⟨M, hM, rfl⟩, ?_⟩, ⟨⟨f, hf, hcount⟩, ?_⟩, ?_⟩
  · rintro m ⟨N, hN, rfl⟩
    obtain ⟨hn, g, hg, hgcount⟩ := report_of_matching hN
    have := independent_le_report hg hT
    change Nat.card N.edgeSet ≤ Nat.card M.edgeSet
    omega
  · rintro r ⟨g, hg, rfl⟩
    rw [← ht]
    exact independent_le_report hg hT
  · rw [← ht]
    refine le_antisymm ?_ (SimpleGraph.IsIndepSet.card_le_indepNum hT)
    obtain ⟨U, hU, hc⟩ := (distanceTwo S).exists_isNIndepSet_indepNum
    rw [← hc]
    exact (independent_le_report hf hU).trans (hcount.trans ht.symm).le

end D5.S3.Combinatorics.Hamming.PermutationOneError

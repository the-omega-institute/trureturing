/- GID: D5/S3/Combinatorics/Graph/Domination/AlternatingQuarticFactor
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/AlternatingQuarticFactor
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: An irreducible quartic domination factor has alternating Galois root action. -/

/-
admission_basis: open-problem-resolution (#36437; Proved)
exists_connected_domination_quartic_alternating:
  proof_shape: content
  escape_witness: the graph's structural domination factorization and the equality
    of its quartic factor's Galois action with the alternating group.
  Direct frozen dependencies:
    D5/S3/Combinatorics/Graph/DominatingSetAverage.domSets
    D5/S3/Combinatorics/Graph/DominatingSetAverage.mem_domSets
    D5/S3/Combinatorics/Graph/Domination/LeafSupportJoin.domPoly
    D5/S3/Factorization/Galois/LevensPascalian.sign_eq_one_of_vandermonde_sq
-/

import D5.S3.Combinatorics.Graph.Domination.LeafSupportJoin
import D5.S3.Factorization.Galois.LevensPascalian
import Mathlib.Algebra.CubicDiscriminant

/-! # An alternating quartic factor of a domination polynomial

This realizes the alternating group in the factor sense of Proposition 6.3 and the
following discussion in §6 of Cosme-Álvarez and Zenteno, *On the inverse Galois
problem for domination polynomials*, arXiv:2611.37797v1. The realization is
registered at https://github.com/the-omega-institute/trureturing/issues/36437.

Add a perfect matching within one part of the complete bipartite graph with two
parts of size four. Its dominating sets split into those meeting both parts, the
whole independent part, and sets contained in the matched part meeting both
matched edges. The resulting polynomial factors over ℚ. The quartic factor is
Eisenstein at 2 after translation by −2, and its cubic resolvent is Eisenstein at
7. The resolvent has discriminant 56² and splits in the quartic splitting field.
The root permutation action is therefore even, and transitivity on the quartic
roots and restriction to the resolvent force the group order to be divisible
by both 4 and 3.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Domination.AlternatingQuarticFactor

open Finset Polynomial
open D5.S3.Combinatorics.Graph.DominatingSetAverage (domSets mem_domSets)
open D5.S3.Combinatorics.Graph.Domination.LeafSupportJoin (domPoly)

noncomputable section

private def quartic : ℚ[X] :=
  X^4 + C 6 * X^3 + C 14 * X^2 + C 16 * X + C 10

section GraphWitness

section FinsetWeights

variable {V R : Type*} [DecidableEq V] [CommRing R]

private def nonemptyPowerset (U : Finset V) : Finset (Finset V) :=
  U.powerset.erase ∅

private theorem mem_nonemptyPowerset {U s : Finset V} :
    s ∈ nonemptyPowerset U ↔ s.Nonempty ∧ s ⊆ U := by
  rw [nonemptyPowerset, mem_erase, mem_powerset, nonempty_iff_ne_empty]

private theorem sum_nonemptyPowerset (U : Finset V) (x : R) :
    (∑ s ∈ nonemptyPowerset U, x ^ s.card) = (1 + x) ^ U.card - 1 := by
  have htotal : (∑ s ∈ U.powerset, x ^ s.card) = (1 + x) ^ U.card := by
    simpa [add_comm x (1 : R)] using Finset.sum_pow_mul_eq_add_pow x (1 : R) U
  have hsplit := sum_erase_add U.powerset (fun s : Finset V => x ^ s.card)
    (empty_mem_powerset U)
  rw [eq_sub_iff_add_eq, nonemptyPowerset, ← htotal]
  simpa only [card_empty, pow_zero] using hsplit

/-- Subsets of `U ∪ W` that meet both pieces. -/
private def meetingBoth (U W : Finset V) : Finset (Finset V) :=
  (U ∪ W).powerset.filter fun s => (s ∩ U).Nonempty ∧ (s ∩ W).Nonempty

private theorem mem_meetingBoth {U W s : Finset V} :
    s ∈ meetingBoth U W ↔ s ⊆ U ∪ W ∧ (s ∩ U).Nonempty ∧ (s ∩ W).Nonempty := by
  rw [meetingBoth, mem_filter, mem_powerset]

private theorem not_hit_of_subset_disjoint {s U W : Finset V} (hs : s ⊆ U)
    (hUW : Disjoint U W) : ¬ (s ∩ W).Nonempty := by
  rintro ⟨v, hv⟩
  obtain ⟨hvs, hvW⟩ := mem_inter.mp hv
  exact (Finset.disjoint_left.mp hUW) (hs hvs) hvW

private theorem union_inter_eq_of_subset_disjoint {s t U W : Finset V}
    (hs : s ⊆ U) (ht : t ⊆ W) (hUW : Disjoint U W) : (s ∪ t) ∩ U = s := by
  rw [union_inter_distrib_right, inter_eq_left.mpr hs,
    disjoint_iff_inter_eq_empty.mp (hUW.symm.mono_left ht), union_empty]

/-- Restriction to disjoint pieces inverts union and preserves the sum of the sizes. -/
private theorem sum_meetingBoth (U W : Finset V) (hUW : Disjoint U W) (x : R) :
    (∑ s ∈ meetingBoth U W, x ^ s.card) =
      ((1 + x) ^ U.card - 1) * ((1 + x) ^ W.card - 1) := by
  rw [← sum_nonemptyPowerset U x, ← sum_nonemptyPowerset W x, sum_mul_sum,
    ← sum_product (f := fun p : Finset V × Finset V => x ^ p.1.card * x ^ p.2.card)]
  symm
  refine sum_nbij' (fun p => p.1 ∪ p.2) (fun s => (s ∩ U, s ∩ W)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpU, hpW⟩ := mem_product.mp hp
    obtain ⟨hneU, hsubU⟩ := mem_nonemptyPowerset.mp hpU
    obtain ⟨hneW, hsubW⟩ := mem_nonemptyPowerset.mp hpW
    refine mem_meetingBoth.mpr ⟨union_subset_union hsubU hsubW, ?_, ?_⟩
    · rwa [union_inter_eq_of_subset_disjoint hsubU hsubW hUW]
    · rwa [union_comm, union_inter_eq_of_subset_disjoint hsubW hsubU hUW.symm]
  · intro s hs
    obtain ⟨_, hU, hW⟩ := mem_meetingBoth.mp hs
    exact mem_product.mpr ⟨mem_nonemptyPowerset.mpr ⟨hU, inter_subset_right⟩,
      mem_nonemptyPowerset.mpr ⟨hW, inter_subset_right⟩⟩
  · intro p hp
    obtain ⟨hpU, hpW⟩ := mem_product.mp hp
    have hsubU := (mem_nonemptyPowerset.mp hpU).2
    have hsubW := (mem_nonemptyPowerset.mp hpW).2
    apply Prod.ext
    · exact union_inter_eq_of_subset_disjoint hsubU hsubW hUW
    · rw [union_comm, union_inter_eq_of_subset_disjoint hsubW hsubU hUW.symm]
  · intro s hs
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_meetingBoth.mp hs).1]
  · intro p hp
    obtain ⟨hpU, hpW⟩ := mem_product.mp hp
    have hd := hUW.mono (mem_nonemptyPowerset.mp hpU).2 (mem_nonemptyPowerset.mp hpW).2
    rw [card_union_eq_card_add_card.mpr hd, pow_add]

end FinsetWeights

private def forwardEdge (i j : Fin 8) : Prop :=
  (i.val < 4 ∧ 4 ≤ j.val) ∨ (i = 4 ∧ j = 6) ∨ (i = 5 ∧ j = 7)

/-- The complete bipartite graph on two parts of size four, with edges 4–6 and 5–7 added
in the second part. -/
private def witness : SimpleGraph (Fin 8) where
  Adj i j := forwardEdge i j ∨ forwardEdge j i
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨by
    intro i
    simp only [forwardEdge, Fin.ext_iff]
    omega⟩

private theorem witness_connected : witness.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  have edge04 : witness.Adj 0 4 := Or.inl (Or.inl ⟨by omega, by omega⟩)
  intro v
  by_cases hv : v.val < 4
  · have edge4v : witness.Adj 4 v := Or.inr (Or.inl ⟨hv, by omega⟩)
    exact edge04.reachable.trans edge4v.reachable
  · have edge0v : witness.Adj 0 v := Or.inl (Or.inl ⟨by omega, Nat.le_of_not_gt hv⟩)
    exact edge0v.reachable

private def sideA : Finset (Fin 8) := {0, 1, 2, 3}
private def pairOne : Finset (Fin 8) := {4, 6}
private def pairTwo : Finset (Fin 8) := {5, 7}
private def sideB : Finset (Fin 8) := pairOne ∪ pairTwo

private theorem mem_sideA (v : Fin 8) : v ∈ sideA ↔ v.val < 4 := by
  simp only [sideA, mem_insert, mem_singleton, Fin.ext_iff]
  omega

private theorem mem_sideB (v : Fin 8) : v ∈ sideB ↔ 4 ≤ v.val := by
  simp only [sideB, pairOne, pairTwo, mem_union, mem_insert, mem_singleton, Fin.ext_iff]
  omega

private theorem vertex_side (v : Fin 8) : v ∈ sideA ∨ v ∈ sideB := by
  rw [mem_sideA, mem_sideB]
  omega

private theorem sides_disjoint : Disjoint sideA sideB := by
  rw [Finset.disjoint_left]
  intro v hA hB
  rw [mem_sideA] at hA
  rw [mem_sideB] at hB
  omega

private theorem pairs_disjoint : Disjoint pairOne pairTwo := by
  rw [Finset.disjoint_left]
  intro v hOne hTwo
  simp only [pairOne, pairTwo, mem_insert, mem_singleton, Fin.ext_iff] at hOne hTwo
  omega

private theorem adj_iff (v w : Fin 8) :
    witness.Adj v w ↔
      (v ∈ sideA ∧ w ∈ sideB) ∨ (v ∈ sideB ∧ w ∈ sideA) ∨
      (v ∈ pairOne ∧ w ∈ pairOne ∧ v ≠ w) ∨
      (v ∈ pairTwo ∧ w ∈ pairTwo ∧ v ≠ w) := by
  simp only [witness, forwardEdge, mem_sideA, mem_sideB, pairOne, pairTwo, mem_insert,
    mem_singleton, Fin.ext_iff]
  omega

private theorem subset_of_not_hit {s U W : Finset (Fin 8)}
    (hcover : ∀ v, v ∈ U ∨ v ∈ W) (hW : ¬ (s ∩ W).Nonempty) : s ⊆ U := by
  intro v hv
  exact (hcover v).resolve_right (fun hvW => hW ⟨v, mem_inter.mpr ⟨hv, hvW⟩⟩)

private theorem dominates_left_only {s : Finset (Fin 8)}
    (hdom : witness.IsDominating (s : Set (Fin 8))) (hs : s ⊆ sideA) : s = sideA := by
  apply Subset.antisymm hs
  intro v hv
  rcases hdom v with hvs | ⟨w, hws, hadj⟩
  · exact hvs
  · have no_vB := Finset.disjoint_left.mp sides_disjoint hv
    have no_wB := Finset.disjoint_left.mp sides_disjoint (hs hws)
    have no_vOne : v ∉ pairOne := fun h => no_vB (mem_union_left _ h)
    have no_vTwo : v ∉ pairTwo := fun h => no_vB (mem_union_right _ h)
    rw [adj_iff] at hadj
    tauto

private theorem hits_matched_pairs {s : Finset (Fin 8)}
    (hdom : witness.IsDominating (s : Set (Fin 8))) (hs : s ⊆ sideB) :
    (s ∩ pairOne).Nonempty ∧ (s ∩ pairTwo).Nonempty := by
  have no_wA (w : Fin 8) (hw : w ∈ s) := Finset.disjoint_left.mp sides_disjoint.symm (hs hw)
  have hFour : (4 : Fin 8) ∈ pairOne := by simp [pairOne]
  have hFive : (5 : Fin 8) ∈ pairTwo := by simp [pairTwo]
  have no_fourA := Finset.disjoint_left.mp sides_disjoint.symm (mem_union_left pairTwo hFour)
  have no_fiveA := Finset.disjoint_left.mp sides_disjoint.symm (mem_union_right pairOne hFive)
  have no_fourTwo := Finset.disjoint_left.mp pairs_disjoint hFour
  have no_fiveOne := Finset.disjoint_left.mp pairs_disjoint.symm hFive
  constructor
  · rcases hdom 4 with h | ⟨w, hws, hadj⟩
    · exact ⟨4, mem_inter.mpr ⟨h, hFour⟩⟩
    · refine ⟨w, mem_inter.mpr ⟨hws, ?_⟩⟩
      have := no_wA w hws
      rw [adj_iff] at hadj
      tauto
  · rcases hdom 5 with h | ⟨w, hws, hadj⟩
    · exact ⟨5, mem_inter.mpr ⟨h, hFive⟩⟩
    · refine ⟨w, mem_inter.mpr ⟨hws, ?_⟩⟩
      have := no_wA w hws
      rw [adj_iff] at hadj
      tauto

/-- A dominating set meets both sides, equals the left side, or meets each matched pair
while lying in the right side. -/
private theorem domSets_partition :
    domSets witness = (meetingBoth sideA sideB ∪ {sideA}) ∪ meetingBoth pairOne pairTwo := by
  ext s
  simp only [mem_union, mem_singleton, mem_domSets]
  constructor
  · intro hdom
    by_cases hA : (s ∩ sideA).Nonempty
    · by_cases hB : (s ∩ sideB).Nonempty
      · exact Or.inl (Or.inl (mem_meetingBoth.mpr
          ⟨fun v _ => mem_union.mpr (vertex_side v), hA, hB⟩))
      · exact Or.inl (Or.inr (dominates_left_only hdom (subset_of_not_hit vertex_side hB)))
    · have hs := subset_of_not_hit (fun v => (vertex_side v).symm) hA
      exact Or.inr (mem_meetingBoth.mpr ⟨hs, hits_matched_pairs hdom hs⟩)
  · rintro ((hmixed | rfl) | hmatched)
    · obtain ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_meetingBoth.mp hmixed
      obtain ⟨has, haA⟩ := mem_inter.mp ha
      obtain ⟨hbs, hbB⟩ := mem_inter.mp hb
      intro v
      rcases vertex_side v with hvA | hvB
      · exact Or.inr ⟨b, hbs, (adj_iff _ _).mpr (Or.inl ⟨hvA, hbB⟩)⟩
      · exact Or.inr ⟨a, has, (adj_iff _ _).mpr (Or.inr (Or.inl ⟨hvB, haA⟩))⟩
    · intro v
      rcases vertex_side v with hvA | hvB
      · exact Or.inl hvA
      · exact Or.inr ⟨0, by simp [sideA], (adj_iff _ _).mpr
          (Or.inr (Or.inl ⟨hvB, by simp [sideA]⟩))⟩
    · obtain ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_meetingBoth.mp hmatched
      obtain ⟨has, haOne⟩ := mem_inter.mp ha
      obtain ⟨hbs, hbTwo⟩ := mem_inter.mp hb
      intro v
      by_cases hvs : v ∈ s
      · exact Or.inl hvs
      · apply Or.inr
        rcases vertex_side v with hvA | hvB
        · exact ⟨a, has, (adj_iff _ _).mpr (Or.inl ⟨hvA, mem_union_left _ haOne⟩)⟩
        · rcases mem_union.mp hvB with hvOne | hvTwo
          · exact ⟨a, has, (adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl
              ⟨hvOne, haOne, fun e => hvs (e ▸ has)⟩)))⟩
          · exact ⟨b, hbs, (adj_iff _ _).mpr (Or.inr (Or.inr (Or.inr
              ⟨hvTwo, hbTwo, fun e => hvs (e ▸ hbs)⟩)))⟩

private theorem mixed_disjoint_left :
    Disjoint (meetingBoth sideA sideB) ({sideA} : Finset (Finset (Fin 8))) := by
  rw [Finset.disjoint_left]
  intro s hs hleft
  rw [mem_singleton.mp hleft] at hs
  exact not_hit_of_subset_disjoint (Subset.refl sideA) sides_disjoint (mem_meetingBoth.mp hs).2.2

private theorem disjoint_matched :
    Disjoint (meetingBoth sideA sideB ∪ {sideA}) (meetingBoth pairOne pairTwo) := by
  rw [Finset.disjoint_left]
  intro s hs hmatched
  have hsub : s ⊆ sideB := (mem_meetingBoth.mp hmatched).1
  rcases mem_union.mp hs with hmixed | hleft
  · exact not_hit_of_subset_disjoint hsub sides_disjoint.symm (mem_meetingBoth.mp hmixed).2.1
  · have hzero : (0 : Fin 8) ∈ s := by simp [mem_singleton.mp hleft, sideA]
    have := (mem_sideB 0).mp (hsub hzero)
    omega

private theorem card_sideA : sideA.card = 4 := by
  rw [sideA, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
    card_pair_eq_two_iff.mpr (by simp)]

private theorem card_pairOne : pairOne.card = 2 :=
  card_pair_eq_two_iff.mpr (by simp)

private theorem card_pairTwo : pairTwo.card = 2 :=
  card_pair_eq_two_iff.mpr (by simp)

private theorem card_sideB : sideB.card = 4 := by
  rw [sideB, card_union_eq_card_add_card.mpr pairs_disjoint, card_pairOne, card_pairTwo]

private theorem witness_domination_structural :
    domPoly witness = ((1 + X)^4 - 1)^2 + X^4 + ((1 + X)^2 - 1)^2 := by
  classical
  rw [domPoly, domSets_partition, sum_union disjoint_matched, sum_union mixed_disjoint_left,
    sum_singleton, sum_meetingBoth _ _ sides_disjoint, sum_meetingBoth _ _ pairs_disjoint,
    card_sideA, card_sideB, card_pairOne, card_pairTwo, pow_two ((1 + X)^4 - 1),
    pow_two ((1 + X)^2 - 1)]

private theorem witness_dvd : quartic ∣ (domPoly witness).map (algebraMap ℤ ℚ) := by
  refine ⟨X^4 + 2 * X^3 + 2 * X^2, ?_⟩
  rw [witness_domination_structural]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, quartic, C_ofNat]
  ring

end GraphWitness

section Irreducibility

private def shiftedQuartic : ℤ[X] :=
  X^4 - C 2 * X^3 + C 2 * X^2 + C 2

private def resolventPolynomial {R : Type*} [Ring R] : R[X] :=
  X^3 - C 14 * X^2 + C 56 * X - C 56

private abbrev resolvent : ℚ[X] := resolventPolynomial

local macro "poly_coeff" : tactic =>
  `(tactic| norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_mul_X,
    coeff_X])

private theorem quartic_degree : quartic.natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold quartic
    compute_degree!
  · unfold quartic
    poly_coeff

private theorem quartic_monic : quartic.Monic := by
  rw [Monic, leadingCoeff, quartic_degree]
  unfold quartic
  poly_coeff

private theorem shiftedQuartic_degree : shiftedQuartic.natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold shiftedQuartic
    compute_degree!
  · unfold shiftedQuartic
    poly_coeff

private theorem shiftedQuartic_monic : shiftedQuartic.Monic := by
  rw [Monic, leadingCoeff, shiftedQuartic_degree]
  unfold shiftedQuartic
  poly_coeff

private theorem resolventPolynomial_degree {R : Type*} [Ring R] [Nontrivial R] :
    (resolventPolynomial : R[X]).natDegree = 3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold resolventPolynomial
    compute_degree!
  · unfold resolventPolynomial
    poly_coeff

private theorem resolventInt_monic : (resolventPolynomial : ℤ[X]).Monic := by
  rw [Monic, leadingCoeff, resolventPolynomial_degree]
  unfold resolventPolynomial
  poly_coeff

private theorem irreducible_rat_of_monic_eisenstein {p : ℤ[X]} (hmonic : p.Monic)
    {q : ℕ} (hq : q.Prime) (hdegree : 0 < p.natDegree)
    (hdiv : ∀ n < p.natDegree, (q : ℤ) ∣ p.coeff n)
    (hconstant : ¬ (q : ℤ)^2 ∣ p.coeff 0) :
    Irreducible (p.map (Int.castRingHom ℚ)) := by
  have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hspan : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive).mp
  apply irreducible_of_eisenstein_criterion hspan
  · rw [hmonic.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => hprime.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [degree_eq_natDegree hmonic.ne_zero] at hn
    exact Ideal.mem_span_singleton.mpr (hdiv n (by exact_mod_cast hn))
  · exact natDegree_pos_iff_degree_pos.mp hdegree
  · rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  · exact hmonic.isPrimitive

private theorem quartic_translate :
    (algEquivAevalXAddC (-2 : ℚ)) quartic =
      shiftedQuartic.map (Int.castRingHom ℚ) := by
  unfold quartic shiftedQuartic
  simp only [algEquivAevalXAddC_apply, ← comp_eq_aeval, add_comp, mul_comp, pow_comp, X_comp,
    ofNat_comp, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, map_ofNat, map_neg]
  simp only [Polynomial.map_ofNat]
  ring

private theorem quartic_irreducible : Irreducible quartic := by
  have hs := irreducible_rat_of_monic_eisenstein shiftedQuartic_monic
    (show Nat.Prime 2 by decide) (by rw [shiftedQuartic_degree]; decide)
    (by
      intro n hn
      rw [shiftedQuartic_degree] at hn
      interval_cases n <;> unfold shiftedQuartic <;> poly_coeff)
    (by unfold shiftedQuartic; poly_coeff)
  rw [← quartic_translate] at hs
  exact (MulEquiv.irreducible_iff (algEquivAevalXAddC (-2 : ℚ)).toRingEquiv.toMulEquiv).mp hs

private theorem resolvent_irreducible : Irreducible resolvent := by
  have hir := irreducible_rat_of_monic_eisenstein resolventInt_monic
    (show Nat.Prime 7 by decide) (by rw [resolventPolynomial_degree]; decide)
    (by
      intro n hn
      rw [resolventPolynomial_degree] at hn
      interval_cases n <;> unfold resolventPolynomial <;> poly_coeff)
    (by unfold resolventPolynomial; poly_coeff)
  simpa only [resolvent, resolventPolynomial, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_ofNat, map_ofNat] using hir

end Irreducibility

section RootAction

private abbrev K := quartic.SplittingField
private abbrev Roots := quartic.rootSet K

private instance quartic_splits_fact : Fact ((quartic.map (algebraMap ℚ K)).Splits) :=
  ⟨SplittingField.splits quartic⟩

private theorem quartic_roots_card : Fintype.card Roots = 4 :=
  (card_rootSet_eq_natDegree quartic_irreducible.separable
    (SplittingField.splits quartic)).trans quartic_degree

private def rootIndex : Fin 4 ≃ Roots := (Fintype.equivFinOfCardEq quartic_roots_card).symm

private def root (i : Fin 4) : K := (rootIndex i).val

private theorem root_injective : Function.Injective root :=
  Subtype.val_injective.comp rootIndex.injective

private def rootAction : quartic.Gal →* Equiv.Perm Roots := Gal.galActionHom quartic K

private theorem quartic_rootAction_injective : Function.Injective rootAction :=
  Gal.galActionHom_injective quartic K

private theorem quartic_factorization :
    quartic.map (algebraMap ℚ K) = ∏ i : Fin 4, (X - C (root i)) := by
  classical
  let roots := (quartic.map (algebraMap ℚ K)).roots
  have hn : roots.Nodup := nodup_roots quartic_irreducible.separable.map
  calc
    _ = (roots.map (fun a => X - C a)).prod :=
      (SplittingField.splits quartic).eq_prod_roots_of_monic (quartic_monic.map _)
    _ = ∏ a : Roots, (X - C (a : K)) := by
      change _ = ∏ a : (↑roots.toFinset : Set K), (X - C (a : K))
      rw [Finset.prod_finset_coe (fun a : K => X - C a) roots.toFinset]
      change _ = (roots.toFinset.val.map (fun a => X - C a)).prod
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
    _ = _ := (Fintype.prod_equiv rootIndex _ _ (fun _ => rfl)).symm

section Identities

variable {E : Type*} [Field E]

private def s1 (a b c d : E) : E := a + b + c + d
private def s2 (a b c d : E) : E := a * b + a * c + a * d + b * c + b * d + c * d
private def s3 (a b c d : E) : E := a * b * c + a * b * d + a * c * d + b * c * d
private def s4 (a b c d : E) : E := a * b * c * d

private theorem expand_four (a b c d : E) :
    (X - C a) * (X - C b) * (X - C c) * (X - C d) =
      X^4 - C (s1 a b c d) * X^3 + C (s2 a b c d) * X^2 -
        C (s3 a b c d) * X + C (s4 a b c d) := by
  simp only [s1, s2, s3, s4, map_add, map_mul]
  ring

private def y1 (a b c d : E) : E := a * b + c * d
private def y2 (a b c d : E) : E := a * c + b * d
private def y3 (a b c d : E) : E := a * d + b * c

private theorem pairing_vieta (a b c d : E) :
    let u := y1 a b c d
    let v := y2 a b c d
    let w := y3 a b c d
    u + v + w = s2 a b c d ∧
      u * v + u * w + v * w = s1 a b c d * s3 a b c d - 4 * s4 a b c d ∧
      u * v*w = s1 a b c d ^ 2 * s4 a b c d + s3 a b c d ^ 2 -
        4 * s2 a b c d * s4 a b c d := by
  dsimp [y1, y2, y3, s1, s2, s3, s4]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private theorem pairing_differences (a b c d : E) :
    (y1 a b c d - y2 a b c d) * (y1 a b c d - y3 a b c d) *
        (y2 a b c d - y3 a b c d) =
      (b-a) * (c-a) * (d-a) * (c-b) * (d-b) * (d-c) := by
  simp only [y1, y2, y3]
  ring

end Identities

private theorem root_vieta :
    let a := root 0
    let b := root 1
    let c := root 2
    let d := root 3
    s1 a b c d = -6 ∧ s2 a b c d = 14 ∧ s3 a b c d = -16 ∧ s4 a b c d = 10 := by
  have h := quartic_factorization
  rw [Fin.prod_univ_four, expand_four] at h
  simp only [quartic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, map_ofNat, Polynomial.map_ofNat] at h
  have h3 := congrArg (fun p : K[X] => p.coeff 3) h
  have h2 := congrArg (fun p : K[X] => p.coeff 2) h
  have h1 := congrArg (fun p : K[X] => p.coeff 1) h
  have h0 := congrArg (fun p : K[X] => p.coeff 0) h
  norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_mul_X, coeff_X,
    coeff_ofNat_mul, coeff_ofNat_zero, coeff_ofNat_succ] at h3 h2 h1 h0
  exact ⟨by linear_combination h3, h2.symm, by linear_combination h1, h0.symm⟩

private theorem resolvent_factorization :
    resolvent.map (algebraMap ℚ K) =
      (X - C (y1 (root 0) (root 1) (root 2) (root 3))) *
      (X - C (y2 (root 0) (root 1) (root 2) (root 3))) *
      (X - C (y3 (root 0) (root 1) (root 2) (root 3))) := by
  obtain ⟨h1, h2, h3, h4⟩ := root_vieta
  obtain ⟨hs, hp, ht⟩ := pairing_vieta (root 0) (root 1) (root 2) (root 3)
  rw [h2] at hs
  rw [h1, h3, h4] at hp
  rw [h1, h2, h3, h4] at ht
  norm_num at hp ht
  rw [Cubic.prod_X_sub_C_eq, hs, hp, ht]
  simp only [resolvent, resolventPolynomial, Cubic.toPoly, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_ofNat, Polynomial.map_ofNat,
    map_one, map_neg]
  ring

private theorem resolvent_splits : (resolvent.map (algebraMap ℚ K)).Splits := by
  rw [resolvent_factorization]
  exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)

private instance rootsDecidableEq : DecidableEq Roots := Classical.decEq _

private def vandermonde : K := (Matrix.vandermonde root).det

private theorem vandermonde_four {E : Type*} [CommRing E] (v : Fin 4 → E) :
    (Matrix.vandermonde v).det =
      (v 1 - v 0) * (v 2 - v 0) * (v 3 - v 0) * (v 2 - v 1) * (v 3 - v 1) * (v 3 - v 2) := by
  rw [Matrix.det_vandermonde, Fin.prod_univ_four]
  have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [h0, h1, h2, h3]
  have h12 : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
  have h23 : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
  rw [Finset.prod_insert h12, Finset.prod_insert h23, Finset.prod_insert h23]
  simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
  ring

private theorem vandermonde_sq : vandermonde ^ 2 = (56 : K) ^ 2 := by
  let Q : Cubic ℚ := ⟨1, -14, 56, -56⟩
  have hQ : Q.toPoly = resolvent := by
    simp only [Q, Cubic.toPoly, resolvent, resolventPolynomial, C_1, one_mul, map_neg, map_ofNat]
    ring
  let a := y1 (root 0) (root 1) (root 2) (root 3)
  let b := y2 (root 0) (root 1) (root 2) (root 3)
  let c := y3 (root 0) (root 1) (root 2) (root 3)
  have hr : (Q.map (algebraMap ℚ K)).roots = {a, b, c} := by
    rw [Cubic.map_roots, hQ, resolvent_factorization]
    change (((X - C a) * (X - C b)) * (X - C c)).roots = _
    simpa [mul_assoc] using (roots_multiset_prod_X_sub_C ({a, b, c} : Multiset K))
  have hd := Cubic.discr_eq_prod_three_roots (φ := algebraMap ℚ K)
    (show Q.a ≠ 0 by norm_num [Q]) hr
  have hnum : Q.discr = (56 : ℚ) ^ 2 := by norm_num [Q, Cubic.discr]
  rw [hnum] at hd
  simp only [map_pow, map_ofNat, Q, map_one, one_mul] at hd
  rw [vandermonde, vandermonde_four, ← pairing_differences]
  exact hd.symm

private theorem rootAction_le_alternating : rootAction.range ≤ alternatingGroup Roots := by
  classical
  rintro _ ⟨g, rfl⟩
  obtain ⟨σ, rfl⟩ := Gal.restrict_surjective quartic K g
  let p : Equiv.Perm Roots := rootAction (Gal.restrict quartic K σ)
  let τ : Equiv.Perm (Fin 4) := (rootIndex.trans p).trans rootIndex.symm
  have hτ (i : Fin 4) : rootIndex (τ i) = p (rootIndex i) := by simp [τ]
  have hv (i : Fin 4) : σ (root i) = root (τ i) := by
    unfold root
    rw [hτ]
    exact (Gal.galActionHom_restrict quartic K σ (rootIndex i)).symm
  have hs : Equiv.Perm.sign τ = 1 :=
    D5.S3.Factorization.Galois.LevensPascalian.sign_eq_one_of_vandermonde_sq
      root σ τ root_injective hv 56 (by simpa only [vandermonde, map_ofNat] using vandermonde_sq)
  apply Equiv.Perm.mem_alternatingGroup.mpr
  exact (Equiv.Perm.sign_eq_sign_of_equiv τ p rootIndex hτ).symm.trans hs

private theorem card_dvd_of_transitive {G X : Type*} [Group G] [MulAction G X]
    (h : MulAction.IsPretransitive G X) (x : X) : Nat.card X ∣ Nat.card G := by
  let _ := h
  rw [← MulAction.index_stabilizer_of_transitive G x]
  exact (MulAction.stabilizer G x).index_dvd_card

private theorem quartic_galois_four_dvd : 4 ∣ Nat.card quartic.Gal := by
  have h := @card_dvd_of_transitive quartic.Gal Roots inferInstance
    (Gal.galAction quartic K) (Gal.galAction_isPretransitive quartic K quartic_irreducible)
    (rootIndex 0)
  rwa [Nat.card_eq_fintype_card, quartic_roots_card] at h

private theorem quartic_galois_three_dvd : 3 ∣ Nat.card quartic.Gal := by
  let _ : Fact ((resolvent.map (algebraMap ℚ K)).Splits) := ⟨resolvent_splits⟩
  have h := Gal.prime_degree_dvd_card resolvent_irreducible
    ((resolventPolynomial_degree (R := ℚ)).symm ▸ (by decide : Nat.Prime 3))
  rw [resolventPolynomial_degree] at h
  exact h.trans (Subgroup.card_dvd_of_surjective (Gal.restrict_surjective resolvent K))

private theorem quartic_rootAction_range : rootAction.range = alternatingGroup Roots := by
  classical
  have : Nontrivial Roots :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [quartic_roots_card]; decide)
  have hc : Nat.card (alternatingGroup Roots) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, quartic_roots_card]
    decide
  have hr : Nat.card rootAction.range = Nat.card quartic.Gal := by
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_coeSort_range quartic_rootAction_injective
  apply Subgroup.eq_of_le_of_card_ge rootAction_le_alternating
  rw [hc, hr]
  have h12 : 12 ∣ Nat.card quartic.Gal :=
    (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd
      quartic_galois_four_dvd quartic_galois_three_dvd
  exact Nat.le_of_dvd (Nat.card_pos) h12

end RootAction

/-- The domination polynomial of a connected simple graph on eight vertices has a
monic irreducible quartic factor over ℚ whose splitting-field action is faithful
and has image exactly the alternating group on its roots. -/
theorem exists_connected_domination_quartic_alternating :
    ∃ (G : SimpleGraph (Fin 8)) (p : ℚ[X]),
      G.Connected ∧ p.Monic ∧ p.natDegree = 4 ∧ Irreducible p ∧
        p ∣ (domPoly G).map (algebraMap ℤ ℚ) ∧
        letI : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) :=
          ⟨SplittingField.splits p⟩
        letI : DecidableEq (p.rootSet p.SplittingField) := Classical.decEq _
        Function.Injective (Gal.galActionHom p p.SplittingField) ∧
          (Gal.galActionHom p p.SplittingField).range =
            alternatingGroup (p.rootSet p.SplittingField) := by
  exact ⟨witness, quartic, witness_connected, quartic_monic, quartic_degree,
    quartic_irreducible, witness_dvd, quartic_rootAction_injective, quartic_rootAction_range⟩

end

end D5.S3.Combinatorics.Graph.Domination.AlternatingQuarticFactor

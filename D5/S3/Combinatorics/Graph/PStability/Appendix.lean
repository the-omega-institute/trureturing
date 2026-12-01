/- GID: D5/S3/Combinatorics/Graph/PStability/Appendix
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/PStability/Appendix
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Fixed-label finite simple-graph perturbation bounds and normalized comparison. -/

import D5.S3.Combinatorics.Graph.PStability.Join
import D5.S3.Combinatorics.Graph.PStability.PaddingScale
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.BigOperators

/-!
# Appendix 6.2(a,c) for fixed-label finite simple graphs

Signed degree vectors use integers so a negative perturbed degree has an empty
fiber. The records used to recover the input graph have two or four labels.
-/

open PStableJoin
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PStableAppendix

noncomputable section
variable {L : Type*} [Fintype L] [DecidableEq L]

def zdeg (G : SimpleGraph L) (v : L) : ℤ := Nat.card (G.neighborSet v)

def mark (i v : L) : ℤ := if v = i then 1 else 0

abbrev Base (d : L → ℤ) := {G : SimpleGraph L // ∀ v, zdeg G v = d v}

abbrev Perturbed (d : L → ℤ) (a b : ℤ) :=
  {G : SimpleGraph L // ∃ i j : L, i ≠ j ∧
    ∀ v, zdeg G v = d v + a * mark i v + b * mark j v}

abbrev Up (d : L → ℤ) := Perturbed d 1 1
abbrev Down (d : L → ℤ) := Perturbed d (-1) (-1)
abbrev Mixed (d : L → ℤ) := Perturbed d (-1) 1

omit [Fintype L] [DecidableEq L] in
private theorem zdeg_eq_degree (G : SimpleGraph L) (v : L)
    [Fintype (G.neighborSet v)] : zdeg G v = (G.degree v : ℤ) := by
  rw [zdeg, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

omit [DecidableEq L] in
private theorem zdeg_eq_vertexDegree (G : SimpleGraph L) (v : L) :
    zdeg G v = (vertexDegree G v : ℤ) := by
  classical
  exact zdeg_eq_degree G v

omit [Fintype L] [DecidableEq L] in
private theorem zdeg_nonneg (G : SimpleGraph L) (v : L) : 0 ≤ zdeg G v := by
  unfold zdeg
  positivity

omit [DecidableEq L] in
private theorem zdeg_lt_card (G : SimpleGraph L) (v : L) :
    zdeg G v < (Fintype.card L : ℤ) := by
  rw [zdeg_eq_vertexDegree]
  exact_mod_cast vertexDegree_lt_card G v

omit [Fintype L] in
private theorem edge_degree [Finite L] (i j v : L) (hij : i ≠ j) :
    zdeg (SimpleGraph.edge i j) v = mark i v + mark j v := by
  classical
  let _ := Fintype.ofFinite L
  rw [zdeg_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hi : v = i
  · subst v
    have h : (SimpleGraph.edge i j).neighborFinset i = {j} := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.edge_adj, Finset.mem_singleton]
      grind
    rw [h]
    simp [mark, hij]
  · by_cases hj : v = j
    · subst v
      have h : (SimpleGraph.edge i j).neighborFinset j = {i} := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.edge_adj, Finset.mem_singleton]
        grind
      rw [h]
      simp [mark, hi]
    · have h : (SimpleGraph.edge i j).neighborFinset v = ∅ := by
        ext x
        simp [SimpleGraph.edge_adj, hi, hj]
      rw [h]
      simp [mark, hi, hj]

omit [Fintype L] in
private theorem add_degree [Finite L] (G : SimpleGraph L) (i j v : L)
    (hij : i ≠ j) (hn : ¬ G.Adj i j) :
    zdeg (G ⊔ SimpleGraph.edge i j) v = zdeg G v + mark i v + mark j v := by
  classical
  let _ := Fintype.ofFinite L
  have hd : Disjoint G (SimpleGraph.edge i j) := (SimpleGraph.disjoint_edge G).mpr hn
  have hc := congrArg Finset.card (SimpleGraph.neighborFinset_sup_of_disjoint (v := v) hd)
  simp only [Finset.card_disjUnion, SimpleGraph.card_neighborFinset_eq_degree] at hc
  have he : zdeg (G ⊔ SimpleGraph.edge i j) v = zdeg G v + zdeg (SimpleGraph.edge i j) v := by
    have hh := congrArg (fun x : ℕ => (x : ℤ)) hc
    simp only [Int.natCast_add, ← zdeg_eq_degree] at hh
    exact hh
  rw [he, edge_degree i j v hij]
  ring

omit [Fintype L] [DecidableEq L] in
private theorem delete_add (G : SimpleGraph L) (i j : L) (h : G.Adj i j) :
    (G \ SimpleGraph.edge i j) ⊔ SimpleGraph.edge i j = G := by
  exact sdiff_sup_cancel ((SimpleGraph.edge_le_iff G).2 (Or.inr h))

omit [Fintype L] [DecidableEq L] in
private theorem add_delete (G : SimpleGraph L) (i j : L) (h : ¬ G.Adj i j) :
    (G ⊔ SimpleGraph.edge i j) \ SimpleGraph.edge i j = G := by
  rw [sup_sdiff_right_self, SimpleGraph.sdiff_edge G h]

omit [Fintype L] in
private theorem delete_degree [Finite L] (G : SimpleGraph L) (i j v : L) (h : G.Adj i j) :
    zdeg (G \ SimpleGraph.edge i j) v = zdeg G v - mark i v - mark j v := by
  have hn : ¬ (G \ SimpleGraph.edge i j).Adj i j := by
    simp [SimpleGraph.sdiff_adj, SimpleGraph.edge_adj, h.ne]
  have hdeg := add_degree (G \ SimpleGraph.edge i j) i j v h.ne hn
  rw [delete_add G i j h] at hdeg
  omega

omit [Fintype L] [DecidableEq L] in
/-- A recovered graph determines the element of a graph subtype. -/
private theorem card_le_recovery {P : SimpleGraph L → Prop} {A R : Type*}
    [Finite A] [Finite R] (recover : A → R → SimpleGraph L)
    (h : ∀ G : {G // P G}, ∃ y r, recover y r = G.val) :
    Nat.card {G // P G} ≤ Nat.card A * Nat.card R := by
  classical
  choose y r hr using h
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun G : {G // P G} => (y G, r G))
  intro G H he
  apply Subtype.ext
  have he1 : y G = y H := congrArg Prod.fst he
  have he2 : r G = r H := congrArg Prod.snd he
  rw [← hr G, ← hr H, he1, he2]

/-- Delete an edge incident with an increased vertex, retaining its endpoints.
The result is either a base realization or a mixed realization. -/
theorem up_count_le (d : L → ℤ) (hd : Nonempty (Base d)) :
    Nat.card (Up d) ≤ (Fintype.card L)^2 *
      (Nat.card (Mixed d) + Nat.card (Base d)) := by
  classical
  have h := card_le_recovery (P := fun G => ∃ i j : L, i ≠ j ∧
      ∀ v, zdeg G v = d v + 1 * mark i v + 1 * mark j v)
    (A := Mixed d ⊕ Base d) (R := L × L)
    (fun y r => (Sum.elim Subtype.val Subtype.val y) ⊔ SimpleGraph.edge r.1 r.2) (by
      intro G
      obtain ⟨i, j, hij, hdeg⟩ := G.property
      obtain ⟨B⟩ := hd
      have hi : 0 < zdeg G.val i := by
        have hh := hdeg i
        have hb := zdeg_nonneg B.val i
        rw [B.property i] at hb
        simp [mark, hij] at hh
        omega
      have hi' : 0 < G.val.degree i := by
        rw [zdeg_eq_degree] at hi
        exact_mod_cast hi
      obtain ⟨k, hik⟩ := (G.val.degree_pos_iff_exists_adj i).1 hi'
      let H := G.val \ SimpleGraph.edge i k
      have hH (v : L) : zdeg H v = d v + mark j v - mark k v := by
        dsimp [H]
        rw [delete_degree _ _ _ _ hik, hdeg v]
        ring
      by_cases hk : k = j
      · subst k
        refine ⟨Sum.inr ⟨H, fun v => ?_⟩, (i, j), delete_add _ _ _ hik⟩
        rw [hH]
        ring
      · refine ⟨Sum.inl ⟨H, k, j, hk, fun v => ?_⟩, (i, k), delete_add _ _ _ hik⟩
        rw [hH]
        ring)
  change Nat.card (Up d) ≤ Nat.card (Mixed d ⊕ Base d) * Nat.card (L × L) at h
  rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := L), ← pow_two, mul_comm] at h
  exact h

/-- The record for the mixed-to-upward map consists of either one edge
or the four vertices specifying the three-edge modification. -/
private abbrev MixedRecord (L : Type*) := (L × L) ⊕ (L × L × L × L)

private def recoverMixed (G : SimpleGraph L) : MixedRecord L → SimpleGraph L
  | .inl (i, k) => G \ SimpleGraph.edge i k
  | .inr (i, j, k, l) =>
      ((G \ SimpleGraph.edge k l) ⊔ SimpleGraph.edge j k) \ SimpleGraph.edge i j

/-- The two cases in Appendix 6.2(c). In the first case add a missing
edge incident with the decreased coordinate. In the second, the base
realization forces a nonuniversal neighbor of the increased coordinate. -/
theorem mixed_count_le_up (d : L → ℤ) (hd : Nonempty (Base d)) :
    Nat.card (Mixed d) ≤ ((Fintype.card L)^4 + (Fintype.card L)^2) *
      Nat.card (Up d) := by
  classical
  obtain ⟨B⟩ := hd
  have h := card_le_recovery (P := fun G => ∃ i j : L, i ≠ j ∧
      ∀ v, zdeg G v = d v + (-1) * mark i v + 1 * mark j v)
    (A := Up d) (R := MixedRecord L) (fun y r => recoverMixed y.val r) (by
      intro G
      obtain ⟨i, j, hij, hdeg⟩ := G.property
      by_cases hmissing : ∃ k, k ≠ i ∧ k ≠ j ∧ ¬G.val.Adj i k
      · obtain ⟨k, hki, hkj, hnk⟩ := hmissing
        let H := G.val ⊔ SimpleGraph.edge i k
        refine ⟨⟨H, j, k, Ne.symm hkj, fun v => ?_⟩, Sum.inl (i, k), ?_⟩
        · dsimp [H]
          rw [add_degree _ _ _ _ (Ne.symm hki) hnk, hdeg v]
          ring
        · exact add_delete _ _ _ hnk
      · push Not at hmissing
        have hnij : ¬G.val.Adj i j := by
          intro ha
          have huniv : G.val.IsUniversal i := by
            intro x hix
            by_cases hx : x = j
            · simpa [hx] using ha
            · exact hmissing x hix.symm hx
          have hmax := (G.val.degree_eq_card_sub_one i).mpr huniv
          have hmaxZ : zdeg G.val i = (Fintype.card L : ℤ) - 1 := by
            rw [zdeg_eq_degree, hmax]
            have hpos := Fintype.card_pos_iff.mpr ⟨i⟩
            omega
          have hb := zdeg_lt_card B.val i
          rw [B.property i] at hb
          have hh := hdeg i
          simp [mark, hij] at hh
          omega
        have hnonuniv : ∃ k, G.val.Adj j k ∧ ¬G.val.IsUniversal k := by
          by_contra! hc
          have hsub : G.val.neighborFinset j ⊆ B.val.neighborFinset j := by
            intro k hk
            have hjk := (G.val.mem_neighborFinset j k).mp hk
            have hki : k ≠ i := by
              intro he
              subst k
              exact hnij hjk.symm
            have hkj := hjk.ne.symm
            have hmax := (G.val.degree_eq_card_sub_one k).mpr (hc k hjk)
            have hsame : zdeg B.val k = zdeg G.val k := by
              rw [B.property k, hdeg k]
              simp [mark, hki, hkj]
            have hdegree : B.val.degree k = Fintype.card L - 1 := by
              rw [zdeg_eq_degree, zdeg_eq_degree, hmax] at hsame
              exact_mod_cast hsame
            have hB := (B.val.degree_eq_card_sub_one k).mp hdegree
            exact (B.val.mem_neighborFinset j k).mpr (B.val.adj_symm (hB hkj))
          have hle := Finset.card_le_card hsub
          simp only [SimpleGraph.card_neighborFinset_eq_degree] at hle
          have hz : zdeg G.val j ≤ zdeg B.val j := by
            have hh : (G.val.degree j : ℤ) ≤ (B.val.degree j : ℤ) := by exact_mod_cast hle
            simpa only [← zdeg_eq_degree] using hh
          rw [B.property j, hdeg j] at hz
          simp [mark, hij.symm] at hz
        obtain ⟨k, hjk, hku⟩ := hnonuniv
        have hki : k ≠ i := fun he => hnij (he ▸ hjk.symm)
        have hkj := hjk.ne.symm
        have hik := hmissing k hki hkj
        have hex : ∃ l, k ≠ l ∧ ¬G.val.Adj k l := by
          by_contra! hh
          exact hku (fun {w} hw => hh w hw)
        obtain ⟨l, hkl, hnkl⟩ := hex
        have hli : l ≠ i := fun he => hnkl (he ▸ hik.symm)
        have hlj : l ≠ j := fun he => hnkl (he ▸ hjk.symm)
        let H₁ := G.val ⊔ SimpleGraph.edge i j
        let H₂ := H₁ \ SimpleGraph.edge j k
        let H₃ := H₂ ⊔ SimpleGraph.edge k l
        have ha₁ : H₁.Adj j k := Or.inl hjk
        have hn₂ : ¬H₂.Adj k l := by
          dsimp [H₂, H₁]
          simp only [SimpleGraph.sdiff_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
          grind
        refine ⟨⟨H₃, j, l, hlj.symm, fun v => ?_⟩,
          Sum.inr (i, j, k, l), ?_⟩
        · dsimp [H₃, H₂, H₁]
          rw [add_degree _ _ _ _ hkl hn₂, delete_degree _ _ _ _ ha₁,
            add_degree _ _ _ _ hij hnij, hdeg v]
          ring
        · change ((H₃ \ SimpleGraph.edge k l) ⊔ SimpleGraph.edge j k) \
            SimpleGraph.edge i j = G.val
          rw [show H₃ \ SimpleGraph.edge k l = H₂ from add_delete _ _ _ hn₂,
            show H₂ ⊔ SimpleGraph.edge j k = H₁ from delete_add _ _ _ ha₁,
            show H₁ \ SimpleGraph.edge i j = G.val from add_delete _ _ _ hnij])
  change Nat.card (Mixed d) ≤ Nat.card (Up d) * Nat.card (MixedRecord L) at h
  rw [MixedRecord, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_prod, Nat.card_eq_fintype_card (α := L)] at h
  convert h using 1
  ring

/-- Integer complement coordinates avoid truncating invalid degree vectors. -/
def complDegree (d : L → ℤ) (v : L) := (Fintype.card L : ℤ) - 1 - d v

omit [DecidableEq L] in
private theorem zdeg_compl (G : SimpleGraph L) (v : L) :
    zdeg Gᶜ v = (Fintype.card L : ℤ) - 1 - zdeg G v := by
  classical
  rw [zdeg_eq_degree, zdeg_eq_degree, SimpleGraph.degree_compl]
  have h := G.degree_lt_card_verts v
  omega

omit [DecidableEq L] in
private def baseCompl (d : L → ℤ) : Base d ≃ Base (complDegree d) where
  toFun G := ⟨G.valᶜ, fun v => by rw [zdeg_compl, G.property v, complDegree]⟩
  invFun G := ⟨G.valᶜ, fun v => by rw [zdeg_compl, G.property v, complDegree]; ring⟩
  left_inv G := Subtype.ext (compl_compl _)
  right_inv G := Subtype.ext (compl_compl _)

private def perturbedCompl (d : L → ℤ) (a b : ℤ) :
    Perturbed d a b ≃ Perturbed (complDegree d) (-a) (-b) where
  toFun G := ⟨G.valᶜ, by
    obtain ⟨i, j, hij, h⟩ := G.property
    refine ⟨i, j, hij, fun v => ?_⟩
    rw [zdeg_compl, h v, complDegree]
    ring⟩
  invFun G := ⟨G.valᶜ, by
    obtain ⟨i, j, hij, h⟩ := G.property
    refine ⟨i, j, hij, fun v => ?_⟩
    rw [zdeg_compl, h v, complDegree]
    ring⟩
  left_inv G := Subtype.ext (compl_compl _)
  right_inv G := Subtype.ext (compl_compl _)

private def perturbedSwap (d : L → ℤ) (a b : ℤ) :
    Perturbed d a b ≃ Perturbed d b a where
  toFun G := ⟨G.val, by
    obtain ⟨i, j, hij, h⟩ := G.property
    exact ⟨j, i, hij.symm, fun v => by rw [h v]; ring⟩⟩
  invFun G := ⟨G.val, by
    obtain ⟨i, j, hij, h⟩ := G.property
    exact ⟨j, i, hij.symm, fun v => by rw [h v]; ring⟩⟩
  left_inv G := Subtype.ext rfl
  right_inv G := Subtype.ext rfl

private theorem compl_down (d : L → ℤ) :
    Nat.card (Down d) = Nat.card (Up (complDegree d)) := by
  simpa using Nat.card_congr (perturbedCompl d (-1) (-1))

private theorem compl_mixed (d : L → ℤ) :
    Nat.card (Mixed d) = Nat.card (Mixed (complDegree d)) := by
  simpa using Nat.card_congr
    ((perturbedCompl d (-1) 1).trans (perturbedSwap (complDegree d) 1 (-1)))

theorem down_count_le (d : L → ℤ) (hd : Nonempty (Base d)) :
    Nat.card (Down d) ≤ (Fintype.card L)^2 *
      (Nat.card (Mixed d) + Nat.card (Base d)) := by
  rw [compl_down d, compl_mixed d, Nat.card_congr (baseCompl d)]
  exact up_count_le _ (hd.map (baseCompl d))

theorem mixed_count_le_down (d : L → ℤ) (hd : Nonempty (Base d)) :
    Nat.card (Mixed d) ≤ ((Fintype.card L)^4 + (Fintype.card L)^2) *
      Nat.card (Down d) := by
  rw [compl_mixed d, compl_down d]
  exact mixed_count_le_up _ (hd.map (baseCompl d))

omit [DecidableEq L] in
/-- The base fiber agrees exactly with the existing natural-degree fiber. -/
def baseEquiv (d : L → ℕ) : Base (fun v => (d v : ℤ)) ≃ Realization d where
  toFun G := ⟨G.val, fun v => by
    have h := G.property v
    rw [zdeg_eq_vertexDegree] at h
    change (vertexDegree G.val v : ℤ) = (d v : ℤ) at h
    exact_mod_cast h⟩
  invFun G := ⟨G.val, fun v => by rw [zdeg_eq_vertexDegree, G.property v]⟩
  left_inv G := Subtype.ext rfl
  right_inv G := Subtype.ext rfl

omit [DecidableEq L] in
theorem base_count_eq (d : L → ℕ) :
    Nat.card (Base (fun v => (d v : ℤ))) = realizationCount d :=
  Nat.card_congr (baseEquiv d)

private theorem pair_degree_iff (d : L → ℕ) (G : SimpleGraph L) (i j : L)
    (hij : i ≠ j) :
    (∀ v, vertexDegree G v = raisePair d s(i, j) v) ↔
      (∀ v, zdeg G v = (d v : ℤ) + 1 * mark i v + 1 * mark j v) := by
  have h (v : L) : (raisePair d s(i, j) v : ℤ) =
      (d v : ℤ) + 1 * mark i v + 1 * mark j v := by
    by_cases hi : v = i
    · subst v
      simp [raisePair, mark, hij]
    · by_cases hj : v = j
      · subst v
        simp [raisePair, mark, hi]
      · simp [raisePair, mark, hi, hj]
  constructor
  · intro hg v
    rw [zdeg_eq_vertexDegree, hg v, h]
  · intro hg v
    have hh := hg v
    rw [zdeg_eq_vertexDegree, ← h] at hh
    exact_mod_cast hh

private def toUp (d : L → ℕ) :
    (Σ p : ↥(vertexPairs L), Realization (raisePair d p.val)) →
      Up (fun v => (d v : ℤ)) := fun ⟨p, G⟩ =>
  ⟨G.val, by
    obtain ⟨p, hp⟩ := p
    induction p using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := by simpa [vertexPairs] using hp
      exact ⟨i, j, hij, (pair_degree_iff d G.val i j hij).1 G.property⟩⟩

private theorem toUp_bijective (d : L → ℕ) : Function.Bijective (toUp d) := by
  classical
  constructor
  · rintro ⟨p, G⟩ ⟨q, H⟩ h
    have hgraph : G.val = H.val := congrArg Subtype.val h
    have hpq : p = q := by
      apply Subtype.ext
      apply Sym2.ext
      intro v
      have heq := G.property v
      rw [hgraph, H.property v] at heq
      unfold raisePair at heq
      by_cases hp : v ∈ p.val <;> by_cases hq : v ∈ q.val <;> simp_all
    subst q
    have hh : G = H := Subtype.ext hgraph
    subst H
    rfl
  · intro G
    obtain ⟨i, j, hij, h⟩ := G.property
    have hp : s(i, j) ∈ vertexPairs L := by simp [vertexPairs, hij]
    refine ⟨⟨⟨s(i, j), hp⟩, G.val, (pair_degree_iff d G.val i j hij).2 h⟩, ?_⟩
    exact Subtype.ext rfl

/-- Each graph has only one unordered pair of increased coordinates.
Thus the fixed-label disjoint union has the same cardinality as the sum
of the individual realization counts in PStableJoin. -/
theorem up_count_eq (d : L → ℕ) :
    Nat.card (Up (fun v => (d v : ℤ))) = upwardSum d := by
  classical
  let inst (p : ↥(vertexPairs L)) : Finite (Realization (raisePair d p.val)) :=
    inferInstanceAs (Finite {G : SimpleGraph L // ∀ v, vertexDegree G v = raisePair d p.val v})
  rw [← Nat.card_congr (Equiv.ofBijective (toUp d) (toUp_bijective d)), Nat.card_sigma]
  unfold upwardSum realizationCount
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach (vertexPairs L) (fun p => Nat.card (Realization (raisePair d p)))

/-- Realizations of the individual signed degree vectors. -/
def signedPair (d : L → ℤ) (a : ℤ) (p : Sym2 L) (v : L) : ℤ :=
  d v + if v ∈ p then a else 0

omit [Fintype L] in
private theorem signedPair_eq (d : L → ℤ) (a : ℤ) (i j v : L) (hij : i ≠ j) :
    signedPair d a s(i, j) v = d v + a * mark i v + a * mark j v := by
  by_cases hi : v = i
  · subst v
    simp [signedPair, mark, hij]
  · by_cases hj : v = j
    · subst v
      simp [signedPair, mark, hi]
    · simp [signedPair, mark, hi, hj]

private def toSameSign (d : L → ℤ) (a : ℤ) :
    (Σ p : ↥(vertexPairs L), Base (signedPair d a p.val)) → Perturbed d a a :=
  fun ⟨p, G⟩ => ⟨G.val, by
    obtain ⟨p, hp⟩ := p
    induction p using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := by simpa [vertexPairs] using hp
      exact ⟨i, j, hij, fun v => (G.property v).trans (signedPair_eq d a i j v hij)⟩⟩

private theorem toSameSign_bijective (d : L → ℤ) (a : ℤ) (ha : a ≠ 0) :
    Function.Bijective (toSameSign d a) := by
  classical
  constructor
  · rintro ⟨p, G⟩ ⟨q, H⟩ h
    have hgraph : G.val = H.val := congrArg Subtype.val h
    have hpq : p = q := by
      apply Subtype.ext
      apply Sym2.ext
      intro v
      have heq := G.property v
      rw [hgraph, H.property v] at heq
      unfold signedPair at heq
      by_cases hp : v ∈ p.val <;> by_cases hq : v ∈ q.val <;> simp_all
    subst q
    have hh : G = H := Subtype.ext hgraph
    subst H
    rfl
  · intro G
    obtain ⟨i, j, hij, h⟩ := G.property
    have hp : s(i, j) ∈ vertexPairs L := by simp [vertexPairs, hij]
    refine ⟨⟨⟨s(i, j), hp⟩, G.val, fun v => (h v).trans
      (signedPair_eq d a i j v hij).symm⟩, Subtype.ext rfl⟩

/-- The downward union counts each unordered pair exactly once, including
zero counts for negative prescribed degrees. -/
theorem down_count_eq (d : L → ℤ) :
    Nat.card (Down d) = ∑ p ∈ vertexPairs L, Nat.card (Base (signedPair d (-1) p)) := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective (toSameSign d (-1))
    (toSameSign_bijective d (-1) (by decide))), Nat.card_sigma]
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach (vertexPairs L) (fun p => Nat.card (Base (signedPair d (-1) p)))

/-- Ordered distinct pairs, with the first coordinate decreased. -/
abbrev OrderedPair (L : Type*) := {p : L × L // p.1 ≠ p.2}

def signedMixed (d : L → ℤ) (p : OrderedPair L) (v : L) : ℤ :=
  d v - mark p.val.1 v + mark p.val.2 v

private def toMixed (d : L → ℤ) :
    (Σ p : OrderedPair L, Base (signedMixed d p)) → Mixed d :=
  fun ⟨p, G⟩ => ⟨G.val, p.val.1, p.val.2, p.property, fun v => by
    rw [G.property v, signedMixed]
    ring⟩

omit [Fintype L] in
private theorem toMixed_bijective (d : L → ℤ) : Function.Bijective (toMixed d) := by
  classical
  constructor
  · rintro ⟨p, G⟩ ⟨q, H⟩ h
    have hgraph : G.val = H.val := congrArg Subtype.val h
    have hpq : p = q := by
      apply Subtype.ext
      apply Prod.ext
      · have heq := G.property p.val.1
        rw [hgraph, H.property p.val.1] at heq
        have hn : p.val.1 ≠ p.val.2 := p.property
        by_contra he
        have hl : signedMixed d p p.val.1 = d p.val.1 - 1 := by
          simp [signedMixed, mark, hn]
        have hr : signedMixed d q p.val.1 = d p.val.1 + mark q.val.2 p.val.1 := by
          simp [signedMixed, mark, he]
        rw [hl, hr] at heq
        have hz : 0 ≤ mark q.val.2 p.val.1 := by
          unfold mark
          split <;> omega
        omega
      · have heq := G.property p.val.2
        rw [hgraph, H.property p.val.2] at heq
        have hn : p.val.2 ≠ p.val.1 := p.property.symm
        by_contra he
        have hl : signedMixed d p p.val.2 = d p.val.2 + 1 := by
          simp [signedMixed, mark, hn]
        have hr : signedMixed d q p.val.2 = d p.val.2 - mark q.val.1 p.val.2 := by
          simp [signedMixed, mark, he]
        rw [hl, hr] at heq
        have hz : 0 ≤ mark q.val.1 p.val.2 := by
          unfold mark
          split <;> omega
        omega
    subst q
    have hh : G = H := Subtype.ext hgraph
    subst H
    rfl
  · intro G
    obtain ⟨i, j, hij, h⟩ := G.property
    refine ⟨⟨⟨(i, j), hij⟩, G.val, fun v => ?_⟩, Subtype.ext rfl⟩
    rw [h v, signedMixed]
    ring

/-- Each mixed graph determines its ordered pair of modified coordinates. -/
theorem mixed_count_eq (d : L → ℤ) :
    Nat.card (Mixed d) = ∑ p : OrderedPair L, Nat.card (Base (signedMixed d p)) := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective (toMixed d) (toMixed_bijective d)), Nat.card_sigma]

/-- The ratios in the appendix use a common positive denominator. -/
def upRatio (d : L → ℕ) : ℝ := (upwardRatio d : ℝ)

def downRatio (d : L → ℕ) : ℝ :=
  (Nat.card (Down (fun v => (d v : ℤ))) : ℝ) / realizationCount d

def mixedRatio (d : L → ℕ) : ℝ :=
  (Nat.card (Mixed (fun v => (d v : ℤ))) : ℝ) / realizationCount d

theorem upRatio_eq (d : L → ℕ) :
    upRatio d = (Nat.card (Up (fun v => (d v : ℤ))) : ℝ) / realizationCount d := by
  rw [up_count_eq]
  simp [upRatio, upwardRatio]

/-- Both normalized inequalities in the exact interface of the rescaling proof. -/
theorem appendixBounds (d : L → ℕ) (hd : Graphic d) :
    PStablePaddingScale.AppendixBounds (Fintype.card L : ℝ)
      (upRatio d) (downRatio d) (mixedRatio d) := by
  classical
  let dz : L → ℤ := fun v => (d v : ℤ)
  have hbase : Nonempty (Base dz) := hd.map (baseEquiv d).symm
  have hposNat : 0 < realizationCount d := (realizationCount_pos_iff d).2 hd
  let g : ℝ := realizationCount d
  have hg : 0 < g := by
    dsimp [g]
    exact_mod_cast hposNat
  let u : ℝ := Nat.card (Up dz)
  let v : ℝ := Nat.card (Down dz)
  let w : ℝ := Nat.card (Mixed dz)
  let n : ℝ := Fintype.card L
  have hu : u ≤ n ^ 2 * (w + g) := by
    have h := up_count_le dz hbase
    rw [base_count_eq d] at h
    dsimp [u, n, w, g]
    exact_mod_cast h
  have hv : v ≤ n ^ 2 * (w + g) := by
    have h := down_count_le dz hbase
    rw [base_count_eq d] at h
    dsimp [v, n, w, g]
    exact_mod_cast h
  have hwu : w ≤ (n ^ 4 + n ^ 2) * u := by
    dsimp [w, n, u]
    exact_mod_cast mixed_count_le_up dz hbase
  have hwv : w ≤ (n ^ 4 + n ^ 2) * v := by
    dsimp [w, n, v]
    exact_mod_cast mixed_count_le_down dz hbase
  rw [upRatio_eq]
  change PStablePaddingScale.AppendixBounds n (u / g) (v / g) (w / g)
  constructor
  · positivity
  · positivity
  · apply max_le
    · apply (div_le_iff₀ hg).2
      calc
        u ≤ n ^ 2 * (w + g) := hu
        _ = n ^ 2 * (w / g + 1) * g := by field_simp
    · apply (div_le_iff₀ hg).2
      calc
        v ≤ n ^ 2 * (w + g) := hv
        _ = n ^ 2 * (w / g + 1) * g := by field_simp
  · rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ n ^ 4 + n ^ 2)]
    apply le_min
    · apply (div_le_iff₀ hg).2
      calc
        w ≤ (n ^ 4 + n ^ 2) * u := hwu
        _ = ((n ^ 4 + n ^ 2) * (u / g)) * g := by field_simp
    · apply (div_le_iff₀ hg).2
      calc
        w ≤ (n ^ 4 + n ^ 2) * v := hwv
        _ = ((n ^ 4 + n ^ 2) * (v / g)) * g := by field_simp

/-- In particular the two ratios compare with exponent six at every nonempty
finite order, on actual simple graphs with the specified degrees. -/
theorem normalized_comparison (d : L → ℕ) (hd : Graphic d) (hn : 1 ≤ Fintype.card L) :
    upRatio d ≤ (Fintype.card L : ℝ)^6 * (2 * downRatio d + 1) ∧
    downRatio d ≤ (Fintype.card L : ℝ)^6 * (2 * upRatio d + 1) := by
  let n : ℝ := Fintype.card L
  have h1 : 1 ≤ n := by
    dsimp [n]
    exact_mod_cast hn
  obtain h := appendixBounds d hd
  have hp : n ^ 4 + n ^ 2 ≤ 2 * n ^ 4 := by
    linarith only [pow_le_pow_right₀ h1 (show 2 ≤ 4 by decide)]
  have hq : n ^ 2 ≤ n ^ 6 := pow_le_pow_right₀ h1 (by decide)
  have transfer (a b : ℝ) (ha : a ≤ max (upRatio d) (downRatio d))
      (hb : min (upRatio d) (downRatio d) ≤ b) (hb0 : 0 ≤ b) :
      a ≤ n ^ 6 * (2 * b + 1) := by
    calc
      a ≤ n ^ 2 * (mixedRatio d + 1) := ha.trans h.sameSign
      _ ≤ n ^ 2 * ((n ^ 4 + n ^ 2) * b + 1) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (h.mixedSign.trans (mul_le_mul_of_nonneg_left hb (by positivity))) le_rfl)
          (sq_nonneg n)
      _ ≤ n ^ 2 * (2 * n ^ 4 * b + 1) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hp hb0) le_rfl) (sq_nonneg n)
      _ = 2 * n ^ 6 * b + n ^ 2 := by ring
      _ ≤ n ^ 6 * (2 * b + 1) := by linarith only [hq]
  exact ⟨transfer _ _ (le_max_left _ _) (min_le_right _ _) h.down_nonneg,
    transfer _ _ (le_max_right _ _) (min_le_left _ _) h.up_nonneg⟩

end
end PStableAppendix

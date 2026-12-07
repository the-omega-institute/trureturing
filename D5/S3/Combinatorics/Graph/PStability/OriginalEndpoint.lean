/- GID: D5/S3/Combinatorics/Graph/PStability/OriginalEndpoint
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/PStability/OriginalEndpoint
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: No universal polynomial for arbitrary P-stable families of sorted degree sequences. -/

import D5.S3.Combinatorics.Graph.PStability.Join
import D5.S3.Combinatorics.Graph.PStability.HalfGraph
import D5.S3.Combinatorics.Graph.PStability.Appendix
import D5.S3.Combinatorics.Graph.PStability.PaddingScale
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Sym

/-!
# Conjecture 6.1 for arbitrary P-stable families

The carrier consists of sorted even-sum degree vectors. Relabeling the padded
half-graphs to `Fin n` preserves the upward ratio. The Appendix bounds then
apply on those same labels, and the downward ratio agrees with Equation (1).

Source: Erdős, Miklós and Soukup, *Fully graphic degree sequences and P-stable
degree sequences*, arXiv:2405.12013v2, Equation (1) and Conjecture 6.1.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PStableCompleteOriginal

open PStableJoin PStableAppendix PStablePaddingScale
open scoped BigOperators

noncomputable section

section Relabel

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
private theorem vertexDegree_relabel (e : V ≃ W) (G : SimpleGraph V) (v : V) :
    vertexDegree (e.simpleGraph G) (e v) = vertexDegree G v := by
  classical
  change vertexDegree (G.comap e.symm) (e v) = _
  rw [show G.comap e.symm = G.map e.toEmbedding from G.comap_symm e]
  change vertexDegree (G.map e.toEmbedding) (e.toEmbedding v) = _
  simp_rw [vertexDegree, ← SimpleGraph.ncard_neighborSet, SimpleGraph.neighborSet_map]
  exact Set.ncard_image_of_injective _ e.toEmbedding.injective

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
private theorem zdeg_relabel (e : V ≃ W) (G : SimpleGraph V) (v : V) :
    zdeg (e.simpleGraph G) (e v) = zdeg G v := by
  change zdeg (G.comap e.symm) (e v) = _
  rw [show G.comap e.symm = G.map e.toEmbedding from G.comap_symm e]
  change zdeg (G.map e.toEmbedding) (e.toEmbedding v) = _
  simp only [zdeg, SimpleGraph.neighborSet_map]
  exact congrArg (fun n : ℕ => (n : ℤ)) (Set.ncard_image_of_injective _ e.toEmbedding.injective)

/-- Fixed-label graph fibers are transported by the same vertex bijection. -/
def realizationRelabel (e : V ≃ W) (d : V → ℕ) :
    Realization d ≃ Realization (d ∘ e.symm) :=
  e.simpleGraph.subtypeEquiv (fun G => by
    constructor
    · intro h w
      obtain ⟨v, rfl⟩ := e.surjective w
      rw [vertexDegree_relabel, h]
      simp
    · intro h v
      have hv := h (e v)
      change vertexDegree (e.simpleGraph G) (e v) = (d ∘ e.symm) (e v) at hv
      rw [vertexDegree_relabel] at hv
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hv)

/-- Transport of signed perturbations includes impossible degree vectors. -/
def perturbedRelabel (e : V ≃ W) (d : V → ℤ) (a b : ℤ) :
    Perturbed d a b ≃ Perturbed (d ∘ e.symm) a b :=
  e.simpleGraph.subtypeEquiv (fun G => by
    constructor
    · rintro ⟨i, j, hij, h⟩
      refine ⟨e i, e j, e.injective.ne hij, ?_⟩
      intro w
      obtain ⟨v, rfl⟩ := e.surjective w
      rw [zdeg_relabel]
      simpa [mark] using h v
    · rintro ⟨i, j, hij, h⟩
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      refine ⟨i, j, fun he => hij (congrArg e he), ?_⟩
      intro v
      have hv := h (e v)
      change zdeg (e.simpleGraph G) (e v) =
        (d ∘ e.symm) (e v) + a * mark (e i) (e v) + b * mark (e j) (e v) at hv
      rw [zdeg_relabel] at hv
      simpa [mark] using hv)

omit [DecidableEq V] [DecidableEq W] in
private theorem count_relabel (e : V ≃ W) (d : V → ℕ) :
    realizationCount (d ∘ e.symm) = realizationCount d :=
  (Nat.card_congr (realizationRelabel e d)).symm

private theorem up_relabel (e : V ≃ W) (d : V → ℕ) :
    upRatio (d ∘ e.symm) = upRatio d := by
  rw [upRatio_eq, upRatio_eq, count_relabel]
  have h := (Nat.card_congr (perturbedRelabel e (fun v => (d v : ℤ)) 1 1)).symm
  change Nat.card (Up (fun w => (d (e.symm w) : ℤ))) =
    Nat.card (Up (fun v => (d v : ℤ))) at h
  simp only [Function.comp_apply, h]

end Relabel

/-- The individual degree vector in (1) uses signed arithmetic. -/
def decrease {n : ℕ} (d : Fin n → ℕ) (i j : Fin n) (v : Fin n) : ℤ :=
  (d v : ℤ) - (if v = i then 1 else 0) - (if v = j then 1 else 0)

/-- Eq. (1), with every increasing pair of labels counted exactly once. -/
def paperDown {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  ((∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    Nat.card (Base (decrease d p.1 p.2))) : ℝ) / realizationCount d

theorem downRatio_eq_paperDown {n : ℕ} (d : Fin n → ℕ) :
    downRatio d = paperDown d := by
  classical
  unfold downRatio paperDown
  rw [down_count_eq]
  have hpairs : vertexPairs (Fin n) =
      (Finset.univ : Finset (Fin n)).sym2.filter (fun p => ¬ p.IsDiag) := by
    ext p
    simp [vertexPairs]
  rw [hpairs, Finset.sum_sym2_filter_not_isDiag]
  have hindices : ((Finset.univ : Finset (Fin n)).offDiag.filter (fun p => p.1 < p.2)) =
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨ne_of_lt h, h⟩⟩
  rw [hindices]
  congr 2
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hlt := (Finset.mem_filter.mp hp).2
  have he : signedPair (fun v => (d v : ℤ)) (-1) s(p.1, p.2) = decrease d p.1 p.2 := by
    funext v
    have hne := ne_of_lt hlt
    by_cases h1 : v = p.1 <;> by_cases h2 : v = p.2
    · exact False.elim (hne (h1.symm.trans h2))
    all_goals simp [signedPair, decrease, Sym2.mem_iff, h1, h2, hne, Ne.symm hne, sub_eq_add_neg]
  rw [he]

/-- Degree sequences in the paper are nonincreasing nonnegative tuples of even sum.
Graphic members automatically satisfy the simple-graph degree bound. -/
def DegreeSequence := Σ n : ℕ, {d : Fin n → ℕ // Antitone d ∧ Even (∑ v, d v)}

/-- Number of prescribed labels. -/
def length (D : DegreeSequence) : ℕ := D.1
/-- Prescribed degrees in sorted order. -/
def degrees (D : DegreeSequence) : Fin (length D) → ℕ := D.2.val
/-- A simple graph on the prescribed labels realizes the vector. -/
def IsGraphic (D : DegreeSequence) : Prop := Graphic (degrees D)
def GraphicSequence := {D : DegreeSequence // IsGraphic D}

def graphicLength (D : GraphicSequence) : ℕ := length D.val
def graphicUp (D : GraphicSequence) : ℝ := upRatio (degrees D.val)
def graphicDown (D : GraphicSequence) : ℝ := downRatio (degrees D.val)
def graphicMixed (D : GraphicSequence) : ℝ := mixedRatio (degrees D.val)
/-- The downward ratio of Equation (1). -/
def partialRatio (D : DegreeSequence) : ℝ := paperDown (degrees D)

theorem graphic_degree_bound (D : DegreeSequence) (hd : IsGraphic D)
    (v : Fin (length D)) : degrees D v < length D := by
  obtain ⟨G⟩ := hd
  have h := vertexDegree_lt_card G.val v
  rw [G.property v, Fintype.card_fin] at h
  exact h

theorem graphic_denominator_pos (D : DegreeSequence) (hd : IsGraphic D) :
    0 < realizationCount (degrees D) :=
  (realizationCount_pos_iff _).2 hd

private theorem graphicDown_eq_partial (D : GraphicSequence) :
    graphicDown D = partialRatio D.val :=
  downRatio_eq_paperDown (degrees D.val)

private theorem even_of_graphic {n : ℕ} (d : Fin n → ℕ) (hd : Graphic d) :
    Even (∑ v, d v) := by
  classical
  obtain ⟨G⟩ := hd
  refine ⟨G.val.edgeFinset.card, ?_⟩
  calc
    ∑ v, d v = ∑ v, G.val.degree v := by
      apply Finset.sum_congr rfl
      intro v _
      exact (G.property v).symm
    _ = 2 * G.val.edgeFinset.card := G.val.sum_degrees_eq_twice_card_edges
    _ = _ := by omega

/-- Relabel a degree vector to sorted Fin labels. Sorting is a permutation. -/
def sortedLabels {V : Type*} [Fintype V] (d : V → ℕ) :
    Fin (Fintype.card V) ≃ V :=
  let base := (Fintype.equivFin V).symm
  (Tuple.sort (fun i => OrderDual.toDual (d (base i)))).trans base

theorem sortedLabels_antitone {V : Type*} [Fintype V] (d : V → ℕ) :
    Antitone (d ∘ sortedLabels d) := by
  let base := (Fintype.equivFin V).symm
  intro i j hij
  exact Tuple.monotone_sort (fun i => OrderDual.toDual (d (base i))) hij

def toGraphicSequence {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    (hd : Graphic d) : GraphicSequence := by
  let e := sortedLabels d
  have h : Graphic (d ∘ e) := by
    unfold Graphic
    simpa using hd.map (realizationRelabel e.symm d)
  exact ⟨⟨Fintype.card V, d ∘ e, sortedLabels_antitone d, even_of_graphic _ h⟩, h⟩

private theorem toGraphicSequence_up {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    (hd : Graphic d) : graphicUp (toGraphicSequence d hd) = upRatio d := by
  change upRatio (d ∘ sortedLabels d) = upRatio d
  simpa using up_relabel (sortedLabels d).symm d

private theorem halfGraphGraphic (m : ℕ) : Graphic (PStableHalfGraph.halfDegree m) :=
  ⟨⟨PStableHalfGraph.halfGraph m, PStableHalfGraph.halfGraph_realizes m⟩⟩

private theorem paddedGraphic (m t : ℕ) :
    Graphic (paddedDegree (W := Fin t) (PStableHalfGraph.halfDegree m)) :=
  (halfGraphGraphic m).map (realizationEquiv (W := Fin t) _)

/-- A half-graph with `t` universal vertices, relabeled in nonincreasing degree order. -/
def paddedSequence (m t : ℕ) : GraphicSequence :=
  toGraphicSequence (paddedDegree (W := Fin t) (PStableHalfGraph.halfDegree m))
    (paddedGraphic m t)

/-- The half-graph lower bound, exact padding ratio, and Appendix bounds on the sorted carrier. -/
def halfGraphPadding : HalfGraphPadding graphicLength graphicUp graphicDown graphicMixed where
  sourceRatio m := (upwardRatio (PStableHalfGraph.halfDegree m) : ℝ)
  pad := paddedSequence
  length_pad m _ t := by
    change Fintype.card (PStableHalfGraph.Labels m ⊕ Fin t) = 2 * m + t
    simp only [PStableHalfGraph.Labels, Fintype.card_sum, Fintype.card_fin]
    omega
  up_pad m _ t :=
    (toGraphicSequence_up _ (paddedGraphic m t)).trans
      (congrArg (fun r : ℚ => (r : ℝ))
        (upwardRatio_paddedDegree (W := Fin t) _ (halfGraphGraphic m)).1)
  halfGraph_lower := PStableHalfGraph.sourceRatio_lower
  appendix m _ t := by
    let D := paddedSequence m t
    have h := appendixBounds (degrees D.val) D.property
    simpa only [Fintype.card_fin, graphicLength, graphicUp, graphicDown, graphicMixed] using h

/-- The conjecture ranges over all families, including nongraphic members. -/
def PaperPStable (family : Set DegreeSequence) : Prop :=
  ∃ q : Polynomial ℝ, ∀ D ∈ family, IsGraphic D → partialRatio D ≤ q.eval (length D : ℝ)

/-- Conjecture 6.1 with family-dependent finite exceptions. -/
def PaperUniversalBound : Prop :=
  ∃ p : Polynomial ℝ, ∀ family : Set DegreeSequence, PaperPStable family →
    {D | D ∈ family ∧ IsGraphic D ∧ p.eval (length D : ℝ) < partialRatio D}.Finite

/-- For every degree bound one family works for all polynomials of that degree.
Every member is graphic, the lengths are unbounded, and every sufficiently
long member violates each polynomial's bound. -/
theorem paper_family_above_degree (d : ℕ) :
    ∃ family : Set DegreeSequence, PaperPStable family ∧
      (∀ D ∈ family, IsGraphic D) ∧
      (∀ cutoff : ℕ, ∃ D ∈ family, cutoff ≤ length D) ∧
      ∀ p : Polynomial ℝ, p.natDegree ≤ d →
        ∃ cutoff : ℕ, ∀ D ∈ family, cutoff ≤ length D → p.eval (length D : ℝ) < partialRatio D := by
  obtain ⟨family, stable, unbounded, violations⟩ :=
    stable_family_above_degree halfGraphPadding d
  let F : Set DegreeSequence := Subtype.val '' family
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := stable
    refine ⟨q, ?_⟩
    rintro D ⟨E, hE, rfl⟩ _
    rw [← graphicDown_eq_partial E]
    exact hq E hE
  · rintro D ⟨E, hE, rfl⟩
    exact E.property
  · intro cutoff
    obtain ⟨E, hE, hlen⟩ := unbounded cutoff
    exact ⟨E.val, ⟨E, hE, rfl⟩, hlen⟩
  · intro p hp
    obtain ⟨cutoff, hcutoff⟩ := violations p hp
    refine ⟨cutoff, ?_⟩
    rintro D ⟨E, hE, rfl⟩ hlen
    rw [← graphicDown_eq_partial E]
    exact hcutoff E hE hlen

/-- Every proposed polynomial fails on infinitely many graphic members of a P-stable family. -/
theorem paper_infinitely_many_violations (p : Polynomial ℝ) :
    ∃ family : Set DegreeSequence, PaperPStable family ∧
      (∀ D ∈ family, IsGraphic D) ∧
      ¬ {D | D ∈ family ∧ IsGraphic D ∧ p.eval (length D : ℝ) < partialRatio D}.Finite := by
  obtain ⟨family, stable, graphic, unbounded, violations⟩ := paper_family_above_degree p.natDegree
  refine ⟨family, stable, graphic, ?_⟩
  intro finite
  obtain ⟨B, hB⟩ := (finite.image length).bddAbove
  obtain ⟨cutoff, hcutoff⟩ := violations p le_rfl
  obtain ⟨D, hD, hlen⟩ := unbounded (max cutoff (B + 1))
  have hbad := hcutoff D hD ((le_max_left _ _).trans hlen)
  have hle : length D ≤ B := hB ⟨D, ⟨hD, graphic D hD, hbad⟩, rfl⟩
  have hgt : B + 1 ≤ length D := (le_max_right _ _).trans hlen
  omega

/-- The unrestricted clause of Conjecture 6.1 is false, even with finite exceptions. -/
theorem paper_no_universal_polynomial : ¬ PaperUniversalBound := by
  rintro ⟨p, universal⟩
  obtain ⟨family, stable, _, violations⟩ := paper_infinitely_many_violations p
  exact violations (universal family stable)

end
end PStableCompleteOriginal

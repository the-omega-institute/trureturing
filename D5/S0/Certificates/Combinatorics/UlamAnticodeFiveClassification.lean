/- GID: D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification
   generality: I
   mirror-B: D5/B/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: The upper bound for admissible five-symbol Ulam anticodes via the anchored certificate. -/

module

public import D5.S0.Certificates.Combinatorics.UlamAnticodeFiveCertificate

import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Lean.Elab.Tactic.Omega

/-!
The word embedding carries admissibility and cardinality from permutation
families to the word families used by `exists_anchored_relabel`. The rank
preimage of a sufficiently large relabelled family is a certified target.
This gives the upper-bound clause of `Result` from `WordBinding`.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S0.Certificates.Combinatorics.UlamAnticodeFiveClassification

open UlamAnticodeFive (Word anchor HasCommonSubsequence relabel exists_anchored_relabel)
open UlamAnticodeFive renaming Admissible → WordAdmissible
open UlamAnticodeFiveCertificate

/-- Read a permutation as a word in position order. -/
def wordEmbedding : Permutation ↪ Word where
  toFun := word
  inj' := by
    intro p q hpq
    apply Equiv.ext
    have h : List.ofFn (fun i => p i) = List.ofFn (fun i => q i) := hpq
    exact congrFun (List.ofFn_injective h)

theorem word_perm_anchor (p : Permutation) : (word p).Perm anchor := by
  rw [word, List.ofFn_eq_map, anchor]
  exact Equiv.Perm.map_finRange_perm p

theorem exists_word_of_perm_anchor {w : Word} (hw : w.Perm anchor) :
    ∃ p : Permutation, word p = w := by
  have hlen : w.length = 5 := hw.length_eq.trans List.length_finRange
  let readWord : Fin w.length ≃ Fin 5 :=
    List.Nodup.getEquivOfForallMemList w
      (hw.nodup_iff.mpr (List.nodup_finRange 5))
      (fun a => hw.mem_iff.mpr (List.mem_finRange a))
  refine ⟨(finCongr hlen.symm).trans readWord, ?_⟩
  change (List.ofFn fun i : Fin 5 => w.get (Fin.cast hlen.symm i)) = w
  exact (List.ofFn_congr hlen w.get).symm.trans (List.ofFn_get w)

/-- The permutation admissibility conditions give the checked word-family conditions. -/
theorem admissible_map_word {F : Family} (hF : Admissible F) :
    WordAdmissible (F.map wordEmbedding) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
    exact word_perm_anchor p
  · intro u hu v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hv
    apply (common_iff_hasCommonSubsequence 3 (word p) (word q)).1
    by_cases hpq : p = q
    · subst q
      have hTake : ((word p).take 3).length = 3 := by
        apply List.length_take_of_le
        rw [word, List.length_ofFn]
        decide
      exact ⟨(word p).take 3, hTake, List.take_sublist 3 _, List.take_sublist 3 _⟩
    · exact hF.1 p hp q hq hpq
  · intro a b c _ _ _
    obtain ⟨p, hp⟩ := Classical.not_forall.mp (hF.2.1 [a, b, c] rfl)
    obtain ⟨hpF, hpMiss⟩ := Classical.not_imp.mp hp
    refine ⟨word p, Finset.mem_map_of_mem wordEmbedding hpF, ?_⟩
    intro hmem
    exact hpMiss (List.mem_sublistsLen.mp hmem).1
  · intro center hCenter
    obtain ⟨c, hc⟩ := exists_word_of_perm_anchor hCenter
    obtain ⟨p, hp⟩ := Classical.not_forall.mp (hF.2.2 c)
    obtain ⟨hpF, hpFar⟩ := Classical.not_imp.mp hp
    refine ⟨word p, Finset.mem_map_of_mem wordEmbedding hpF, ?_⟩
    rw [← hc]
    rintro ⟨s, hsCenter, hsWord⟩
    exact hpFar ((common_iff_hasCommonSubsequence 4 _ _).2 ⟨s, hsWord, hsCenter⟩)

/-- The ranks whose words occur in the given family. -/
def anchoredRankFamily (G : Finset Word) : Finset Vertex :=
  Finset.univ.filter fun v => vertexWord v ∈ G

theorem mem_anchoredRankFamily {G : Finset Word} {v : Vertex} :
    v ∈ anchoredRankFamily G ↔ vertexWord v ∈ G := by
  simp [anchoredRankFamily]

/-- Reading the selected ranks as words recovers the original family. -/
theorem map_anchoredRankFamily (e : Vertex ≃ Permutation)
    (he : ∀ v : Vertex, word (e v) = vertexWord v) {G : Finset Word}
    (hWords : ∀ w ∈ G, w.Perm anchor) :
    (anchoredRankFamily G).map (e.toEmbedding.trans wordEmbedding) = G := by
  ext w
  constructor
  · intro hw
    obtain ⟨v, hv, hRead⟩ := Finset.mem_map.mp hw
    have hvw : vertexWord v = w := (he v).symm.trans hRead
    rw [← hvw]
    exact mem_anchoredRankFamily.mp hv
  · intro hw
    obtain ⟨p, hp⟩ := exists_word_of_perm_anchor (hWords w hw)
    obtain ⟨v, hv⟩ := e.surjective p
    have hRead : word (e v) = w := (congrArg word hv).trans hp
    have hvw : vertexWord v = w := (he v).symm.trans hRead
    refine Finset.mem_map.mpr ⟨v, mem_anchoredRankFamily.mpr ?_, hRead⟩
    rw [hvw]
    exact hw

private theorem anchoredRankFamily_card (e : Vertex ≃ Permutation)
    (he : ∀ v : Vertex, word (e v) = vertexWord v) {G : Finset Word}
    (hWords : ∀ w ∈ G, w.Perm anchor) :
    (anchoredRankFamily G).card = G.card := by
  calc
    (anchoredRankFamily G).card =
        ((anchoredRankFamily G).map (e.toEmbedding.trans wordEmbedding)).card :=
      (Finset.card_map _).symm
    _ = G.card := congrArg Finset.card (map_anchoredRankFamily e he hWords)

private theorem vertexWord_zero : vertexWord (0 : Vertex) = anchor := by
  decide +kernel

private theorem edge_eq_true_iff (u v : Vertex) :
    edge u v = true ↔
      u ≠ v ∧ HasCommonSubsequence 3 (vertexWord u) (vertexWord v) := by
  rw [edge, Bool.and_eq_true, decide_eq_true_eq, shared_iff, common_iff_hasCommonSubsequence]

private theorem cylinderCodes_eq_anchor_codes :
    cylinderCodes.toFinset = ((anchor.sublistsLen 3).map code).toFinset := by
  decide +kernel

private theorem triple_eq_of_code_eq {s t : Word}
    (hs : s.length = 3) (ht : t.length = 3) (h : code s = code t) : s = t := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hs
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp ht
  simp only [code, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at h
  have ha : a.val < 5 := a.isLt
  have hb : b.val < 5 := b.isLt
  have hc : c.val < 5 := c.isLt
  have hx : x.val < 5 := x.isLt
  have hy : y.val < 5 := y.isLt
  have hz : z.val < 5 := z.isLt
  have hax : a.val = x.val := by omega
  have hby : b.val = y.val := by omega
  have hcz : c.val = z.val := by omega
  rw [Fin.ext hax, Fin.ext hby, Fin.ext hcz]

private theorem mem_cylinder_iff (v : Vertex) {t : Word} (ht : t.length = 3) :
    v ∈ (Finset.univ.filter fun x =>
      ((vertexWord x).sublistsLen 3).any (fun s => code s == code t) = true) ↔
    t ∈ (vertexWord v).sublistsLen 3 := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨s, hs, hcode⟩
    have heq := triple_eq_of_code_eq (List.mem_sublistsLen.mp hs).2 ht hcode
    simpa only [heq] using hs
  · intro hs
    exact ⟨t, hs, rfl⟩

private theorem anchored_rank_escapes_cylinders (e : Vertex ≃ Permutation)
    (he : ∀ v : Vertex, word (e v) = vertexWord v) {G : Finset Word}
    (hG : WordAdmissible G) : ∀ C ∈ cylinders, ¬ anchoredRankFamily G ⊆ C := by
  intro C hC
  unfold cylinders at hC
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hC
  have ht' : t ∈ ((anchor.sublistsLen 3).map code).toFinset := by
    rw [← cylinderCodes_eq_anchor_codes]
    exact List.mem_toFinset.mpr ht
  obtain ⟨triple, hTriple, hCode⟩ := List.mem_map.mp (List.mem_toFinset.mp ht')
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp (List.mem_sublistsLen.mp hTriple).2
  have hDistinct : ([a, b, c] : Word).Nodup :=
    List.Nodup.sublist (List.mem_sublistsLen.mp hTriple).1 (List.nodup_finRange 5)
  have hab : a ≠ b := fun h =>
    (List.nodup_cons.mp hDistinct).1 (List.mem_cons.mpr (Or.inl h))
  have hac : a ≠ c := fun h =>
    (List.nodup_cons.mp hDistinct).1 (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr h)))
  have hbc : b ≠ c := fun h =>
    (List.nodup_cons.mp (List.nodup_cons.mp hDistinct).2).1 (List.mem_singleton.mpr h)
  obtain ⟨w, hw, hmiss⟩ := hG.2.2.1 a b c hab hac hbc
  have hwRanked : w ∈ (anchoredRankFamily G).map (e.toEmbedding.trans wordEmbedding) := by
    rw [map_anchoredRankFamily e he hG.1]
    exact hw
  obtain ⟨v, hv, hRead⟩ := Finset.mem_map.mp hwRanked
  have hvw : vertexWord v = w := (he v).symm.trans hRead
  intro hSubset
  apply hmiss
  rw [← hvw]
  apply (mem_cylinder_iff v (t := [a, b, c]) rfl).1
  simpa only [hCode] using hSubset hv

/-- An anchored admissible word family of size at least eighteen is a certificate target. -/
theorem anchored_word_coverage (e : Vertex ≃ Permutation)
    (he : ∀ v : Vertex, word (e v) = vertexWord v) {G : Finset Word}
    (hG : WordAdmissible G) (hAnchor : anchor ∈ G) (hLarge : 18 ≤ G.card) :
    G.card = 18 ∧ anchoredRankFamily G ∈ targets := by
  have hCard := anchoredRankFamily_card e he hG.1
  have hZero : (0 : Vertex) ∈ anchoredRankFamily G :=
    mem_anchoredRankFamily.mpr (by simpa only [vertexWord_zero] using hAnchor)
  have hClique : Clique edge (anchoredRankFamily G) := by
    intro u hu v hv hne
    exact (edge_eq_true_iff u v).2
      ⟨hne, hG.2.1 _ (mem_anchoredRankFamily.mp hu) _ (mem_anchoredRankFamily.mp hv)⟩
  have hRankLarge : 18 ≤ (anchoredRankFamily G).card := by
    rw [hCard]
    exact hLarge
  obtain ⟨hExact, hTarget⟩ := anchored_coverage accepted_eq_true hZero hClique
    (anchored_rank_escapes_cylinders e he hG) hRankLarge
  exact ⟨hCard.symm.trans hExact, hTarget⟩

/-- An admissible permutation family of size at least eighteen relabels to a target. -/
theorem anchored_target_of_admissible (hBinding : WordBinding) {F : Family}
    (hF : Admissible F) (hLarge : 18 ≤ F.card) :
    F.card = 18 ∧ ∃ labels : Permutation,
      anchoredRankFamily ((F.map wordEmbedding).map (relabel labels)) ∈ targets := by
  obtain ⟨e, he⟩ := hBinding
  obtain ⟨labels, hAnchor, hCard, hG⟩ := exists_anchored_relabel (admissible_map_word hF)
  have hCardF : ((F.map wordEmbedding).map (relabel labels)).card = F.card :=
    hCard.trans (Finset.card_map wordEmbedding)
  have hLarge' : 18 ≤ ((F.map wordEmbedding).map (relabel labels)).card := by
    rw [hCardF]
    exact hLarge
  obtain ⟨hExact, hTarget⟩ := anchored_word_coverage e he hG hAnchor hLarge'
  exact ⟨hCardF.symm.trans hExact, ⟨labels, hTarget⟩⟩

/-- The upper-bound clause of `Result`. -/
theorem upper_bound (hBinding : WordBinding) : ∀ F : Family, Admissible F → F.card ≤ 18 := by
  intro F hF
  by_cases hLarge : 18 ≤ F.card
  · exact le_of_eq (anchored_target_of_admissible hBinding hF hLarge).1
  · exact (Nat.lt_of_not_ge hLarge).le

end D5.S0.Certificates.Combinatorics.UlamAnticodeFiveClassification

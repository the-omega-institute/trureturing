/- GID: D5/S0/Certificates/Combinatorics/UlamAnticodeFiveWordBinding
   generality: I
   mirror-B: D5/B/S0/Certificates/Combinatorics/UlamAnticodeFiveWordBinding
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: The certificate's lexicographic ranks bijectively index permutations of five symbols. -/

module

public import D5.S0.Certificates.Combinatorics.UlamAnticodeFiveCertificate

import Mathlib.Data.List.OfFn

/-!
Each rank reads the word at the same index in the certificate's array.
The closed checks count its 120 rows, verify that each is a permutation
word, and check distinctness using 7,140 pairs of rows. The resulting
injection is onto because there are exactly `5!` permutations.
-/

public section

set_option autoImplicit false

namespace D5.S0.Certificates.Combinatorics.UlamAnticodeFiveWordBinding

open UlamAnticodeFive (Word)
open UlamAnticodeFiveCertificate (Symbol Vertex Permutation word words vertexWord)

private theorem table_length : words.toList.length = 120 := by
  decide +kernel

private theorem table_nodup : words.toList.Nodup := by
  decide +kernel

private theorem table_valid :
    words.toList.all (fun xs => xs.isPerm (List.finRange 5)) = true := by
  decide +kernel

private theorem vertexWord_zero : vertexWord (0 : Vertex) = List.finRange 5 := by
  decide +kernel

private theorem rank_lt (v : Vertex) : v.val < words.toList.length := by
  rw [table_length]
  exact v.isLt

private theorem vertexWord_eq_getElem (v : Vertex) :
    vertexWord v = words.toList[v.val]'(rank_lt v) := by
  change (words[v.val]?).getD [] = _
  rw [← Array.getElem?_toList, getElem?_pos words.toList v.val (rank_lt v), Option.getD_some]

private theorem vertexWord_perm (v : Vertex) : (vertexWord v).Perm (List.finRange 5) := by
  rw [vertexWord_eq_getElem]
  exact List.isPerm_iff.mp (List.all_eq_true.mp table_valid _ (List.getElem_mem (rank_lt v)))

private def letter (xs : Word) (hxs : xs.Perm (List.finRange 5)) (i : Symbol) : Symbol :=
  xs[i.val]'(by
    rw [hxs.length_eq, List.length_finRange]
    exact i.isLt)

private noncomputable def permutationOfWord (xs : Word)
    (hxs : xs.Perm (List.finRange 5)) : Permutation :=
  Equiv.ofBijective (letter xs hxs) (by
    apply Function.Injective.bijective_of_finite
    intro i j hij
    have hlen : xs.length = 5 := hxs.length_eq.trans List.length_finRange
    have hi : i.val < xs.length := by simpa only [hlen] using i.isLt
    have hj : j.val < xs.length := by simpa only [hlen] using j.isLt
    have hn := hxs.nodup_iff.mpr (List.nodup_finRange 5)
    exact Fin.ext (hn.eq_of_getElem_eq hi hj hij))

private theorem word_permutationOfWord (xs : Word) (hxs : xs.Perm (List.finRange 5)) :
    word (permutationOfWord xs hxs) = xs := by
  change List.ofFn (letter xs hxs) = xs
  apply List.ext_getElem
  · exact List.length_ofFn.trans (hxs.length_eq.trans List.length_finRange).symm
  · intro i hi hj
    simp only [List.getElem_ofFn, letter]

private noncomputable def vertexPermutation (v : Vertex) : Permutation :=
  permutationOfWord (vertexWord v) (vertexWord_perm v)

private theorem word_vertexPermutation (v : Vertex) :
    word (vertexPermutation v) = vertexWord v :=
  word_permutationOfWord _ _

private theorem vertexPermutation_injective : Function.Injective vertexPermutation := by
  intro u v huv
  have hwords := congrArg word huv
  simp only [word_vertexPermutation, vertexWord_eq_getElem] at hwords
  exact Fin.ext (table_nodup.eq_of_getElem_eq (rank_lt u) (rank_lt v) hwords)

/-- The certificate ranks index all permutations in their original word order. -/
theorem wordBinding : UlamAnticodeFiveCertificate.WordBinding := by
  have hcard : Fintype.card Vertex = Fintype.card Permutation := by
    calc
      Fintype.card Vertex = 120 := Fintype.card_fin 120
      _ = Nat.factorial 5 := rfl
      _ = Fintype.card Permutation := by rw [Fintype.card_perm, Fintype.card_fin]
  have hbij : Function.Bijective vertexPermutation :=
    (Fintype.bijective_iff_injective_and_card vertexPermutation).2
      ⟨vertexPermutation_injective, hcard⟩
  exact ⟨Equiv.ofBijective vertexPermutation hbij, word_vertexPermutation⟩

/-- Rank zero is the identity for every equivalence satisfying the word binding. -/
theorem wordBinding_rank_zero {e : Vertex ≃ Permutation}
    (he : ∀ v : Vertex, word (e v) = vertexWord v) :
    e (0 : Vertex) = Equiv.refl Symbol := by
  have hword : List.ofFn (fun i : Symbol => e 0 i) = List.ofFn (fun i : Symbol => i) :=
    (he 0).trans vertexWord_zero
  exact Equiv.ext (congrFun (List.ofFn_injective hword))

end D5.S0.Certificates.Combinatorics.UlamAnticodeFiveWordBinding

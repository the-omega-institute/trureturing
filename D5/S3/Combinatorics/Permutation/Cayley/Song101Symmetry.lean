/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song101Symmetry
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song101Symmetry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reversal and complementation preserve exact-block counts and give the eight-pattern orbit union. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation
public import D5.S3.Combinatorics.Permutation.Cayley.Song101Recurrence
import Mathlib.Order.Fin.Basic

namespace D5.S3.Combinatorics.Permutation.Cayley.Song101Symmetry

open MaximumAvoidanceRefutation Song101Last Song101Minimum Song101Recurrence
set_option autoImplicit false

@[expose] public def reverseWord {n k : ℕ} (w : Fin n → Fin k) : Fin n → Fin k := w ∘ Fin.rev

@[expose] public def complementWord {n k : ℕ} (w : Fin n → Fin k) : Fin n → Fin k := Fin.rev ∘ w

private theorem reverse_involutive (n k : ℕ) :
    Function.Involutive (reverseWord : (Fin n → Fin k) → _) :=
  fun w => funext fun i => congrArg w (Fin.rev_rev i)

private theorem complement_involutive (n k : ℕ) :
    Function.Involutive (complementWord : (Fin n → Fin k) → _) :=
  fun w => funext fun i => Fin.rev_rev (w i)

theorem surjective_reverse_iff {n k : ℕ} (w : Fin n → Fin k) :
    Function.Surjective (reverseWord w) ↔ Function.Surjective w := by
  constructor
  · intro h
    exact (reverse_involutive n k w) ▸ h.comp Fin.rev_surjective
  · intro h
    exact h.comp Fin.rev_surjective

theorem surjective_complement_iff {n k : ℕ} (w : Fin n → Fin k) :
    Function.Surjective (complementWord w) ↔ Function.Surjective w := by
  constructor
  · intro h
    exact (complement_involutive n k w) ▸ Fin.rev_surjective.comp h
  · intro h
    exact Fin.rev_surjective.comp h

public def reversePattern {m : ℕ} (p : CayleyWord m) : CayleyWord m :=
  ⟨p.1, reverseWord p.2.1, (surjective_reverse_iff _).2 p.2.2⟩

public def complementPattern {m : ℕ} (p : CayleyWord m) : CayleyWord m :=
  ⟨p.1, complementWord p.2.1, (surjective_complement_iff _).2 p.2.2⟩

private theorem opposite_lt_fin {k a : ℕ} {x y : Fin k} {u v : Fin a}
    (hlt : x < y ↔ u < v) (heq : x = y ↔ u = v) : y < x ↔ v < u := by
  rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, hlt, heq]

private theorem contains_reverse {m n a k : ℕ} {p : Fin m → Fin a} {w : Fin n → Fin k}
    (h : Contains p w) : Contains (reverseWord p) (reverseWord w) := by
  obtain ⟨e, he, horder⟩ := h
  let e' : Fin m → Fin n := fun i => (e i.rev).rev
  refine ⟨e', fun i j hij => Fin.rev_strictAnti (he (Fin.rev_strictAnti hij)), ?_⟩
  intro i j hij
  have h := horder j.rev i.rev (Fin.rev_strictAnti hij)
  simp only [reverseWord, Function.comp_apply, e', Fin.rev_rev]
  exact ⟨opposite_lt_fin h.1 h.2, eq_comm.trans (h.2.trans eq_comm)⟩

public theorem contains_reverse_iff {m n a k : ℕ} (p : Fin m → Fin a) (w : Fin n → Fin k) :
    Contains (reverseWord p) (reverseWord w) ↔ Contains p w := by
  refine ⟨fun h => ?_, contains_reverse⟩
  have hh := contains_reverse h
  rwa [reverse_involutive m a p, reverse_involutive n k w] at hh

private theorem contains_complement {m n a k : ℕ} {p : Fin m → Fin a}
    {w : Fin n → Fin k} (h : Contains p w) :
    Contains (complementWord p) (complementWord w) := by
  obtain ⟨e, he, horder⟩ := h
  refine ⟨e, he, fun i j hij => ?_⟩
  have h := horder i j hij
  simp only [complementWord, Function.comp_apply, Fin.rev_lt_rev, Fin.rev_inj]
  exact ⟨opposite_lt_fin h.1 h.2, h.2⟩

public theorem contains_complement_iff {m n a k : ℕ} (p : Fin m → Fin a) (w : Fin n → Fin k) :
    Contains (complementWord p) (complementWord w) ↔ Contains p w := by
  refine ⟨fun h => ?_, contains_complement⟩
  have hh := contains_complement h
  rwa [complement_involutive m a p, complement_involutive n k w] at hh

public theorem rankAvoiderCount_reverse {m : ℕ} (n k : ℕ) (p : CayleyWord m) :
    rankAvoiderCount n k (reversePattern p) = rankAvoiderCount n k p := by
  classical
  symm
  apply Finset.card_bijective _ (reverse_involutive n k).bijective
  intro w
  rw [rankAvoiders, rankAvoiders]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (_ ∧ ¬ Contains p.2.1 w) ↔
    (Function.Surjective (reverseWord w) ∧ ¬ Contains (reverseWord p.2.1) (reverseWord w))
  rw [surjective_reverse_iff, contains_reverse_iff]

public theorem rankAvoiderCount_complement {m : ℕ} (n k : ℕ) (p : CayleyWord m) :
    rankAvoiderCount n k (complementPattern p) = rankAvoiderCount n k p := by
  classical
  symm
  apply Finset.card_bijective _ (complement_involutive n k).bijective
  intro w
  rw [rankAvoiders, rankAvoiders]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (_ ∧ ¬ Contains p.2.1 w) ↔
    (Function.Surjective (complementWord w) ∧ ¬ Contains (complementWord p.2.1) (complementWord w))
  rw [surjective_complement_iff, contains_complement_iff]

@[expose] public def pattern2111 : CayleyWord 4 := ⟨2, ![1, 0, 0, 0], by decide⟩
@[expose] public def pattern2221 : CayleyWord 4 := ⟨2, ![1, 1, 1, 0], by decide⟩
@[expose] public def pattern1222 : CayleyWord 4 := ⟨2, ![0, 1, 1, 1], by decide⟩
@[expose] public def pattern1211 : CayleyWord 4 := ⟨2, ![0, 1, 0, 0], by decide⟩
@[expose] public def pattern2212 : CayleyWord 4 := ⟨2, ![1, 1, 0, 1], by decide⟩
@[expose] public def pattern2122 : CayleyWord 4 := ⟨2, ![1, 0, 1, 1], by decide⟩

private theorem pattern2111_eq : pattern2111 = reversePattern pattern1112 := by
  apply congrArg (Sigma.mk (β := RankedWord 4) 2)
  apply Subtype.ext
  decide

private theorem pattern2221_eq : pattern2221 = complementPattern pattern1112 := by
  apply congrArg (Sigma.mk (β := RankedWord 4) 2)
  apply Subtype.ext
  decide

private theorem pattern1222_eq : pattern1222 = complementPattern pattern2111 := by
  apply congrArg (Sigma.mk (β := RankedWord 4) 2)
  apply Subtype.ext
  decide

private theorem pattern1211_eq : pattern1211 = reversePattern pattern1121 := by
  apply congrArg (Sigma.mk (β := RankedWord 4) 2)
  apply Subtype.ext
  decide

private theorem pattern2212_eq : pattern2212 = complementPattern pattern1121 := by
  apply congrArg (Sigma.mk (β := RankedWord 4) 2)
  apply Subtype.ext
  decide

private theorem pattern2122_eq : pattern2122 = complementPattern pattern1211 := by
  apply congrArg (Sigma.mk (β := RankedWord 4) 2)
  apply Subtype.ext
  decide

/-- The eight length-four patterns with three equal letters and one different letter. -/
@[expose] public def triplePatterns : List (CayleyWord 4) :=
  [pattern1112, pattern1121, pattern1211, pattern2111,
    pattern2221, pattern2212, pattern2122, pattern1222]

/-- All eight patterns have the same avoidance count at every length and exact maximum. -/
public theorem rankAvoiderCount_triplePatterns (n k : ℕ) (p : CayleyWord 4)
    (hp : p ∈ triplePatterns) : rankAvoiderCount n k p = rankAvoiderCount n k pattern1112 := by
  simp only [triplePatterns, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pattern2111_eq, pattern2221_eq, pattern1222_eq, pattern1211_eq, pattern2212_eq,
      pattern2122_eq, rankAvoiderCount_reverse, rankAvoiderCount_complement,
      ← native_exact_maximum_1112_eq_1121]

end D5.S3.Combinatorics.Permutation.Cayley.Song101Symmetry

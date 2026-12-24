/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song101LengthFive
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song101LengthFive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Permutation/Cayley/Song101LengthFive.claim; result=D5/S3/Combinatorics/Permutation/Cayley/Song101LengthFive.result; claim=D5/S3/Combinatorics/Permutation/Cayley/Song101LengthFive.claim
   digest: The length-five coefficient excludes outside matches and gives the full exact-maximum equivalence class of 1112. -/

module

import all D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation
import D5.S3.Combinatorics.Permutation.Cayley.Song101Last
public import D5.S3.Combinatorics.Permutation.Cayley.Song101Symmetry
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin

namespace D5.S3.Combinatorics.Permutation.Cayley.Song101LengthFive

open MaximumAvoidanceRefutation Song101Last Song101Symmetry
set_option autoImplicit false

/-- A length-four pattern outside the eight-pattern class matches the separating coefficient. -/
@[expose] public def claim : Prop :=
  ∃ p : CayleyWord 4, p ∉ triplePatterns ∧ rankAvoiderCount 5 3 p = 137

private def countAtThree {a : ℕ} (w : Fin 4 → Fin a) : ℕ :=
  (words 3 5).countP fun host => onto host && !containsAfterDeletion w host

private theorem countAtThree_eq (p : CayleyWord 4) :
    rankAvoiderCount 5 3 p = countAtThree p.2.1 :=
  rankAvoiderCount_succ 3 p

private def patternKey (p : CayleyWord 4) : ℕ × List ℕ :=
  (p.1, List.ofFn fun i => (p.2.1 i).val)

private theorem patternKey_injective : Function.Injective patternKey := by
  rintro ⟨a, w⟩ ⟨b, v⟩ he
  have hab : a = b := congrArg Prod.fst he
  subst b
  apply congrArg (Sigma.mk a)
  apply Subtype.ext
  funext i
  apply Fin.ext
  have h : (List.ofFn fun i => (w.val i).val) = List.ofFn fun i => (v.val i).val :=
    congrArg Prod.snd he
  exact congrFun (List.ofFn_injective h) i

private def checkPattern {a : ℕ} (w : Fin 4 → Fin a) : Bool :=
  if h : onto w = true then
    let p : CayleyWord 4 := ⟨a, w, (onto_iff w).1 h⟩
    (countAtThree w == 137) == (triplePatterns.map patternKey).contains (patternKey p)
  else true

private def checkGrade (a : ℕ) : Bool := (words a 4).all checkPattern

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checkGrades : checkGrade 0 = true ∧ checkGrade 1 = true ∧
    checkGrade 2 = true ∧ checkGrade 3 = true ∧ checkGrade 4 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- No outside pattern has avoidance count 137 at host length five and exact maximum three. -/
public theorem result : ¬ claim := by
  rintro ⟨⟨a, w, hw⟩, hout, hcount⟩
  have ha : a ≤ 4 := maxLetter_le_length ⟨a, w, hw⟩
  have hc : checkGrade a = true := by
    interval_cases a
    · exact checkGrades.1
    · exact checkGrades.2.1
    · exact checkGrades.2.2.1
    · exact checkGrades.2.2.2.1
    · exact checkGrades.2.2.2.2
  have h := (List.all_eq_true.mp hc) w (mem_words w)
  have honto := (onto_iff w).2 hw
  simp only [checkPattern, dite_eq_left honto, beq_iff_eq] at h
  rw [countAtThree_eq] at hcount
  change countAtThree w = 137 at hcount
  have hmatch : (countAtThree w == 137) = true := by simp [hcount]
  have hmem := h.symm.trans hmatch
  rw [List.contains_iff_mem, List.mem_map] at hmem
  obtain ⟨q, hq, he⟩ := hmem
  exact hout (patternKey_injective he ▸ hq)

/-- The eight listed patterns are the full exact-maximum equivalence class of `1112`
among length-four Cayley patterns. -/
public theorem exact_maximum_equivalent_1112_iff (p : CayleyWord 4) :
    (∀ n k, rankAvoiderCount n k p = rankAvoiderCount n k pattern1112) ↔
      p ∈ triplePatterns := by
  constructor
  · intro h
    by_contra hp
    exact result ⟨p, hp, (h 5 3).trans MaximumAvoidanceRefutation.witness_rank_three.2⟩
  · intro hp n k
    exact rankAvoiderCount_triplePatterns n k p hp

end D5.S3.Combinatorics.Permutation.Cayley.Song101LengthFive

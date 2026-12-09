/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/MaskedTrace
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Size5Second6.check15_6_size5_second6; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Size5Second6.check15_6_size5_second6
   digest: Mask-based weight lookup and traces for length-fifteen listed covers. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.FastTrace

set_option autoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

open private choices assign15 from D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards
open private traceBits canTraceBits canTraceBits_eq from D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.FastTrace

private def maskOf : List ℕ → ℕ
  | [] => 0
  | a :: as => 2 ^ a ||| maskOf as

private def masks (s : Split) : ℕ × ℕ :=
  (maskOf s.plus, maskOf s.minus)

private def maskedWeight : List ((ℕ × ℕ) × ℤ) → ℕ → ℤ
  | [], _ => 0
  | ((plus, minus), w) :: rest, b =>
    if plus.testBit b then w
    else if minus.testBit b then -w
    else maskedWeight rest b

-- Bits 2 through 15 encode the labels available after the initial label 1.
private def maskedTrace (assigned : List ((ℕ × ℕ) × ℤ)) : Bool :=
  (List.range' 2 14).any fun b =>
    traceBits (maskedWeight assigned) 13 1 b (65532 ^^^ 2 ^ b)

-- The masks in the second list are precomputed in split order.
private def assignMasked : List Split → List (ℕ × ℕ) → List ℕ →
    List ((ℕ × ℕ) × ℤ) → ℤ → Bool
  | [], _, _, assigned, total => (total == 0) && maskedTrace assigned
  | _ :: _, [], _, _, _ => false
  | s :: rest, m :: ms, available, assigned, total =>
    (choices s rest available total).any fun w =>
      let next := total + s.imbalance * w
      (next == 0 || rest.any (fun t => t.imbalance != 0)) &&
        assignMasked rest ms (available.erase w.natAbs) ((m, w) :: assigned) next

private def hasWitness15WithFirstWeightsBits (n : ℕ) (gs : List (List ℕ × List ℕ))
    (weights : List ℤ) : Bool :=
  match gs.map (fun (p, q) => Split.mk p q) with
  | [] => false
  | s :: rest =>
    let ms := rest.map masks
    let m := masks s
    weights.any fun w =>
      assignMasked rest ms ((offsets n).erase w.natAbs) [(m, w)] (s.imbalance * w)

-- Each signed first weight can be checked in its own kernel declaration.
-- This bounds the reduction cache for a cover without changing the search.
private theorem rejectFirstWeightCons (n : ℕ) (gs : List (List ℕ × List ℕ)) (w : ℤ)
    (ws : List ℤ) (first : hasWitness15WithFirstWeightsBits n gs [w] = false)
    (rest : hasWitness15WithFirstWeightsBits n gs ws = false) :
    hasWitness15WithFirstWeightsBits n gs (w :: ws) = false := by
  unfold hasWitness15WithFirstWeightsBits at *
  split at * <;> simp_all

private theorem rejectFirstWeightNil (n : ℕ) (gs : List (List ℕ × List ℕ)) :
    hasWitness15WithFirstWeightsBits n gs [] = false := by
  unfold hasWitness15WithFirstWeightsBits
  split <;> rfl

scoped macro "check_first_weights" : tactic => `(tactic|
  (repeat
    apply rejectFirstWeightCons
    · as_aux_lemma => decide +kernel) <;> exact rejectFirstWeightNil _ _)

private theorem maskOf_testBit (xs : List ℕ) (b : ℕ) :
    (maskOf xs).testBit b = xs.contains b := by
  induction xs with
  | nil => simp [maskOf]
  | cons a xs ih =>
    simp [maskOf, Nat.testBit_two_pow, ih, eq_comm]

private def encodeAssigned (assigned : List (Split × ℤ)) : List ((ℕ × ℕ) × ℤ) :=
  assigned.map fun (s, w) => (masks s, w)

private theorem maskedWeight_eq (assigned : List (Split × ℤ)) :
    maskedWeight (encodeAssigned assigned) = weightAt assigned := by
  funext b
  induction assigned with
  | nil => rfl
  | cons sw rest ih =>
    rcases sw with ⟨s, w⟩
    change (if (maskOf s.plus).testBit b then w else
      if (maskOf s.minus).testBit b then -w else maskedWeight (encodeAssigned rest) b) =
      (if s.plus.contains b then w else if s.minus.contains b then -w else weightAt rest b)
    rw [maskOf_testBit, maskOf_testBit, ih]

private theorem maskedTrace_eq (assigned : List (Split × ℤ)) :
    maskedTrace (encodeAssigned assigned) = canTrace 15 assigned := by
  calc
    maskedTrace (encodeAssigned assigned) = canTraceBits assigned := by
      simp only [maskedTrace, canTraceBits, maskedWeight_eq]
    _ = canTrace 15 assigned := canTraceBits_eq assigned

private theorem assignMasked_eq (ss : List Split) (available : List ℕ)
    (assigned : List (Split × ℤ)) (total : ℤ) :
    assignMasked ss (ss.map masks) available (encodeAssigned assigned) total =
      assign15 ss available assigned total := by
  induction ss generalizing available assigned total with
  | nil => simp only [assignMasked, assign15, maskedTrace_eq]
  | cons s rest ih =>
    simp only [List.map_cons, assignMasked, assign15]
    congr 1
    funext w
    rw [show (masks s, w) :: encodeAssigned assigned = encodeAssigned ((s, w) :: assigned) from rfl,
      ih]

private theorem hasWitness15WithFirstWeightsBits_eq (n : ℕ) (gs : List (List ℕ × List ℕ))
    (weights : List ℤ) :
    hasWitness15WithFirstWeightsBits n gs weights =
      hasWitness15WithFirstWeights n gs weights := by
  cases h : gs.map (fun (p, q) => Split.mk p q) with
  | nil => simp only [hasWitness15WithFirstWeightsBits, hasWitness15WithFirstWeights, h]
  | cons s rest =>
    simp only [hasWitness15WithFirstWeightsBits, hasWitness15WithFirstWeights, h]
    apply congrArg (List.any weights)
    funext w
    exact assignMasked_eq rest _ [(s, w)] _

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

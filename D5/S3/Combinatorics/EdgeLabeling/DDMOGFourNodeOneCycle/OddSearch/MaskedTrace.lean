/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/MaskedTrace
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Size5Second6.check15_6_size5_second6; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Size5Second6.check15_6_size5_second6
   digest: Mask-based weight lookup and traces for length-fifteen listed covers. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.FastTrace
import Mathlib.Tactic.Eval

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
private def directMaskedTrace (assigned : List ((ℕ × ℕ) × ℤ)) : Bool :=
  (List.range' 2 14).any fun b =>
    traceBits (maskedWeight assigned) 13 1 b (65532 ^^^ 2 ^ b)

-- For labels 0 through 15, store signed weights plus 16 in base 32.
-- Each transition then reads its weight with one natural-number shift.
private def packWeightDigits (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f start + 32 * packWeightDigits f (start + 1) n

private def weightDigit (p b : ℕ) := (p >>> (5 * b)) % 32

private theorem weightDigit_succ (p b : ℕ) : weightDigit p (b + 1) = weightDigit (p / 32) b := by
  simp only [weightDigit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ _) (2 ^ 5)]

private theorem weightDigit_pack (f : ℕ → ℕ) (small : ∀ b, f b < 32) (start n i : ℕ) (hi : i < n) :
    weightDigit (packWeightDigits f start n) i = f (start + i) := by
  induction n generalizing start i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [weightDigit, Nat.mul_zero, Nat.shiftRight_zero, packWeightDigits, Nat.add_zero]
      have h := small start
      omega
    | succ i =>
      rw [weightDigit_succ, packWeightDigits]
      have h := small start
      have eq : (f start + 32 * packWeightDigits f (start + 1) n) / 32 = packWeightDigits f (start + 1) n := by omega
      rw [eq, ih _ _ (by omega)]
      congr 1
      omega

private def weightsFitDigits (xs : List ((ℕ × ℕ) × ℤ)) :=
  xs.all fun c => decide (-15 ≤ c.2 ∧ c.2 ≤ 15)

private theorem maskedWeight_bounds {xs : List ((ℕ × ℕ) × ℤ)} (small : weightsFitDigits xs = true) (b : ℕ) :
    -15 ≤ maskedWeight xs b ∧ maskedWeight xs b ≤ 15 := by
  induction xs with
  | nil => simp [maskedWeight]
  | cons x xs ih =>
    rcases x with ⟨⟨plus, minus⟩, w⟩
    simp only [weightsFitDigits, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at small
    have tail := ih small.2
    simp only [maskedWeight]
    split
    · exact small.1
    · split
      · omega
      · exact tail

private def nextPacked (packed : ℕ) (w : ℕ → ℤ) (a b : ℕ) : ℕ :=
  if b < 16 then a + 16 - weightDigit packed b
  else ((a : ℤ) - w b).toNat

private def tracePacked (table : ℕ) (w : ℕ → ℤ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, a, b, unused =>
    let next := nextPacked table w a b
    if unused.testBit next then tracePacked table w fuel b next (unused ^^^ (1 <<< next))
    else false

private theorem tracePacked_eq (w : ℕ → ℤ) (h : ∀ b, -15 ≤ w b ∧ w b ≤ 15)
    (fuel a b unused : ℕ) :
    tracePacked (packWeightDigits (fun i => (w i + 16).toNat) 0 16) w fuel a b unused = traceBits w fuel a b unused := by
  have hn (a b : ℕ) : nextPacked (packWeightDigits (fun i => (w i + 16).toNat) 0 16) w a b = ((a : ℤ) - w b).toNat := by
    unfold nextPacked
    split
    · rename_i hb
      rw [weightDigit_pack _ (fun i => by have := h i; omega) _ _ _ hb]
      simp only [Nat.zero_add]
      have := h b
      omega
    · rfl
  induction fuel generalizing a b unused with
  | zero => rfl
  | succ fuel ih =>
    simp only [tracePacked, traceBits, hn, Nat.shiftLeft_eq, Nat.one_mul]
    split <;> simp_all

private def maskedTrace (assigned : List ((ℕ × ℕ) × ℤ)) : Bool :=
  if weightsFitDigits assigned then
    let w := maskedWeight assigned
    let table := packWeightDigits (fun i => (w i + 16).toNat) 0 16
    (List.range' 2 14).any fun b => tracePacked table w 13 1 b (65532 ^^^ (1 <<< b))
  else directMaskedTrace assigned

private theorem maskedTrace_eq_direct (assigned : List ((ℕ × ℕ) × ℤ)) :
    maskedTrace assigned = directMaskedTrace assigned := by
  unfold maskedTrace
  split
  · rename_i h
    simp only [directMaskedTrace, tracePacked_eq _ (maskedWeight_bounds h), Nat.shiftLeft_eq, Nat.one_mul]
  · rfl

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
  rw [maskedTrace_eq_direct]
  calc
    directMaskedTrace (encodeAssigned assigned) = canTraceBits assigned := by
      simp only [directMaskedTrace, canTraceBits, maskedWeight_eq]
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

namespace OrderFour

open private cover candidates enoughRoom maxSide from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Covers
open private afterFirst from D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Groups
open private assignBits assignBits_eq from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.FastTrace

-- Enumerate the complete covers visited by the order-four Boolean search.
private def completeCovers : ℕ → List ℕ → ℕ → List (List Split)
  | 0, unused, extra => if unused.isEmpty && (extra == 0) then [[]] else []
  | _ + 1, [], _ => []
  | 1, a :: later, _ => (splitsOfRest 4 a later).map ([·])
  | fuel + 2, a :: later, extra =>
    (List.range' 2 (2 + 2 * extra)).flatMap fun size =>
      if enoughRoom (fuel + 1) (later.length - size) extra then
        (candidates a later size).flatMap fun s =>
          if maxSide s ≤ 2 + extra then
            let remaining := later.filter fun x => !s.points.contains x
            (completeCovers (fuel + 1) remaining (extra - (maxSide s - 2))).map (s :: ·)
          else []
      else []

private def secondCovers (s t : Split) : List (List Split) :=
  let extra := 3 - maxSide s - (maxSide t - 2)
  let rest := (afterFirst s).tail.filter fun x => !t.points.contains x
  (completeCovers 2 rest extra).map (s :: t :: ·)

private theorem cover_eq_any_completeCovers (fuel : ℕ) (unused : List ℕ) (extra : ℕ)
    (test : List Split → Bool) :
    cover fuel unused extra test = (completeCovers fuel unused extra).any test := by
  cases fuel with
  | zero => cases unused <;> by_cases h : extra = 0 <;> simp [completeCovers, cover, h]
  | succ f =>
    cases unused with
    | nil => simp [cover, completeCovers]
    | cons a later =>
      cases f with
      | zero => simp [cover, completeCovers, Function.comp_def]
      | succ g =>
        simp only [completeCovers, cover, List.any_flatMap]
        apply List.any_congr rfl
        intro k
        by_cases room : enoughRoom (g + 1) (later.length - k) extra
        · simp only [room, Bool.true_and, ite_true, List.any_flatMap]
          apply List.any_congr rfl
          intro s
          by_cases hs : maxSide s ≤ 2 + extra
          · simp [hs, cover_eq_any_completeCovers (g + 1), Function.comp_def]
          · simp [hs]
        · simp [room]

private def inspect (ss : List Split) : Bool := assignBits ss (offsets 4) [] 0

private theorem checkSecondBits_eq_any (s t : Split) : checkSecondBits s t = (secondCovers s t).any inspect := by
  simp only [checkSecondBits, secondCovers, cover_eq_any_completeCovers, List.any_map, Function.comp_def, inspect]

private theorem check_slice_covers (s : Split) (ts : List Split) :
    ts.any (checkSecondBits s) = (ts.flatMap (secondCovers s)).any inspect := by
  simp only [List.any_flatMap]
  apply List.any_congr rfl
  intro t
  exact checkSecondBits_eq_any s t

private def firstCovers (s : Split) : List (List Split) := (secondGroups s).flatMap (secondCovers s)
private theorem checkGroup_eq_leaf (s : Split) : checkGroup s = (firstCovers s).any inspect := by
  rw [checkGroup_eq_any_second]
  unfold firstCovers
  rw [← check_slice_covers]
  exact List.any_congr rfl (fun t => (checkSecondBits_eq s t).symm)
private theorem check_first_slice_covers (ss : List Split) : ss.any checkGroup = (ss.flatMap firstCovers).any inspect := by
  simp only [List.any_flatMap]
  exact List.any_congr rfl checkGroup_eq_leaf
private theorem check_bits_first_slice_covers (ss : List Split) :
    ss.any checkGroupBits = (ss.flatMap firstCovers).any inspect := by
  rw [← check_first_slice_covers]
  exact List.any_congr rfl checkGroupBits_eq

private theorem inspect_masked (ss : List Split) :
    inspect ss = assignMasked ss (ss.map masks) (offsets 4) [] 0 := by
  exact (assignBits_eq ss _ [] 0).trans (assignMasked_eq ss _ [] 0).symm

private meta instance : Lean.ToExpr Split where
  toTypeExpr := Lean.mkConst ``Split
  toExpr s := Lean.mkApp2 (Lean.mkConst ``Split.mk) (Lean.toExpr s.plus) (Lean.toExpr s.minus)

-- The generated list is checked once against secondGroups by the public shard proof.
scoped macro "known_second_groups " first:term : term =>
  `(eval% (secondGroups $first))

scoped macro "known_first_groups " size:term "," offset:term : term =>
  `(eval% (firstGroups $size $offset))

private theorem rejectCoverCons (x : List Split) (xs : List (List Split)) (first : inspect x = false)
    (rest : xs.any inspect = false) : (x :: xs).any inspect = false := by
  simp [List.any_cons, first, rest]

private theorem inspect_known (xs known : List (List Split)) (exactList : xs = known)
    (reject : known.any inspect = false) : xs.any inspect = false := exactList ▸ reject

-- Each complete cover becomes a kernel declaration. The rfl argument checks
-- the table computed by eval% against the enumerator before leaves are accepted.
open Lean Elab Tactic in
elab "check_order_four_slice" first:(ppSpace term)? : tactic => withMainContext do
  if let some first := first then
    evalTactic (← `(tactic|
      (unfold checkSlice
       change List.any _ (checkSecondBits $first) = false
       rw [check_slice_covers])))
  else
    evalTactic (← `(tactic|
      (unfold checkSlice
       first
       | change List.any _ checkGroupBits = false; rw [check_bits_first_slice_covers]
       | change List.any _ checkGroup = false; rw [check_first_slice_covers])))
  let some (_, lhs, _) := (← getMainTarget).eq? | throwError "expected a slice equality"
  let_expr List.any _ covers _ := lhs | throwError "expected a list of complete covers"
  let data ← Term.exprToSyntax covers
  evalTactic (← `(tactic|
    (apply inspect_known _ (eval% $data) (by rfl)
     repeat
       apply rejectCoverCons
       · as_aux_lemma =>
           rw [inspect_masked]
           decide +kernel
     rfl)))

end OrderFour

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

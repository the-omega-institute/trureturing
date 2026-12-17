/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/TraceSymmetry
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/MaskedTrace.rejectPositiveBits; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Size3Second7.check15_6_size3_second7
   digest: Zero total and zero first moment close both ends of an open trace and allow sign reversal. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

open private follows canTrace_complete from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

private def endsOf (a b : ℕ) : List ℕ → ℕ × ℕ
  | [] => (a, b)
  | c :: rest => endsOf b c rest

private theorem trace_exists_path (w : ℕ → ℤ) (fuel a b : ℕ) (unused : List ℕ)
    (length : unused.length = fuel) (hit : trace w fuel a b unused = true) :
    ∃ (path : List ℕ), path.Perm unused ∧ follows w a b path := by
  induction fuel generalizing a b unused with
  | zero =>
    have : unused = [] := List.length_eq_zero_iff.mp length
    exact ⟨[], this ▸ .refl [], trivial⟩
  | succ fuel ih =>
    simp only [trace, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hit
    let next := ((a : ℤ) - w b).toNat
    have mem : next ∈ unused := hit.1.2
    have len : (unused.erase next).length = fuel := by
      rw [List.length_erase_of_mem mem, length]
      omega
    obtain ⟨path, perm, good⟩ := ih b next (unused.erase next) len hit.2
    refine ⟨next :: path, List.cons_perm_iff_perm_erase.mpr ⟨mem, perm⟩, ?_, good⟩
    dsimp [next]
    omega

private theorem path_moments (w : ℕ → ℤ) (a b : ℕ) (tail : List ℕ)
    (walk : follows w a b tail) :
    ((a :: b :: tail).map w).sum =
      w a + w (endsOf a b tail).2 + a + b - (endsOf a b tail).1 - (endsOf a b tail).2 ∧
    ((a :: b :: tail).map (fun (x : ℕ) => (x : ℤ) * w x)).sum =
      a * w a + (endsOf a b tail).2 * w (endsOf a b tail).2 + a * b -
        (endsOf a b tail).1 * (endsOf a b tail).2 := by
  induction tail generalizing a b with
  | nil => simp [endsOf]; ring
  | cons c tail ih =>
    obtain ⟨step, next⟩ := walk
    obtain ⟨total, moment⟩ := ih b c next
    simp only [endsOf]
    constructor
    · rw [List.map_cons, List.sum_cons, total]
      omega
    · rw [List.map_cons, List.sum_cons, moment]
      linear_combination -(b : ℤ) * step

-- The two sums telescope on interior vertices. Since the last label differs
-- from the first, their equations determine both missing boundary weights.
private theorem endpoint_weights (w : ℕ → ℤ) (b : ℕ) (tail : List ℕ)
    (walk : follows w 1 b tail) (hne : (endsOf 1 b tail).2 ≠ 1)
    (sum : ((1 :: b :: tail).map w).sum = 0)
    (moment : ((1 :: b :: tail).map fun (x : ℕ) => (x : ℤ) * w x).sum = 0) :
    w (endsOf 1 b tail).2 = ((endsOf 1 b tail).1 : ℤ) - 1 ∧
    w 1 = ((endsOf 1 b tail).2 : ℤ) - b := by
  obtain ⟨total, weighted⟩ := path_moments w 1 b tail walk
  rw [sum] at total
  rw [moment] at weighted
  let y : ℤ := (endsOf 1 b tail).1
  let z : ℤ := (endsOf 1 b tail).2
  let wz := w (endsOf 1 b tail).2
  change 0 = w 1 + wz + (1 : ℕ) + b - y - z at total
  change 0 = (1 : ℕ) * w 1 + z * wz + (1 : ℕ) * b - y * z at weighted
  have nonzero : z - 1 ≠ 0 := by dsimp [z]; omega
  have product : (z - 1) * (wz - (y-1)) = 0 := by linear_combination total-weighted
  have eq : wz = y-1 := by
    have := (mul_eq_zero.mp product).resolve_left nonzero
    omega
  change wz = y-1 ∧ w 1 = z-b
  exact ⟨eq, by omega⟩

private theorem walk_backwards (w : ℕ → ℤ) (a b : ℕ) (tail acc : List ℕ)
    (forward : follows w a b tail) (backward : follows (fun x => -w x) b a acc) :
    ∃ rev, (a :: b :: tail).reverse ++ acc =
      (endsOf a b tail).2 :: (endsOf a b tail).1 :: rev ∧
      follows (fun x => -w x) (endsOf a b tail).2 (endsOf a b tail).1 rev := by
  induction tail generalizing a b acc with
  | nil => exact ⟨acc, by simp [endsOf], backward⟩
  | cons c tail ih =>
    obtain ⟨step, next⟩ := forward
    have past : follows (fun x => -w x) c b (a :: acc) :=
      ⟨by dsimp; omega, backward⟩
    obtain ⟨rev, eq, good⟩ := ih b c (a :: acc) next past
    refine ⟨rev, ?_, good⟩
    rw [List.reverse_cons, List.append_assoc]
    exact eq

private def negateWeights (assigned : List (Split × ℤ)) :=
  assigned.map fun (s, w) => (s, -w)

private theorem weightAt_negate (assigned : List (Split × ℤ)) (i : ℕ) :
    weightAt (negateWeights assigned) i = -weightAt assigned i := by
  induction assigned with
  | nil => simp [weightAt, negateWeights]
  | cons sw rest ih =>
    rcases sw with ⟨s, w⟩
    simp only [negateWeights, List.map_cons, weightAt] at *
    split <;> (try split) <;> simp_all

private theorem canTrace_negate (assigned : List (Split × ℤ))
    (sum : ((offsets 15).map (weightAt assigned)).sum = 0)
    (moment : ((offsets 15).map fun (x : ℕ) => (x : ℤ) * weightAt assigned x).sum = 0)
    (hit : canTrace 15 assigned = true) : canTrace 15 (negateWeights assigned) = true := by
  obtain ⟨b, hb, found⟩ := List.any_eq_true.mp hit
  have len : (((List.range' 2 14).erase b).length) = 13 := by
    rw [List.length_erase_of_mem hb, List.length_range']
  obtain ⟨tail, perm, walk⟩ := trace_exists_path _ 13 1 b _ len found
  have tailPerm : (b :: tail).Perm (List.range' 2 14) :=
    List.cons_perm_iff_perm_erase.mpr ⟨hb, perm⟩
  have allPerm : (1 :: b :: tail).Perm (offsets 15) := List.Perm.cons 1 tailPerm
  change ((offsets 15).map _).sum = 0 at sum moment
  have zero := (allPerm.map (weightAt assigned)).sum_eq.trans sum
  have weighted := (allPerm.map (fun (x : ℕ) => (x : ℤ) * weightAt assigned x)).sum_eq.trans moment
  have nonempty : tail.length = 13 := perm.length_eq.trans len
  cases tail with
  | nil => simp at nonempty
  | cons c rest =>
    obtain ⟨rev, reverseEq, backward⟩ := walk_backwards
      (weightAt assigned) b c rest [] walk.2 trivial
    rw [List.append_nil] at reverseEq
    let z := (endsOf b c rest).2
    let y := (endsOf b c rest).1
    change (b :: c :: rest).reverse = z :: y :: rev at reverseEq
    have reversed : (z :: y :: rev).Perm (List.range' 2 14) := by
      rw [← reverseEq]
      exact (List.reverse_perm _).trans tailPerm
    have hz : z ∈ List.range' 2 14 := reversed.mem_iff.mp (by simp)
    have distinct : z ≠ 1 := by have := List.mem_range'_1.mp hz; omega
    have endWeight := (endpoint_weights _ _ _ walk distinct zero weighted).1
    change weightAt assigned z = (y : ℤ) - 1 at endWeight
    apply canTrace_complete (L := 15) (negateWeights assigned) z (y :: rev) (List.Perm.cons 1 reversed)
      (w := fun x => -weightAt assigned x) (fun x _ => weightAt_negate assigned x)
    exact ⟨by dsimp; omega, backward⟩

private def linearSum (labels : List ℕ) (f w : ℕ → ℤ) : ℤ :=
  (labels.map fun (i : ℕ) => f i * w i).sum

private def coefficient (labels : List ℕ) (s : Split) (f : ℕ → ℤ) : ℤ :=
  (labels.map fun i =>
    if s.plus.contains i then f i else if s.minus.contains i then -f i else 0).sum

private def remaining (labels : List ℕ) (s : Split) :=
  labels.filter fun i => !(s.plus.contains i || s.minus.contains i)

private theorem linear_cons (labels : List ℕ) (f : ℕ → ℤ) (s : Split) (v : ℤ)
    (rest : List (Split × ℤ)) :
    linearSum labels f (weightAt ((s,v) :: rest)) =
      coefficient labels s f * v + linearSum (remaining labels s) f (weightAt rest) := by
  induction labels with
  | nil => simp [linearSum, coefficient, remaining]
  | cons i labels ih =>
    simp only [linearSum, coefficient, remaining, List.map_cons, List.sum_cons,
      List.filter_cons, Bool.not_or] at *
    rw [ih]
    cases hp : s.plus.contains i <;> cases hm : s.minus.contains i <;>
      simp only [weightAt, hp, hm, Bool.not_true, Bool.not_false, Bool.and_self,
        Bool.false_and, Bool.and_false, ite_true, ite_false, Bool.false_eq_true,
        List.map_cons, List.sum_cons, zero_add, mul_neg] <;> ring

-- Account for the first matching split, as in weightAt, even for arbitrary input.
private def balancedColumns (n : ℕ) (labels : List ℕ) : List Split → Bool
  | [] => true
  | s :: rest =>
    decide (coefficient labels s (fun _ => 1) = s.imbalance ∧
      coefficient labels s (fun i => i) = - (n : ℤ) * s.imbalance) &&
    balancedColumns n (remaining labels s) rest

private def balanceTotal (assigned : List (Split × ℤ)) : ℤ :=
  (assigned.map fun (s,w) => s.imbalance * w).sum

private theorem linear_weights (n : ℕ) (labels : List ℕ) (assigned : List (Split × ℤ))
    (checked : balancedColumns n labels (assigned.map Prod.fst) = true) :
    linearSum labels (fun _ => 1) (weightAt assigned) = balanceTotal assigned ∧
    linearSum labels (fun i => i) (weightAt assigned) = -(n : ℤ) * balanceTotal assigned := by
  induction assigned generalizing labels with
  | nil => simp [linearSum, weightAt, balanceTotal, List.map_const']
  | cons sw rest ih =>
    rcases sw with ⟨s, w⟩
    simp only [List.map_cons, balancedColumns, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨sum, moment⟩ := ih (remaining labels s) checked.2
    simp only [linear_cons, checked.1.1, checked.1.2, sum, moment, balanceTotal,
      List.map_cons, List.sum_cons]
    exact ⟨trivial, by ring⟩

open private choices assign15 from D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

private theorem choices_negate (s : Split) (ss : List Split) (available : List ℕ) (total w : ℤ)
    (chosen : w ∈ choices s ss available total) : -w ∈ choices s ss available (-total) := by
  have both (mem : w ∈ available.flatMap (fun (k : ℕ) => [(k : ℤ), -(k : ℤ)])) :
      -w ∈ available.flatMap (fun (k : ℕ) => [(k : ℤ), -(k : ℤ)]) := by
    obtain ⟨k, hk, he⟩ := List.mem_flatMap.mp mem
    refine List.mem_flatMap.mpr ⟨k, hk, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl <;> simp
  by_cases later : ss.any (fun t => t.imbalance != 0) = true
  · simpa only [choices, later, ite_true] using (both (by simpa only [choices, later, ite_true] using chosen))
  · by_cases unit : (s.imbalance == 1 || s.imbalance == -1) = true
    · by_cases pos : (s.imbalance == 1) = true <;>
        simp only [choices, later, pos, ite_true, neg_neg, Int.natAbs_neg] at chosen ⊢ <;>
        split at chosen <;> simp_all
    · simpa only [choices, later, unit, Bool.false_eq_true, ite_false] using
        (both (by simpa only [choices, later, unit, Bool.false_eq_true, ite_false] using chosen))

private theorem assign15_negate (n : ℕ) (ss : List Split) (available : List ℕ)
    (assigned : List (Split × ℤ)) (total : ℤ)
    (checked : balancedColumns n (offsets 15) (ss.reverse ++ assigned.map Prod.fst) = true)
    (accounts : total = balanceTotal assigned) (hit : assign15 ss available assigned total = true) :
    assign15 ss available (negateWeights assigned) (-total) = true := by
  induction ss generalizing available assigned total with
  | nil =>
    simp only [List.reverse_nil, List.nil_append] at checked
    simp only [assign15, Bool.and_eq_true, beq_iff_eq] at hit ⊢
    have zero := hit.1
    obtain ⟨sum, moment⟩ := linear_weights n (offsets 15) assigned checked
    rw [← accounts, zero] at sum moment
    refine ⟨by omega, canTrace_negate assigned ?_ ?_ hit.2⟩
    · simpa [linearSum] using sum
    · simpa [linearSum] using moment
  | cons s rest ih =>
    simp only [assign15, List.any_eq_true, Bool.and_eq_true] at hit ⊢
    obtain ⟨w, chosen, guards, found⟩ := hit
    refine ⟨-w, choices_negate s rest available total w chosen, ?_⟩
    have sum : -total + s.imbalance * -w = -(total + s.imbalance*w) := by ring
    rw [sum, Int.natAbs_neg]
    refine ⟨?_, ?_⟩
    · simpa only [Bool.or_eq_true, beq_iff_eq, neg_eq_zero] using guards
    · apply ih (available.erase w.natAbs) ((s,w) :: assigned) (total+s.imbalance*w) _ _ found
      · simpa [List.reverse_cons, List.append_assoc] using checked
      · simp [accounts, balanceTotal, add_comm]

/-- Each column of the cover has its declared imbalance and shifted sum zero. -/
def balancedCover15 (n : ℕ) (gs : List (List ℕ × List ℕ)) : Bool :=
  balancedColumns n (offsets 15) (gs.map fun (p,q) => Split.mk p q).reverse

/-- A negative first weight would give a positive first weight on the reversed cycle. -/
theorem reject_positive_weights (n : ℕ) (gs : List (List ℕ × List ℕ)) (ks : List ℕ)
    (checked : balancedCover15 n gs = true)
    (positive : hasWitness15WithFirstWeights n gs (ks.map fun (k : ℕ) => (k : ℤ)) = false) :
    hasWitness15WithFirstWeights n gs (ks.flatMap fun (k : ℕ) => [(k : ℤ), -(k : ℤ)]) = false := by
  unfold balancedCover15 at checked
  unfold hasWitness15WithFirstWeights at positive ⊢
  cases he : gs.map (fun (p,q) => Split.mk p q) with
  | nil => rfl
  | cons s rest =>
    rw [he] at checked positive
    apply List.any_eq_false.mpr
    intro w hm found
    obtain ⟨k, hk, hw⟩ := List.mem_flatMap.mp hm
    have reject := List.any_eq_false.mp positive (k : ℤ) (List.mem_map.mpr ⟨k, hk, rfl⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact reject found
    · have flip := assign15_negate n rest ((offsets n).erase (-(k : ℤ)).natAbs) [(s,-(k : ℤ))]
          (s.imbalance * -(k : ℤ)) (by simpa [List.reverse_cons] using checked)
          (by simp [balanceTotal]) found
      exact reject (by simpa [negateWeights] using flip)

private theorem first_choice_signed (n : ℕ) (s : Split) (rest : List Split) (w : ℤ)
    (chosen : w ∈ choices s rest (offsets n) 0) :
    w ∈ (offsets n).flatMap (fun (k : ℕ) => [(k : ℤ), -(k : ℤ)]) := by
  unfold choices at chosen
  split at chosen
  · exact chosen
  split at chosen
  · split at chosen <;> simp_all [offsets]
  · exact chosen

/-- Transfer a rejected first-weight certificate to the order-four assignment search. -/
theorem reject_signed_assign (n : ℕ) (s : Split) (rest : List Split)
    (reject : hasWitness15WithFirstWeights n
      ((s :: rest).map fun t => (t.plus, t.minus))
      ((offsets n).flatMap fun (k : ℕ) => [(k : ℤ), -(k : ℤ)]) = false) :
    assign15 (s :: rest) (offsets n) [] 0 = false := by
  unfold hasWitness15WithFirstWeights at reject
  simp only [List.map_map, Function.comp_def, List.map_id_fun'] at reject
  apply List.any_eq_false.mpr
  intro w chosen hit
  have complete := (Bool.and_eq_true_iff.mp hit).2
  apply List.any_eq_false.mp reject w (first_choice_signed n s rest w chosen)
  simpa using complete

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

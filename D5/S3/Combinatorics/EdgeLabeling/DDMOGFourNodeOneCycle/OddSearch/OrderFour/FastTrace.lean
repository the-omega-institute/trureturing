/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/FastTrace
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size3Second2.check15_4_size3_second2; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size3Second2.check15_4_size3_second2
   digest: Bit-mask traces agree with the order-four list-based checker. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Groups

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

open private choices assign15 from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

set_option autoImplicit false

namespace OrderFour

private def traceBits (weight : ℕ → ℤ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, a, b, unused =>
    let c := (a : ℤ) - weight b
    let next := c.toNat
    if unused.testBit next then
      traceBits weight fuel b next (unused ^^^ 2 ^ next)
    else false

private def canTraceBits (assigned : List (Split × ℤ)) : Bool :=
  (List.range' 2 14).any fun b =>
    traceBits (weightAt assigned) 13 1 b (65532 ^^^ 2 ^ b)

private def assignBits : List Split → List ℕ → List (Split × ℤ) → ℤ → Bool
  | [], _, assigned, total => (total == 0) && canTraceBits assigned
  | s :: rest, available, assigned, total =>
    (choices s rest available total).any fun w =>
      let next := total + s.imbalance * w
      (next == 0 || rest.any (fun t => t.imbalance != 0)) &&
        assignBits rest (available.erase w.natAbs) ((s, w) :: assigned) next

private theorem erase_bit {mask x : ℕ} {xs : List ℕ}
    (nd : xs.Nodup) (bits : ∀ i, mask.testBit i = xs.contains i) (hit : x ∈ xs) :
    ∀ i, (mask ^^^ 2 ^ x).testBit i = (xs.erase x).contains i := by
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow, bits]
  by_cases same : x = i
  · subst i
    simp [hit, nd.not_mem_erase]
  · simp only [same, decide_false, Bool.xor_false]
    apply Bool.eq_iff_iff.mpr
    simp [nd.mem_erase_iff, Ne.symm same]

private theorem traceBits_eq (w : ℕ → ℤ) (fuel a b mask : ℕ) (xs : List ℕ)
    (nd : xs.Nodup) (pos : 0 ∉ xs) (bits : ∀ i, mask.testBit i = xs.contains i) :
    traceBits w fuel a b mask = trace w fuel a b xs := by
  induction fuel generalizing a b mask xs with
  | zero => rfl
  | succ fuel ih =>
    let z := (a : ℤ) - w b
    let x := z.toNat
    change (if mask.testBit x then traceBits w fuel b x (mask ^^^ 2 ^ x) else false) =
      (decide (0 < z) && xs.contains x && trace w fuel b x (xs.erase x))
    rw [bits]
    by_cases hit : x ∈ xs
    · have nonzero : x ≠ 0 := fun e => pos (e ▸ hit)
      have hz : 0 < z := by dsimp [x] at nonzero; omega
      simp only [List.contains_iff_mem.mpr hit, ite_true, hz, decide_true, Bool.true_and]
      exact ih _ _ _ _ (nd.erase x) (fun h => pos (List.mem_of_mem_erase h))
        (erase_bit nd bits hit)
    · simp [hit]

private theorem initial_bit (i : ℕ) :
    (65532 : ℕ).testBit i = (List.range' 2 14).contains i := by
  have eq : (65532 : ℕ) = (2 ^ 16 - 1) ^^^ 3 := by decide
  rw [eq, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  have small : (3 : ℕ) = 2 ^ 2 - 1 := rfl
  rw [small, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 2
  · have h' : i < 16 := by omega
    simp [h, h', List.mem_range'_1, show ¬ 2 ≤ i by omega]
  · by_cases h' : i < 16
    · simp [h, h', List.mem_range'_1, show 2 ≤ i by omega]
    · simp [h, h', List.mem_range'_1]

private theorem canTraceBits_eq (assigned : List (Split × ℤ)) :
    canTraceBits assigned = canTrace 15 assigned := by
  unfold canTraceBits canTrace
  rw [show 15 - 1 = 14 by rfl, show 15 - 2 = 13 by rfl]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  apply exists_congr
  intro b
  apply and_congr_right
  intro hb
  have nd : (List.range' 2 14).Nodup := List.nodup_range'
  simpa using traceBits_eq (weightAt assigned) 13 1 b _ _
    (nd.erase b) (by simp [nd.mem_erase_iff, List.mem_range'_1])
    (erase_bit nd initial_bit hb)

private theorem assignBits_eq (ss : List Split) (available : List ℕ)
    (assigned : List (Split × ℤ)) (total : ℤ) :
    assignBits ss available assigned total = assign15 ss available assigned total := by
  induction ss generalizing available assigned total with
  | nil => simp [assignBits, assign15, canTraceBits_eq]
  | cons s rest ih => simp [assignBits, assign15, ih]

open private cover maxSide from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Covers
open private afterFirst from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Groups

/-- Check a first group using the bit set of unvisited offsets. -/
def checkGroupBits (s : Split) : Bool :=
  checkFirst s (fun ss => assignBits ss (offsets 4) [] 0)

theorem checkGroupBits_eq (s : Split) : checkGroupBits s = checkGroup s := by
  simp [checkGroupBits, checkGroup, assignBits_eq]

/-- Check a pair of groups using the bit set of unvisited offsets. -/
def checkSecondBits (s t : Split) : Bool :=
  let extra := 3 - maxSide s - (maxSide t - 2)
  let rest := (afterFirst s).tail.filter fun x => !t.points.contains x
  cover 2 rest extra (fun ts => assignBits (s :: t :: ts) (offsets 4) [] 0)

theorem checkSecondBits_eq (s t : Split) : checkSecondBits s t = checkSecond s t := by
  simp [checkSecondBits, checkSecond, assignBits_eq]

end OrderFour
end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

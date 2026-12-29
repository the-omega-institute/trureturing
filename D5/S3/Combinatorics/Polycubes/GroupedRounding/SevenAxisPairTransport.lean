/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisPairTransport
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The computed minima match the three classes of physical pair prices. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisPriceOrder
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisPairFold
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisRegularPrices
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisOddOptima

/-! The computed minima match the three classes of physical pair prices. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalRowFiber IntervalGroupedScore MembershipParityFill
open GroupedRounding.SixAxisAbsolutePairOptima GroupedRounding.OneExceptionOptima
open GroupedRounding.SixAxisEndpointArithmetic.Certificate
open SevenPairSelection SevenPairFold SevenRegularPrice
open SevenPackedGroup (decode)
open GroupedRounding.SixAxisCutoffSix (ordinaryAxes)

open SevenExactGap.OddAxisRowParityProbe
set_option maxHeartbeats 300000

def shiftFor (layer : Fin 3) : Nat := if layer = 0 then 0 else 1
def residueFor (layer : Fin 3) (a b : Nat) : Nat :=
  if layer = 0 then 0 else
  if layer = 1 then popFast a % 2 + popFast b % 2 else
    2 - (popFast a % 2 + popFast b % 2)

def pairData (ordinary : Nat) (layer : Fin 3) (a b : Nat) : PriceData :=
  ⟨popFast (ordinary &&& a &&& b),
   popFast (ordinary &&& (127 ^^^ (a ||| b))), residueFor layer a b⟩

theorem layerShift_bound (layer : Fin 3) : shiftFor layer ≤ 1 := by
  unfold shiftFor; split <;> decide

theorem pairResidue_bound (layer : Fin 3) (a b : Nat) : (pairData 0 layer a b).residue ≤ 2 := by
  change residueFor layer a b ≤ 2
  unfold residueFor
  split <;> (try split) <;> omega

theorem encodeEntry (ordinary a b : Fin 128) (layer : Fin 3)
    (small : popFast ordinary.val ≤ 6) :
    cell layer (entry ordinary.val a.val b.val) = encodePrice (pairData ordinary.val layer a.val b.val) (shiftFor layer) := by
  have bound := slope_count_bound ordinary a b small
  fin_cases layer <;>
    simp only [cell, entry, encodePrice, pairData, residueFor, shiftFor, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ite_false,
      ite_true, Nat.reduceEqDiff, Nat.sub_zero] <;> omega

def decodePrice (key : Nat) : ℤ × ℤ :=
  ((key / 16 : Nat), (key % 16 : Nat) - (10 : ℤ))

theorem price_eval (data : PriceData) (shift r : Nat)
    (size : data.commonOnes + data.commonZeros ≤ 6) (residue : data.residue ≤ 2)
    (smallShift : shift ≤ 1) :
    priceAt r (decodePrice (encodePrice data shift)) =
      price data.commonOnes data.commonZeros data.residue shift r := by
  have exactPrice := decode_price data shift r size residue smallShift
  simpa only [priceAt, decodePrice, add_sub_assoc] using exactPrice

private theorem decoded_nat_minimum (source : Set PriceData) (shift radius key : Nat)
    (smallShift : shift ≤ 1) (large : 7 ≤ radius)
    (sizes : ∀ a ∈ source, a.commonOnes + a.commonZeros ≤ 6)
    (residues : ∀ a ∈ source, a.residue ≤ 2)
    (least : IsLeast ((fun x => encodePrice x shift) '' source) key) :
    IsLeast ((fun a : PriceData => price a.commonOnes a.commonZeros a.residue shift radius) '' source)
      (priceAt radius (decodePrice key)) := by
  obtain ⟨a, ha, keyEq⟩ := least.1
  have code := price_eval a shift radius (sizes a ha) (residues a ha) smallShift
  change encodePrice a shift = key at keyEq
  rw [← keyEq, code]
  refine ⟨⟨a, ha, rfl⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  have orderedCodes : encodePrice a shift ≤ encodePrice b shift := by
    rw [keyEq]
    exact least.2 (Set.mem_image_of_mem _ hb)
  exact price_mono_from_seven shift (sizes b hb) (residues b hb) large
    ((encode_le_of_preferred (sizes a ha) (sizes b hb) (residues a ha) (residues b hb) smallShift).mp orderedCodes)

private theorem cellKey_has_eval (ordinary : Fin 128) (axis : Fin 7) (rows : List Nat)
    (category layer : Fin 3) (r : Nat) (large : 7 ≤ r)
    (bounded : ∀ a ∈ rows, a < 128) (both : ∀ bit : Bool, ∃ a ∈ rows, a.testBit axis.val = bit)
    (small : popFast ordinary.val ≤ 6) :
    IsLeast {v : ℤ | ∃ a ∈ rows, ∃ b ∈ rows, classOf axis.val a b = category.val ∧
      v = price (pairData ordinary.val layer a b).commonOnes
        (pairData ordinary.val layer a b).commonZeros (residueFor layer a b) (shiftFor layer) r}
      (priceAt r (decodePrice (cellKey ordinary.val axis.val rows category layer))) := by
  have least := cellKey_min ordinary axis rows category layer bounded both
  let source : Set PriceData := {d | ∃ a ∈ rows, ∃ b ∈ rows, classOf axis.val a b = category.val ∧
    pairData ordinary.val layer a b = d}
  have sizes : ∀ a ∈ source, a.commonOnes + a.commonZeros ≤ 6 := by
    rintro _ ⟨a, ha, b, hb, _, rfl⟩
    exact slope_count_bound ordinary ⟨a, bounded a ha⟩ ⟨b, bounded b hb⟩ small
  have residues : ∀ a ∈ source, a.residue ≤ 2 := by
    rintro _ ⟨a, ha, b, hb, _, rfl⟩
    exact pairResidue_bound layer a b
  have identifies (value : Nat) :
      value ∈ (fun x => encodePrice x (shiftFor layer)) '' source ↔
        ∃ a ∈ rows, ∃ b ∈ rows, classOf axis.val a b = category.val ∧
          value = cell layer (entry ordinary.val a b) := by
    constructor
    · rintro ⟨d, ⟨a, ha, b, hb, selected, rfl⟩, keyEq⟩
      have code := encodeEntry ordinary ⟨a, bounded a ha⟩ ⟨b, bounded b hb⟩ layer small
      exact ⟨a, ha, b, hb, selected, keyEq.symm.trans code.symm⟩
    · rintro ⟨a, ha, b, hb, selected, rfl⟩
      have code := encodeEntry ordinary ⟨a, bounded a ha⟩ ⟨b, bounded b hb⟩ layer small
      exact ⟨_, ⟨a, ha, b, hb, selected, rfl⟩, code.symm⟩
  have least := cellKey_min ordinary axis rows category layer bounded both
  have numerical := decoded_nat_minimum source (shiftFor layer) r _
    (layerShift_bound layer) large sizes residues
    (show IsLeast ((fun x => encodePrice x (shiftFor layer)) '' source) _ from
      ⟨(identifies _).mpr least.1, fun y hy => least.2 ((identifies y).mp hy)⟩)
  have extensional (value : ℤ) :
      value ∈ ((fun a : PriceData => price a.commonOnes a.commonZeros a.residue (shiftFor layer) r) '' source) ↔
      ∃ a ∈ rows, ∃ b ∈ rows, classOf axis.val a b = category.val ∧
        value = price (pairData ordinary.val layer a b).commonOnes
          (pairData ordinary.val layer a b).commonZeros (residueFor layer a b) (shiftFor layer) r := by
    constructor
    · rintro ⟨d, ⟨a, ha, b, hb, cls, rfl⟩, eq⟩
      exact ⟨a, ha, b, hb, cls, eq.symm⟩
    · rintro ⟨a, ha, b, hb, cls, rfl⟩
      exact ⟨_, ⟨a, ha, b, hb, cls, rfl⟩, rfl⟩
  exact ⟨(extensional _).mp numerical.1, fun v hv => numerical.2 ((extensional v).mpr hv)⟩



private theorem bit_cases : ∀ (a b : Bool) (side : Fin 3),
    a.toNat + b.toNat = side.val ↔
      (a = (sides side).1 ∧ b = (sides side).2) ∨
      (b = (sides side).1 ∧ a = (sides side).2) := by decide +kernel

private theorem residue_as_rows (layer : Fin 3) (a b : Nat) :
    ((residueFor layer a b : ℕ) : ℤ) =
      if layer = 0 then 0 else ((popFast a : ℤ) - (layer.val-1 : ℕ)) % 2 +
        ((popFast b : ℤ) - (layer.val-1 : ℕ)) % 2 := by
  fin_cases layer <;>
    simp only [residueFor, Fin.natCast_eq_mk, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceEq, ite_true, ite_false, Nat.reduceEqDiff, Nat.sub_zero, Nat.reduceSub] <;> omega

private theorem row_pair_cost_exact {m : Nat}
    (M : Finset (Finset (Fin 7))) (rows : Fin (m+1) → ↥M) (ex : ↥(groups M))
    (radius : Nat) (ordinary : Fin 128) (layer : Fin 3)
    (axisIn : decode ordinary.val = ordinaryAxes M ex)
    (a b : Fin 128) (i j : Fin (m+1)) (left : decode a.val = (rows i).val)
    (right : decode b.val = (rows j).val) :
    (if layer = 0 then regularPrice M rows radius ex i j else oddGridPrice M rows radius ex
      (layer.val - 1 : ℕ) i j) =
    price (pairData ordinary.val layer a.val b.val).commonOnes
      (pairData ordinary.val layer a.val b.val).commonZeros (residueFor layer a.val b.val)
      (shiftFor layer) radius := by
  have base := regular_price_exact M rows ex radius ordinary a b i j axisIn left right
  have rowA : popFast a.val = (rows i).val.card := (pop_eq_card a).trans (congrArg Finset.card left)
  have rowB : popFast b.val = (rows j).val.card := (pop_eq_card b).trans (congrArg Finset.card right)
  rw [price, residue_as_rows layer a.val b.val]
  by_cases zero : layer = 0
  · simpa [zero, pairData, shiftFor] using base
  · simp only [zero, ite_false, oddGridPrice, base, pairData, shiftFor, ← rowA, ← rowB]
    ring

theorem pair_transport {m : Nat}
    (M : Finset (Finset (Fin 7))) (rows : Fin (m+1) → ↥M) (ex : ↥(groups M))
    (masks : List Nat) (ordinary : Fin 128) (axis : Fin 7)
    (axisIn : decode ordinary.val = ordinaryAxes M ex)
    (bounded : ∀ a ∈ masks, a < 128)
    (mapsTo : ∀ j, ∃ a ∈ masks, decode a = (rows j).val)
    (onto : ∀ a ∈ masks, ∃ j, decode a = (rows j).val)
    (memberBit : ∀ a j, decode a = (rows j).val → groupMember rows j ex = a.testBit axis.val)
    (both : ∀ bit : Bool, ∃ a ∈ masks, a.testBit axis.val = bit)
    (small : popFast ordinary.val ≤ 6) (layer side : Fin 3) (r : Nat) (large : 7 ≤ r) :
    let direct (i j : Fin (m+1)) : ℤ :=
      if layer = 0 then regularPrice M rows r ex i j else oddGridPrice M rows r ex (layer.val-1 : Nat) i j
    IsLeast (pairCostsWithBits (fun i j => (direct i j : ℝ))
      (fun j => groupMember rows j ex) (sides side).1 (sides side).2)
      (priceAt r (decodePrice (cellKey ordinary.val axis.val masks side layer)) : ℝ) := by
  intro direct
  let candidates : Set ℤ := {v | ∃ a ∈ masks, ∃ b ∈ masks, classOf axis.val a b = side.val ∧
    v = price (pairData ordinary.val layer a b).commonOnes
      (pairData ordinary.val layer a b).commonZeros (residueFor layer a b) (shiftFor layer) r}
  have least : IsLeast candidates _ :=
    cellKey_has_eval ordinary axis masks side layer r large bounded both small
  have eval (a b : Nat) (ha : a ∈ masks) (hb : b ∈ masks) (i j : Fin (m+1))
      (left : decode a = (rows i).val) (right : decode b = (rows j).val) :
      direct i j = price (pairData ordinary.val layer a b).commonOnes
        (pairData ordinary.val layer a b).commonZeros (residueFor layer a b) (shiftFor layer) r :=
    row_pair_cost_exact M rows ex r ordinary layer axisIn ⟨a, bounded a ha⟩ ⟨b, bounded b hb⟩ i j left right
  have symmetric (i j : Fin (m+1)) : direct i j = direct j i := by
    obtain ⟨a, ha, ai⟩ := mapsTo i
    obtain ⟨b, hb, bj⟩ := mapsTo j
    rw [eval a b ha hb i j ai bj, eval b a hb ha j i bj ai]
    simp [pairData, residueFor, Nat.and_assoc, Nat.and_comm a b, Nat.or_comm a b,
      Nat.add_comm (popFast a % 2) (popFast b % 2)]
  have sideMatches (a b : Nat) (ha : a ∈ masks) (hb : b ∈ masks) :
      classOf axis.val a b = side.val ↔
        (a.testBit axis.val = (sides side).1 ∧ b.testBit axis.val = (sides side).2) ∨
        (b.testBit axis.val = (sides side).1 ∧ a.testBit axis.val = (sides side).2) := by
    unfold classOf
    rw [display_bit ⟨a, bounded a ha⟩ axis, display_bit ⟨b, bounded b hb⟩ axis]
    exact bit_cases _ _ _
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, b, hb, cl, value⟩ := least.1
    obtain ⟨i, left⟩ := onto a ha
    obtain ⟨j, right⟩ := onto b hb
    have pi := memberBit a i left
    have pj := memberBit b j right
    have same := (eval a b ha hb i j left right).trans value.symm
    rcases (sideMatches a b ha hb).mp cl with first | swapped
    · exact ⟨i, j, pi.trans first.1, pj.trans first.2, congrArg (fun z : ℤ => (z : ℝ)) same.symm⟩
    · exact ⟨j, i, pj.trans swapped.1, pi.trans swapped.2,
        congrArg (fun z : ℤ => (z : ℝ)) ((symmetric j i).trans same).symm⟩
  · rintro _ ⟨i, j, left, right, rfl⟩
    obtain ⟨a, ha, ai⟩ := mapsTo i
    obtain ⟨b, hb, bj⟩ := mapsTo j
    have cl := (sideMatches a b ha hb).mpr
      (Or.inl ⟨(memberBit a i ai).symm.trans left, (memberBit b j bj).symm.trans right⟩)
    have comparison := least.2 (show direct i j ∈ candidates from ⟨a, ha, b, hb, cl, eval a b ha hb i j ai bj⟩)
    exact Int.cast_le.mpr comparison

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

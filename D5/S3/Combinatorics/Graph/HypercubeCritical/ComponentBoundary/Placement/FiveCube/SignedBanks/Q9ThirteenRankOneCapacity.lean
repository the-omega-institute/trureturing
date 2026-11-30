import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenCounterCounts
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FiveCubeStarSupport
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCandidate
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenRankOneTransfer
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAmbient

/-! Capacity of a rank-one colour in the normalized thirteen-pure layout
whose three mixed masks are 0, 3, 5 and whose other red masks are 8, 11, 13.
The selected blue point in mixed bank zero is the origin. Each centre receives
the common chosen free-word support of its three incident leaves. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenRankOneCapacity

open Q9SharedContactCNF (Word)
open Q9FourteenCounterCounts (chosenWords)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec cubeBitVec_xor_single)
open BalancedCriticalSpectrum (Q)
open Q9FiveCubeStarSupport (leaf)
open Q9ModThreeTransverseCompression (freeAction)
open Q9IsotropicHuang (flipSign parity)
open Q9FourteenPureCandidate (Candidate)
open Q9ChosenBankTransport (chosenSupport lift transverse mem_chosenSupport_iff)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ThirteenRankOneTransfer (prism chosen_leaves_and_centres)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization (normalize)
open Q9TightDistanceTwoNormalized (normalize_minimumDisplacements)
open private normalize_hammingDist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactNormalized
open private normalize_regular_balanced normalize_chosenSupport from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAmbient
open Q9MinimumDistanceOperator (minimumDisplacements)
open private parity_filter_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges
open private mem_chosenWords from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenCounterCounts
open private lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private differingAxes mem_minimumDisplacements from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private freeAction_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression

local instance : Fintype (BitVec 5) :=
  Fintype.ofEquiv (Fin 32) (BitVec.equivFin (m := 5)).toEquiv.symm
local instance : Fintype Word :=
  Fintype.ofEquiv (Fin 512) (BitVec.equivFin (m := 9)).toEquiv.symm

private def freeAxes : List (BitVec 5) := [1, 2, 4, 8, 16]
private def axes : List Word := [1, 2, 4, 8, 16, 32, 64, 128, 256]

private def sign (x direction : Nat) : Int :=
  if ((BitVec.ofNat 5 ((x ^^^ 31) &&& (direction - 1))).cpop.toNat % 2) == 0 then 1 else -1

private def centered (digit : Nat) : Int :=
  if digit % 3 == 2 then -1 else Int.ofNat (digit % 3)

private theorem centered_cast (n : Nat) : (centered n : ZMod 3) = (n : ZMod 3) := by
  unfold centered
  rw [← ZMod.natCast_mod n 3]
  by_cases hn : n % 3 = 2
  · rw [hn]
    decide
  · simpa [hn] using ZMod.intCast_mod (n : Int) 3

private theorem centered_ne_zero (n : Nat) :
    centered n ≠ 0 ↔ (n : ZMod 3) ≠ 0 := by
  rw [← ZMod.natCast_mod n 3]
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [centered, h] <;> decide

private theorem code_exists (a : Fin 5 → ZMod 3) :
    ∃ c : Fin 243, ∀ i : Fin 5, (centered (c.val / 3 ^ i.val) : ZMod 3) = a i := by
  let d (i : Fin 5) := (a i).val
  have h0 := (a 0).val_lt
  have h1 := (a 1).val_lt
  have h2 := (a 2).val_lt
  have h3 := (a 3).val_lt
  have h4 := (a 4).val_lt
  let n := d 0 + 3 * d 1 + 9 * d 2 + 27 * d 3 + 81 * d 4
  have hn : n < 243 := by dsimp [n, d]; omega
  refine ⟨⟨n, hn⟩, fun i => ?_⟩
  rw [centered_cast, ← ZMod.natCast_mod _ 3, ← ZMod.natCast_zmod_val (a i)]
  congr 1
  fin_cases i <;> simp only [Fin.val_mk, Fin.reduceFinMk] <;>
    dsimp [n, d] <;> omega

private def evenPart (code : Fin 243) (u : BitVec 5) : Int :=
  match u.toNat with
  | 30 => centered code.val
  | 29 => centered (code.val / 3)
  | 27 => centered (code.val / 9)
  | 23 => centered (code.val / 27)
  | 15 => centered (code.val / 81)
  | _ => 0

private def field (code : Fin 243) (u : BitVec 5) : Int :=
  if u.cpop.toNat % 2 == 0 then evenPart code u
  else centered (Int.toNat ((freeAxes.map fun i =>
    sign u.toNat i.toNat * evenPart code (u ^^^ i)).sum % 3))

private def starIndex (n : Nat) : Option (Fin 5) :=
  match n with
  | 30 => some 0
  | 29 => some 1
  | 27 => some 2
  | 23 => some 3
  | 15 => some 4
  | _ => none

private theorem starIndex_some : ∀ (u : BitVec 5) (i : Fin 5),
    starIndex u.toNat = some i → cubeBitVec 5 u = leaf i := by
  decide +kernel

private theorem starIndex_none : ∀ (u : BitVec 5) (i : Fin 5),
    starIndex u.toNat = none → cubeBitVec 5 u ≠ leaf i := by
  decide +kernel

private theorem evenPart_index (code : Fin 243) (u : BitVec 5) :
    evenPart code u = match starIndex u.toNat with
      | some i => centered (code.val / 3 ^ i.val)
      | none => 0 := by
  unfold evenPart starIndex
  split <;> simp

private theorem flip_encoding : ∀ u : BitVec 5, ∀ i : Fin 5,
    cubeBitVec 5 (u ^^^ BitVec.ofNat 5 (2 ^ i.val)) =
      BalancedCriticalSpectrum.flip (cubeBitVec 5 u) i ∧
    sign u.toNat (2 ^ i.val) = flipSign i (cubeBitVec 5 u) := by
  decide +kernel

private theorem encoded_even_part (f : Q 5 → ZMod 3)
    (hf : ∀ x, (∀ i, x ≠ leaf i) → f x = 0) :
    ∃ code : Fin 243, ∀ u : BitVec 5, (evenPart code u : ZMod 3) = f (cubeBitVec 5 u) := by
  obtain ⟨code, hc⟩ := code_exists fun i => f (leaf i)
  refine ⟨code, fun u => ?_⟩
  rw [evenPart_index]
  cases h : starIndex u.toNat with
  | none =>
    rw [hf _ (fun i => starIndex_none u i h)]
    simp
  | some i =>
    rw [starIndex_some u i h]
    exact hc i

private theorem encoded_field (f : Q 5 → ZMod 3)
    (hf : ∀ x, (∀ i, x ≠ leaf i) → f x = 0) :
    ∃ code : Fin 243,
      ∀ u : BitVec 5, field code u ≠ 0 ↔
        (if u.cpop.toNat % 2 = 0 then f else freeAction f) (cubeBitVec 5 u) ≠ 0 := by
  obtain ⟨code, hc⟩ := encoded_even_part f hf
  refine ⟨code, fun u => ?_⟩
  by_cases hu : u.cpop.toNat % 2 = 0
  · rw [ite_eq_left hu]
    simp only [field, hu, beq_self_eq_true, ite_true]
    rw [← hc]
    rw [evenPart_index]
    split
    · rw [centered_cast]
      exact centered_ne_zero _
    · simp
  · rw [ite_eq_right hu]
    simp only [field, beq_iff_eq, hu, ite_false]
    rw [centered_ne_zero]
    let s := (freeAxes.map fun i =>
      sign u.toNat i.toNat * evenPart code (u ^^^ i)).sum
    have hs : (Int.toNat (s % 3) : ZMod 3) = (s : ZMod 3) := by
      have hnonneg : 0 ≤ s % 3 := Int.emod_nonneg _ (by decide)
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
      exact ZMod.intCast_mod s 3
    change (Int.toNat (s % 3) : ZMod 3) ≠ 0 ↔ _
    rw [hs]
    have hm (i : Fin 5) :
        ((sign u.toNat (2 ^ i.val) *
          evenPart code (u ^^^ BitVec.ofNat 5 (2 ^ i.val))) : ZMod 3) =
        (flipSign i (cubeBitVec 5 u) : ZMod 3) *
          f (BalancedCriticalSpectrum.flip (cubeBitVec 5 u) i) := by
      rw [hc, (flip_encoding u i).1, (flip_encoding u i).2]
    have hw : (s : ZMod 3) = freeAction f (cubeBitVec 5 u) := by
      rw [freeAction_apply, Fin.sum_univ_five]
      simp only [s, freeAxes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.cast_add, Int.cast_zero, add_zero]
      have hm0 := hm 0
      have hm1 := hm 1
      have hm2 := hm 2
      have hm3 := hm 3
      have hm4 := hm 4
      norm_num at hm0 hm1 hm2 hm3 hm4
      rw [← hm0, ← hm1, ← hm2, ← hm3, ← hm4] <;> simp [add_assoc]
    rw [hw]

private def freeWords : List (BitVec 5) := (List.range 32).map (BitVec.ofNat 5)

private def freeSupport (code : Fin 243) (odd : Bool) : List (BitVec 5) :=
  freeWords.filter fun u => (u.cpop.toNat % 2 == 1) == odd && field code u != 0

private def bankWord (p : Nat) (u : BitVec 5) : Word :=
  BitVec.ofNat 9 (32 * p + u.toNat)

private def inBank (p : Nat) (L : List (BitVec 5)) : List Word :=
  L.map (bankWord p)

private def chosenOfLeaves (even odd : List (BitVec 5)) : List Word :=
  [0, 3, 5].flatMap (fun p => inBank p even) ++
  [8, 11, 13].flatMap (fun p => inBank p odd)

private def centresOfLeaves (even odd : List (BitVec 5)) : List Word :=
  inBank 1 even ++ inBank 9 odd

private def redChosen (code : Fin 243) : List Word :=
  chosenOfLeaves (freeSupport code false) (freeSupport code true)

private def redCentres (code : Fin 243) : List Word :=
  centresOfLeaves (freeSupport code false) (freeSupport code true)

private def mark (mask : Nat) (v : Word) : Nat :=
  mask ||| (1 <<< v.toNat)

private def chosenDisplacements : List Word :=
  0 :: ((axes.take 5).flatMap fun a => (axes.take 5).filterMap fun b =>
    if a.toNat < b.toNat then some (a ^^^ b) else none) ++
  (([1, 2] : List Word).flatMap fun a => (axes.drop 5).map fun b => a ^^^ b)

private def markFrom (displacements : List Word) (mask : Nat) (v : Word) : Nat :=
  displacements.foldl (fun blocked d => mark blocked (v ^^^ d)) mask

private theorem testBit_mark (mask : Nat) (v w : Word) :
    (mark mask v).testBit w.toNat = true ↔ mask.testBit w.toNat = true ∨ w = v := by
  simp [mark, Nat.shiftLeft_eq, Nat.testBit_two_pow, BitVec.toNat_inj]
  exact or_congr Iff.rfl eq_comm

private theorem testBit_markFrom (displacements : List Word) (mask : Nat) (v w : Word) :
    (markFrom displacements mask v).testBit w.toNat = true ↔
      mask.testBit w.toNat = true ∨ ∃ d ∈ displacements, w = v ^^^ d := by
  induction displacements generalizing mask with
  | nil => simp [markFrom]
  | cons a rest ih =>
    change (markFrom rest (mark mask (v ^^^ a)) v).testBit w.toNat = true ↔ _
    rw [ih, testBit_mark]
    constructor
    · rintro ((hm | he) | ⟨d, hd, he⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨a, List.mem_cons_self, he⟩
      · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, he⟩
    · rintro (hm | ⟨d, hd, he⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact Or.inl (Or.inr he)
        · exact Or.inr ⟨d, hd, he⟩

private theorem testBit_blocked (vertices displacements : List Word) (mask : Nat) (w : Word) :
    (vertices.foldl (markFrom displacements) mask).testBit w.toNat = true ↔
      mask.testBit w.toNat = true ∨
        ∃ v ∈ vertices, ∃ d ∈ displacements, w = v ^^^ d := by
  induction vertices generalizing mask with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih, testBit_markFrom]
    constructor
    · rintro ((hm | ⟨d, hd, he⟩) | ⟨v, hv, d, hd, he⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨a, List.mem_cons_self, d, hd, he⟩
      · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, d, hd, he⟩
    · rintro (hm | ⟨v, hv, d, hd, he⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inl (Or.inr ⟨d, hd, he⟩)
        · exact Or.inr ⟨v, hv, d, hd, he⟩

private def allowedBlue (chosen opposite : List Word) : List Word :=
  let forbidden := opposite.foldl (markFrom axes)
    (chosen.foldl (markFrom chosenDisplacements) 0)
  chosenWords.filter fun v => !([8, 11, 13].contains (v.toNat / 32)) &&
    !forbidden.testBit v.toNat

private theorem mem_allowedBlue {chosen opposite : List Word} {w : Word}
    (hword : w ∈ chosenWords) (hbank : w.toNat / 32 ∉ ([8, 11, 13] : List Nat))
    (hchosen : ∀ v ∈ chosen, ∀ d ∈ chosenDisplacements, w ≠ v ^^^ d)
    (hcentre : ∀ v ∈ opposite, ∀ d ∈ axes, w ≠ v ^^^ d) :
    w ∈ allowedBlue chosen opposite := by
  unfold allowedBlue
  apply List.mem_filter.mpr
  refine ⟨hword, Bool.and_eq_true_iff.mpr ⟨by simp [hbank], ?_⟩⟩
  rw [Bool.not_eq_true']
  by_contra hn
  have ht := Bool.eq_true_of_not_eq_false hn
  rw [testBit_blocked, testBit_blocked] at ht
  rcases ht with (hz | ⟨v, hv, d, hd, hwd⟩) | ⟨v, hv, d, hd, hwd⟩
  · simp at hz
  · exact hchosen v hv d hd hwd
  · exact hcentre v hv d hd hwd

private def bitAxes (d : Word) : Finset (Fin 9) :=
  Finset.univ.filter fun i => cubeBitVec 9 d i = true

private theorem differingAxes_xor (v d : Word) :
    differingAxes (cubeBitVec 9 v) (cubeBitVec 9 (v ^^^ d)) = bitAxes d := by
  ext i
  simp only [differingAxes, bitAxes, Finset.mem_filter, Finset.mem_univ, true_and]
  change v.getLsbD i.val ≠ (v ^^^ d).getLsbD i.val ↔ d.getLsbD i.val = true
  rw [BitVec.getLsbD_xor]
  cases v.getLsbD i.val <;> cases d.getLsbD i.val <;> decide

private theorem chosen_delta :
    ∀ d : Word, d ∈ chosenDisplacements → d = 0 ∨
      ((bitAxes d).card = 2 ∧ ((bitAxes d ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 9))) ∨
        ∃ i : Fin 4, bitAxes d = {0, transverse i} ∨ bitAxes d = {1, transverse i})) := by
  decide +kernel

private theorem axial_delta :
    ∀ d : Word, d ∈ axes → (bitAxes d).card = 1 := by
  decide +kernel

private theorem dist_xor (v d : Word) :
    hammingDist (cubeBitVec 9 v) (cubeBitVec 9 (v ^^^ d)) = (bitAxes d).card := by
  exact congrArg Finset.card (differingAxes_xor v d)

private theorem no_chosen_contact {R B : Finset (Q 9)} (h : Candidate R B)
    {v d : Word} (hv : cubeBitVec 9 v ∈ R) (hd : d ∈ chosenDisplacements)
    (hp : Q9IsotropicHuang.parity (cubeBitVec 9 v) = false) :
    cubeBitVec 9 (v ^^^ d) ∉ B := by
  intro hb
  rcases chosen_delta d hd with rfl | ⟨hcard, hshape⟩
  · have hn := h.sep _ hv _ hb
    simp at hn
  · have hd : bitAxes d ∈ minimumDisplacements R B false 2 :=
      mem_minimumDisplacements.mpr ⟨_, hv, _, hb, hp,
        (dist_xor v d).trans hcard, differingAxes_xor v d⟩
    rcases hshape with hfree | ⟨i, hi | hi⟩
    · exact h.inside _ hd hfree
    · exact (h.missing i).1 (hi ▸ hd)
    · exact (h.missing i).2 (hi ▸ hd)

private def verified (code : Fin 243) : Bool :=
  let chosen := redChosen code
  if chosen.length < 33 then true
  else decide (chosen.length + (allowedBlue chosen (redCentres code)).length ≤ 126)

private def joinCode (a : Fin 27) (b : Fin 9) : Fin 243 :=
  ⟨9 * a.val + b.val, by omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem checked_prefix (a : Fin 27) :
    ∀ b : Fin 9, verified (joinCode a b) = true := by
  fin_cases a <;> decide +kernel

private theorem all_checked (c : Fin 243) : verified c = true := by
  let a : Fin 27 := ⟨c.val / 9, by omega⟩
  let b : Fin 9 := ⟨c.val % 9, by omega⟩
  have hc : joinCode a b = c := by
    apply Fin.ext
    simp only [joinCode, a, b]
    omega
  exact hc ▸ checked_prefix a b

/-- Red chosen words on the leaf banks and their two opposite centre receivers
leave at most 126 chosen positions in the rank-one layout once red has 33
chosen words. The bound uses only the centre receivers' forbidden shadows. -/
theorem capacity (code : Fin 243) (hlarge : 33 ≤ (redChosen code).length) :
    (redChosen code).length + (allowedBlue (redChosen code) (redCentres code)).length ≤ 126 := by
  have h := all_checked code
  simpa [verified, Nat.not_lt.mpr hlarge] using h

#print axioms capacity

private def fieldWords (f : Q 5 → ZMod 3) (odd : Bool) : List (BitVec 5) :=
  freeWords.filter fun u => (u.cpop.toNat % 2 == 1) == odd &&
    decide ((if odd then freeAction f else f) (cubeBitVec 5 u) ≠ 0)

/-- Chosen words in the three lower and three upper leaves of the prism. -/
def redChosenWords (f : Q 5 → ZMod 3) : List Word :=
  chosenOfLeaves (fieldWords f false) (fieldWords f true)

/-- The two opposite-parity centres read the chosen masks of their three leaves. -/
def redCentreWords (f : Q 5 → ZMod 3) : List Word :=
  centresOfLeaves (fieldWords f false) (fieldWords f true)

/-- Blue capacity after excluding the shadows of the red chosen words and the two
opposite-parity receivers, with the three red pure banks removed. -/
def availableBlueWords (f : Q 5 → ZMod 3) : List Word :=
  allowedBlue (redChosenWords f) (redCentreWords f)

/-- A lower free field on the five-leaf star and its signed Huang transform
give a combined chosen capacity of at most 126. -/
theorem capacity_of_star_field (f : Q 5 → ZMod 3)
    (hf : ∀ x, (∀ i, x ≠ leaf i) → f x = 0)
    (hlarge : 33 ≤ (redChosenWords f).length) :
    (redChosenWords f).length + (availableBlueWords f).length ≤ 126 := by
  obtain ⟨code, hc⟩ := encoded_field f hf
  have hw (odd : Bool) : freeSupport code odd = fieldWords f odd := by
    unfold freeSupport fieldWords
    apply List.filter_congr
    intro u _
    have hrem : u.cpop.toNat % 2 = 0 ∨ u.cpop.toNat % 2 = 1 := by omega
    apply Bool.eq_iff_iff.mpr
    rcases hrem with h | h <;> cases odd <;>
      simp [h, beq_iff_eq, hc u]
  have hred : redChosen code = redChosenWords f := by
    simp [redChosen, redChosenWords, hw]
  have hcentres : redCentres code = redCentreWords f := by
    simp [redCentres, redCentreWords, hw]
  have h := capacity code (hred.symm ▸ hlarge)
  simpa [hred, hcentres, availableBlueWords] using h

#print axioms capacity_of_star_field

open Classical in
/-- The two receiver shadows and the red chosen words rule out a separated pair
of size 258 whenever the red masks come from the normalized rank-one star field. -/
theorem excludes_of_star_masks {R B : Finset (Q 9)} (h : Candidate R B)
    (f : Q 5 → ZMod 3) (hf : ∀ x, (∀ i, x ≠ leaf i) → f x = 0)
    (hR : ∀ w : Word, w ∈ redChosenWords f ↔
      cubeBitVec 9 w ∈ R ∧ Q9IsotropicHuang.parity (cubeBitVec 9 w) = false)
    (hcentres : ∀ w ∈ redCentreWords f, cubeBitVec 9 w ∈ R)
    (hB : ∀ w : Word, cubeBitVec 9 w ∈ B →
      Q9IsotropicHuang.parity (cubeBitVec 9 w) = false →
        w.toNat / 32 ∉ ([8, 11, 13] : List Nat)) : False := by
  let re : Finset (Q 9) := R.filter (fun x => Q9IsotropicHuang.parity x = false)
  let be : Finset (Q 9) := B.filter (fun x => Q9IsotropicHuang.parity x = false)
  have hred : re ⊆ (redChosenWords f).toFinset.map (cubeBitVec 9).toEmbedding := by
    intro x hx
    obtain ⟨w, rfl⟩ := (cubeBitVec 9).surjective x
    exact Finset.mem_map.mpr ⟨w, List.mem_toFinset.mpr ((hR w).mpr (Finset.mem_filter.mp hx)), rfl⟩
  have hblue : be ⊆ (availableBlueWords f).toFinset.map (cubeBitVec 9).toEmbedding := by
    intro x hx
    obtain ⟨w, rfl⟩ := (cubeBitVec 9).surjective x
    obtain ⟨hwb, hwp⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_map.mpr ⟨w, List.mem_toFinset.mpr ?_, rfl⟩
    apply mem_allowedBlue ((mem_chosenWords w).mpr hwp) (hB w hwb hwp)
    · intro v hv d hd he
      obtain ⟨hvR, hvp⟩ := (hR v).mp hv
      exact no_chosen_contact h hvR hd hvp (he ▸ hwb)
    · intro v hv d hd he
      have hsep := h.sep _ (hcentres v hv) _ hwb
      rw [he, dist_xor, axial_delta d hd] at hsep
      omega
  have hr := Finset.card_le_card hred
  have hb := Finset.card_le_card hblue
  rw [Finset.card_map] at hr hb
  have hrl : re.card ≤ (redChosenWords f).length :=
    hr.trans (Multiset.toFinset_card_le (redChosenWords f : Multiset Word))
  have hbl : be.card ≤ (availableBlueWords f).length :=
    hb.trans (Multiset.toFinset_card_le (availableBlueWords f : Multiset Word))
  have hrc : 2 * re.card = R.card := parity_filter_card R false h.regularR
  have hbc : 2 * be.card = B.card := parity_filter_card B false h.regularB
  have hcap := capacity_of_star_field f hf (by have := h.largeR; omega)
  have htotal := h.total
  omega

#print axioms excludes_of_star_masks

private theorem bankWord_decode : ∀ (p : Mask) (u : BitVec 5),
    cubeBitVec 9 (bankWord p.val u) = lift (cubeBitVec 5 u) (cubeMask p) ∧
    (bankWord p.val u).toNat / 32 = p.val ∧
    BitVec.ofNat 5 (bankWord p.val u).toNat = u ∧
    (parity (cubeBitVec 9 (bankWord p.val u)) = false ↔
      u.cpop.toNat % 2 = (BitVec.ofNat 4 p.val).cpop.toNat % 2) := by
  decide +kernel

private theorem bankWord_reconstruct : ∀ w : Word,
    bankWord (w.toNat / 32) (BitVec.ofNat 5 w.toNat) = w ∧ w.toNat / 32 < 16 := by
  decide +kernel

private theorem mem_fieldWords (f : Q 5 → ZMod 3) (b : Bool) (u : BitVec 5) :
    u ∈ fieldWords f b ↔ ((u.cpop.toNat % 2 == 1) = b) ∧
      (if b then freeAction f else f) (cubeBitVec 5 u) ≠ 0 := by
  have hall : ∀ u : BitVec 5, u ∈ freeWords := by decide +kernel
  simp [fieldWords, hall u]

private theorem mem_bankWord (p : Mask) (n : Nat) (hn : n < 16)
    (L : List (BitVec 5)) (u : BitVec 5) :
    bankWord p.val u ∈ inBank n L ↔ p.val = n ∧ u ∈ L := by
  let q : Mask := ⟨n, hn⟩
  constructor
  · intro h
    obtain ⟨v, hv, hvu⟩ := List.mem_map.mp h
    change bankWord q.val v = bankWord p.val u at hvu
    have hp := congrArg (fun w : Word => w.toNat / 32) hvu
    rw [(bankWord_decode q v).2.1, (bankWord_decode p u).2.1] at hp
    have hu := congrArg (fun w : Word => BitVec.ofNat 5 w.toNat) hvu
    rw [(bankWord_decode q v).2.2.1, (bankWord_decode p u).2.2.1] at hu
    exact ⟨hp.symm, hu ▸ hv⟩
  · rintro ⟨hp, hu⟩
    exact List.mem_map.mpr ⟨u, hu, by rw [hp]⟩

private theorem mem_redChosenWord (f : Q 5 → ZMod 3) (p : Mask) (u : BitVec 5) :
    bankWord p.val u ∈ redChosenWords f ↔
      (p ∈ ({0, 3, 5} : Finset Mask) ∧ u ∈ fieldWords f false) ∨
      (p ∈ ({8, 11, 13} : Finset Mask) ∧ u ∈ fieldWords f true) := by
  simp only [redChosenWords, chosenOfLeaves, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append, mem_bankWord p 0 (by decide),
    mem_bankWord p 3 (by decide), mem_bankWord p 5 (by decide), mem_bankWord p 8 (by decide),
    mem_bankWord p 11 (by decide), mem_bankWord p 13 (by decide),
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.reduceFinMk]
  tauto

private theorem even_off_star_distance : ∀ u : BitVec 5,
    parity (cubeBitVec 9 (bankWord 0 u)) = false →
    (∀ i, cubeBitVec 5 u ≠ leaf i) →
    (hammingDist (cubeBitVec 9 (bankWord 0 u)) (cubeBitVec 9 (0 : Word)) = 0 ∨
      hammingDist (cubeBitVec 9 (bankWord 0 u)) (cubeBitVec 9 (0 : Word)) = 2) ∧
    differingAxes (cubeBitVec 9 (bankWord 0 u)) (cubeBitVec 9 (0 : Word)) ⊆
      ({0, 1, 2, 3, 4} : Finset (Fin 9)) := by
  decide +kernel

open Classical in
/-- The rank-one prism case with a chosen blue point normalized to the origin
has fewer than 129 available chosen vertices. -/
theorem no_rank_one_prism {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false = prism.map cubeMask.toEmbedding)
    (hB : ∀ p ∈ ({8, 11, 13} : Finset Mask), cubeMask p ∉ chosenSupport B false)
    (hzero : cubeBitVec 9 (0 : Word) ∈ B) : False := by
  obtain ⟨f, hlow, hhigh, hc1, hc9⟩ :=
    chosen_leaves_and_centres h.regularR h.balancedR hR
  have hbank (p : Mask) (u : BitVec 5) :
      cubeBitVec 9 (bankWord p.val u) ∈ R ∧ parity (cubeBitVec 9 (bankWord p.val u)) = false ↔
        lift (cubeBitVec 5 u) (cubeMask p) ∈ bank R transverse false (cubeMask p) := by
    rw [(bankWord_decode p u).1, mem_bank, lift_transverse]
    simp
  have hf (x : Q 5) (hoff : ∀ i, x ≠ leaf i) : f x = 0 := by
    by_contra hn
    obtain ⟨u, rfl⟩ := (cubeBitVec 5).surjective x
    obtain ⟨hx, hp⟩ := (hbank 0 u).mpr ((hlow 0 (by decide) _).mpr hn)
    obtain ⟨hd, hsub⟩ := even_off_star_distance u hp hoff
    rcases hd with hd | hd
    · have hs := h.sep _ hx _ hzero
      change 2 ≤ hammingDist (cubeBitVec 9 (bankWord 0 u)) (cubeBitVec 9 (0 : Word)) at hs
      omega
    · exact h.inside _ (mem_minimumDisplacements.mpr ⟨_, hx, _, hzero, hp, hd, rfl⟩) hsub
  refine excludes_of_star_masks h f hf ?_ ?_ ?_
  · intro w
    let p : Mask := ⟨w.toNat / 32, (bankWord_reconstruct w).2⟩
    let u := BitVec.ofNat 5 w.toNat
    have hw : bankWord p.val u = w := (bankWord_reconstruct w).1
    rw [← hw, mem_redChosenWord, hbank, mem_fieldWords, mem_fieldWords]
    by_cases hp : p ∈ ({0, 3, 5} : Finset Mask)
    · rw [hlow p hp]
      have hn : p ∉ ({8, 11, 13} : Finset Mask) :=
        Finset.disjoint_left.mp (by decide : Disjoint ({0, 3, 5} : Finset Mask) {8, 11, 13}) hp
      have hpar : (BitVec.ofNat 4 p.val).cpop.toNat % 2 = 0 := (by decide : ∀ q ∈ ({0, 3, 5} : Finset Mask), (BitVec.ofNat 4 q.val).cpop.toNat % 2 = 0) p hp
      have ht : f (cubeBitVec 5 u) ≠ 0 → u.cpop.toNat % 2 = 0 := by
        intro hn
        exact ((bankWord_decode p u).2.2.2.mp
          ((hbank p u).mpr ((hlow p hp _).mpr hn)).2).trans hpar
      simp only [hp, hn, true_and, false_and, or_false, Bool.false_eq_true, ite_false]
      exact ⟨And.right, fun hm => ⟨by simp [ht hm], hm⟩⟩
    · by_cases hp' : p ∈ ({8, 11, 13} : Finset Mask)
      · rw [hhigh p hp']
        have hpar : (BitVec.ofNat 4 p.val).cpop.toNat % 2 = 1 := (by decide : ∀ q ∈ ({8, 11, 13} : Finset Mask), (BitVec.ofNat 4 q.val).cpop.toNat % 2 = 1) p hp'
        have ht : freeAction f (cubeBitVec 5 u) ≠ 0 → u.cpop.toNat % 2 = 1 := by
          intro hn
          exact ((bankWord_decode p u).2.2.2.mp
            ((hbank p u).mpr ((hhigh p hp' _).mpr hn)).2).trans hpar
        simp only [hp, hp', false_and, true_and, false_or, ite_true]
        exact ⟨And.right, fun hm => ⟨by simp [ht hm], hm⟩⟩
      · simp [hp, hp']
        intro hmem
        have hsupport := mem_chosenSupport_iff.mpr
          ⟨cubeBitVec 5 u, (mem_bank.mp hmem).1, (mem_bank.mp hmem).2.1⟩
        have hm : p ∈ prism := by simpa [hR] using hsupport
        have hun : prism = ({0, 3, 5} : Finset Mask) ∪ {8, 11, 13} := by decide
        rw [hun, Finset.mem_union] at hm
        exact hm.elim hp hp'
  · intro w hw
    simp only [redCentreWords, centresOfLeaves, inBank, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · obtain ⟨hq, hn⟩ := (mem_fieldWords f false u).mp hu
      change cubeBitVec 9 (bankWord (1 : Mask).val u) ∈ R
      rw [(bankWord_decode 1 u).1]
      have hp : parity (cubeBitVec 9 (bankWord (1 : Mask).val u)) = true := by
        apply Bool.eq_true_of_not_eq_false
        intro he
        have ht : u.cpop.toNat % 2 = 1 := (bankWord_decode 1 u).2.2.2.mp he
        simp [ht] at hq
      rw [(bankWord_decode 1 u).1] at hp
      exact (mem_bank.mp ((hc1 _ hp).mpr (by simpa using hn))).1
    · obtain ⟨hq, hn⟩ := (mem_fieldWords f true u).mp hu
      change cubeBitVec 9 (bankWord (9 : Mask).val u) ∈ R
      rw [(bankWord_decode 9 u).1]
      have hp : parity (cubeBitVec 9 (bankWord (9 : Mask).val u)) = true := by
        apply Bool.eq_true_of_not_eq_false
        intro he
        have ht : u.cpop.toNat % 2 = 0 := (bankWord_decode 9 u).2.2.2.mp he
        simp [ht] at hq
      rw [(bankWord_decode 9 u).1] at hp
      exact (mem_bank.mp ((hc9 _ hp).mpr (by simpa using hn))).1
  · intro w hw hp hb
    let p : Mask := ⟨w.toNat / 32, (bankWord_reconstruct w).2⟩
    let u := BitVec.ofNat 5 w.toNat
    have hw' : bankWord p.val u = w := (bankWord_reconstruct w).1
    rw [← hw', (bankWord_decode p u).1] at hw hp
    have hp' : p ∈ ({8, 11, 13} : Finset Mask) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with he | he | he
      · have : p = 8 := Fin.ext he
        simp [this]
      · have : p = 11 := Fin.ext he
        simp [this]
      · have : p = 13 := Fin.ext he
        simp [this]
    exact hB p hp' (mem_chosenSupport_iff.mpr ⟨_, hw, hp⟩)

#print axioms no_rank_one_prism

open Classical in
/-- Free translation sends a chosen blue point in the mixed bank to the origin
while preserving every transverse mask and every forbidden direction pair. -/
theorem no_rank_one_prism_with_mixed_zero {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false = prism.map cubeMask.toEmbedding)
    (hB : ∀ p ∈ ({8, 11, 13} : Finset Mask), cubeMask p ∉ chosenSupport B false)
    (hzero : cubeMask 0 ∈ chosenSupport B false) : False := by
  obtain ⟨u, hu, hpar⟩ := mem_chosenSupport_iff.mp hzero
  let o := lift u (cubeMask 0)
  let σ := Equiv.refl (Fin 9)
  let E := normalize σ o
  let R' := R.map E.toEmbedding
  let B' := B.map E.toEmbedding
  have hshift : false + parity o = false := by rw [show parity o = false from hpar] <;> rfl
  have hproj (x : Q 9) : E x ∘ transverse = (Equiv.refl (Q 4)) (x ∘ transverse) := by
    funext i
    have ho : o (transverse i) = false := by
      change (o ∘ transverse) i = false
      rw [show o ∘ transverse = cubeMask 0 from lift_transverse u (cubeMask 0)]
      have hz : ∀ j : Fin 4, cubeMask 0 j = false := by decide +kernel
      exact hz i
    change (x (transverse i) != o (transverse i)) = x (transverse i)
    rw [ho]
    cases x (transverse i) <;> rfl
  have hmap (S : Finset (Q 9)) : chosenSupport (S.map E.toEmbedding) false =
      chosenSupport S false := by
    have hh := normalize_chosenSupport σ o (Equiv.refl (Q 4)) hproj S false
    rw [hshift] at hh
    simpa [E, Finset.map_refl] using hh
  obtain ⟨hr, hbr⟩ := normalize_regular_balanced σ o h.regularR h.balancedR
  obtain ⟨hb, hbb⟩ := normalize_regular_balanced σ o h.regularB h.balancedB
  have hd : minimumDisplacements R' B' false 2 = minimumDisplacements R B false 2 := by
    have ht := normalize_minimumDisplacements σ o R B false 2
    rw [hshift] at ht
    have hm : (Finset.mapEmbedding σ.symm.toEmbedding).toEmbedding =
        Function.Embedding.refl (Finset (Fin 9)) := by
      apply Function.Embedding.ext
      intro s
      change s.map (Function.Embedding.refl _) = s
      exact Finset.map_refl
    simpa only [hm, Finset.map_refl] using ht
  have h' : Candidate R' B' := {
    regularR := hr
    regularB := hb
    balancedR := hbr
    balancedB := hbb
    largeR := by simpa only [R', Finset.card_map] using h.largeR
    largeB := by simpa only [B', Finset.card_map] using h.largeB
    total := by simpa only [R', B', Finset.card_map] using h.total
    sep := by
      intro x hx y hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      change 2 ≤ hammingDist (normalize σ o r) (normalize σ o b)
      rw [normalize_hammingDist]
      exact h.sep r hr b hb
    inside := hd.symm ▸ h.inside
    missing := hd.symm ▸ h.missing
  }
  have hz : E o = cubeBitVec 9 (0 : Word) := by
    funext i
    change (o i != o i) = (0 : Word).getLsbD i.val
    simp
  exact no_rank_one_prism h' ((hmap R).trans hR) (by simpa [B', hmap] using hB)
    (Finset.mem_map.mpr ⟨o, hu, hz⟩)

#print axioms no_rank_one_prism_with_mixed_zero

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenRankOneCapacity

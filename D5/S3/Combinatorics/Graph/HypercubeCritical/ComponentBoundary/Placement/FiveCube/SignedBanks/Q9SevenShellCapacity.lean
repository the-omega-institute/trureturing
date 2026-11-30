module

public import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleShellCapacity
import Mathlib.Tactic.IntervalCases

/-!
# Chosen-side capacity of the seven-bank shell

The four transverse bits index the banks and the five free bits index positions
within each bank. The second color may use any bank subject to the contact exclusions.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SevenShellCapacity

open Q9CycleShellCapacity
  (Label chosenParity chosenFreeMask oddBits freeSteps transverseSteps freePairSteps
    wordMask freeWords)

def anchorWord (a : Fin 7) : Nat := ([0, 1, 2, 5, 6, 9, 10] : List Nat).getD a.val 0

def inSeven (a : Fin 7) (p : Nat) : Bool :=
  [0, 1, 2, 5, 6, 9, 10].contains (p ^^^ anchorWord a)

def chosenAtOn (banks : Nat → Bool) (label p u : Nat) : Bool :=
  banks p && chosenParity p u && (chosenFreeMask label).testBit u
def chosenAt (a : Fin 7) (label p u : Nat) : Bool := chosenAtOn (inSeven a) label p u

/-- Count the five free and four transverse neighbors satisfying a predicate. -/
def neighborCount (present : Nat → Nat → Bool) (p u : Nat) : Nat :=
  freeSteps.countP (fun step => present p (u ^^^ step)) +
    transverseSteps.countP (fun step => present (p ^^^ step) u)

def oppositeAtOn (banks : Nat → Bool) (label p u : Nat) : Bool :=
  !chosenParity p u && (neighborCount (chosenAtOn banks label) p u % 2 == 1)

def chosenDegreeOn (banks : Nat → Bool) (label p u : Nat) : Nat :=
  neighborCount (oppositeAtOn banks label) p u

def oppositeAt (a : Fin 7) (label p u : Nat) : Bool := oppositeAtOn (inSeven a) label p u
def chosenDegree (a : Fin 7) (label p u : Nat) : Nat := chosenDegreeOn (inSeven a) label p u

/-- The overlap, adjacency, two-free-bit, and free-bit-zero contact exclusions. -/
def allowedWithDegree (chosen : Nat → Nat → Bool) (degree : Nat) (p u : Nat) : Bool :=
  chosenParity p u && !chosen p u && (degree == 0) &&
    !(freePairSteps.any (fun step => chosen p (u ^^^ step))) &&
    !(transverseSteps.any (fun step => chosen (p ^^^ step) (u ^^^ 1)))

def allowedAtOn (banks : Nat → Bool) (label p u : Nat) : Bool :=
  allowedWithDegree (chosenAtOn banks label) (chosenDegreeOn banks label p u) p u

def allowedAt (a : Fin 7) (label p u : Nat) : Bool := allowedAtOn (inSeven a) label p u

private theorem wordMask_bit (test : Nat → Bool) (u : Nat) (hu : u < 32) :
    (wordMask test).testBit u = test u := by
  have h (words : List Nat) (mask : Nat) :
      (words.foldl (fun m v => if test v then m ||| (1 <<< v) else m) mask).testBit u =
        (mask.testBit u || (test u && decide (u ∈ words))) := by
    induction words generalizing mask with
    | nil => simp
    | cons v words ih =>
      rw [List.foldl_cons, ih]
      by_cases hv : v = u
      · subst v
        cases ht : test u <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_self]
      · cases ht : test v <;> simp [hv, Ne.symm hv, Nat.shiftLeft_eq]
  simpa [wordMask, freeWords, List.mem_range, hu] using h (List.range 32) 0

private def chosenWithMask (banks : Nat → Bool) (mask p u : Nat) : Bool :=
  banks p && chosenParity p u && mask.testBit u

private def freeOddMask (mask : Nat) : Nat :=
  wordMask (fun u => freeSteps.countP (fun step => mask.testBit (u ^^^ step)) % 2 == 1)

private def bankOdd (banks : Nat → Bool) (p : Nat) : Bool :=
  transverseSteps.countP (fun s => banks (p ^^^ s)) % 2 == 1

private def oppositeMask (banks : Nat → Bool) (mask freeOdd p : Nat) : Nat :=
  (if oddBits 4 p then 0x69969669 else 0x96696996) &&&
    ((if banks p then freeOdd else 0) ^^^ (if bankOdd banks p then mask else 0))

private theorem oppositeMask_bit (banks : Nat → Bool) (mask : Nat) (p : Fin 16) (u : Fin 32) :
    (oppositeMask banks mask (freeOddMask mask) p.val).testBit u.val =
      (!chosenParity p.val u.val &&
        (neighborCount (chosenWithMask banks mask) p.val u.val % 2 == 1)) := by
  have hmask : ∀ (p : Fin 16) (u : Fin 32),
      (if oddBits 4 p.val then 0x69969669 else 0x96696996 : Nat).testBit u.val =
        !chosenParity p.val u.val := by decide +kernel
  have hfp : ∀ (u step : Fin 32), step.val ∈ freeSteps →
      oddBits 5 (u.val ^^^ step.val) = !oddBits 5 u.val := by decide +kernel
  have htp : ∀ (p step : Fin 16), step.val ∈ transverseSteps →
      oddBits 4 (p.val ^^^ step.val) = !oddBits 4 p.val := by decide +kernel
  rw [oppositeMask, Nat.testBit_and, hmask, Nat.testBit_xor]
  cases hp : chosenParity p.val u.val
  case true => rfl
  case false =>
    simp only [Bool.not_false, Bool.true_and]
    have hf (s : Nat) (hs : s ∈ freeSteps) : chosenParity p.val (u.val ^^^ s) = true := by
      have hlt : s < 32 := by simp [freeSteps] at hs; omega
      simp only [chosenParity, hfp u ⟨s, hlt⟩ hs]
      cases hb : oddBits 4 p.val <;> cases hu : oddBits 5 u.val <;>
        simp_all [chosenParity]
    have ht (s : Nat) (hs : s ∈ transverseSteps) : chosenParity (p.val ^^^ s) u.val = true := by
      have hlt : s < 16 := by simp [transverseSteps] at hs; omega
      simp only [chosenParity, htp p ⟨s, hlt⟩ hs]
      cases hb : oddBits 4 p.val <;> cases hu : oddBits 5 u.val <;>
        simp_all [chosenParity]
    let d := freeSteps.countP (fun s => mask.testBit (u.val ^^^ s))
    let e := transverseSteps.countP (fun s => banks (p.val ^^^ s))
    have hd : freeSteps.countP (fun s => chosenWithMask banks mask p.val (u.val ^^^ s)) =
        if banks p.val then d else 0 := by
      cases h : banks p.val
      · simp [chosenWithMask, h]
      · simp only [ite_true, d]
        apply List.countP_congr
        intro s hs
        simp [chosenWithMask, h, hf s hs]
    have he : transverseSteps.countP (fun s => chosenWithMask banks mask (p.val ^^^ s) u.val) =
        if mask.testBit u.val then e else 0 := by
      cases h : mask.testBit u.val
      · simp [chosenWithMask, h]
      · simp only [ite_true, e]
        apply List.countP_congr
        intro s hs
        simp [chosenWithMask, h, ht s hs]
    rw [neighborCount, hd, he]
    have hdm : (freeOddMask mask).testBit u.val = (d % 2 == 1) :=
      wordMask_bit _ u.val u.isLt
    have hem : bankOdd banks p.val = (e % 2 == 1) := rfl
    have hfreeBit : (if banks p.val then freeOddMask mask else 0 : Nat).testBit u.val =
        (banks p.val && (d % 2 == 1)) := by
      cases h : banks p.val <;> simp [hdm]
    have hbankBit : (if bankOdd banks p.val then mask else 0 : Nat).testBit u.val =
        (bankOdd banks p.val && mask.testBit u.val) := by
      cases h : bankOdd banks p.val <;> simp
    have hadd (x y : Nat) : ((x % 2 == 1) != (y % 2 == 1)) = ((x + y) % 2 == 1) := by
      rw [Nat.add_mod]
      have hx : x % 2 < 2 := Nat.mod_lt _ (by decide)
      have hy : y % 2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases x % 2 <;> interval_cases y % 2 <;> decide
    rw [hfreeBit, hbankBit, hem]
    cases h : banks p.val <;> cases hm : mask.testBit u.val <;> simp [hadd]

private def oppositeMasks (banks : Nat → Bool) (mask : Nat) : Array Nat :=
  let freeOdd := freeOddMask mask
  Array.ofFn fun p : Fin 16 => oppositeMask banks mask freeOdd p.val

private def cachedOpposite (masks : Array Nat) (p u : Nat) : Bool :=
  (masks[p]?.getD 0).testBit u

private theorem cachedOpposite_eq (banks : Nat → Bool) (label p u : Nat) (hp : p < 16) (hu : u < 32) :
    cachedOpposite (oppositeMasks banks (chosenFreeMask label)) p u = oppositeAtOn banks label p u := by
  simp only [cachedOpposite, oppositeMasks, Array.getElem?_ofFn, hp, dite_true, Option.getD_some]
  exact oppositeMask_bit banks (chosenFreeMask label) ⟨p, hp⟩ ⟨u, hu⟩

private theorem cachedDegree_eq (banks : Nat → Bool) (label p u : Nat) (hp : p < 16) (hu : u < 32) :
    neighborCount (cachedOpposite (oppositeMasks banks (chosenFreeMask label))) p u =
      chosenDegreeOn banks label p u := by
  unfold chosenDegreeOn neighborCount
  apply congrArg₂ Nat.add
  · apply List.countP_congr
    intro step hs
    have hstep : step < 32 := by simp [freeSteps] at hs; omega
    rw [cachedOpposite_eq banks label p _ hp (Nat.xor_lt_two_pow (n := 5) hu hstep)]
  · apply List.countP_congr
    intro step hs
    have hstep : step < 16 := by simp [transverseSteps] at hs; omega
    rw [cachedOpposite_eq banks label _ u (Nat.xor_lt_two_pow (n := 4) hp hstep) hu]

private def chosenCount (banks : Nat → Bool) (mask : Nat) : Nat :=
  (List.range 512).countP (fun x => chosenWithMask banks mask (x / 32) (x % 32))

private def lowBits (i : Fin 5) : Nat :=
  ([0x55555555, 0x33333333, 0x0f0f0f0f, 0x00ff00ff, 0x0000ffff] : List Nat).getD i.val 0

private def flipWordMask (i : Fin 5) (mask : Nat) : Nat :=
  let step := 2 ^ i.val
  ((mask >>> step) &&& lowBits i) ||| ((mask &&& lowBits i) <<< step)

private theorem flipWordMask_bit (i : Fin 5) (u : Fin 32) (mask : Nat) :
    (flipWordMask i mask).testBit u.val = mask.testBit (u.val ^^^ (2 ^ i.val)) := by
  have hcases : ∀ (i : Fin 5) (u : Fin 32),
      (lowBits i).testBit u.val = true →
        2 ^ i.val + u.val = u.val ^^^ (2 ^ i.val) ∧
          (u.val < 2 ^ i.val ∨ (lowBits i).testBit (u.val - 2 ^ i.val) = false) := by
    decide +kernel
  have hcases' : ∀ (i : Fin 5) (u : Fin 32),
      (lowBits i).testBit u.val = false →
        2 ^ i.val ≤ u.val ∧ (lowBits i).testBit (u.val - 2 ^ i.val) = true ∧
          u.val - 2 ^ i.val = u.val ^^^ (2 ^ i.val) := by
    decide +kernel
  simp only [flipWordMask, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  cases hu : (lowBits i).testBit u.val
  · obtain ⟨hge, hlow, hval⟩ := hcases' i u hu
    simp [hge, hval, hval ▸ hlow]
  · obtain ⟨hval, hlt | hlow⟩ := hcases i u hu
    · simp [hval, Nat.not_le_of_lt hlt]
    · simp [hval, hlow]

private def unionMasks (masks : List Nat) : Nat := masks.foldl (· ||| ·) 0

private theorem unionMasks_bit (masks : List Nat) (u : Nat) :
    (unionMasks masks).testBit u = masks.any (fun m => m.testBit u) := by
  have h (ms : List Nat) (base : Nat) :
      (ms.foldl (· ||| ·) base).testBit u = (base.testBit u || ms.any (fun m => m.testBit u)) := by
    induction ms generalizing base with
    | nil => simp
    | cons m ms ih => simp [List.foldl_cons, ih, Nat.testBit_or, Bool.or_assoc]
  simpa [unionMasks] using h masks 0

private def freeAxes : List (Fin 5) := List.finRange 5
private def freePairs : List (Fin 5 × Fin 5) :=
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]

private def freeContactMask (mask : Nat) : Nat :=
  unionMasks (freeAxes.map (fun i => flipWordMask i mask))

private def twoFreeMask (mask : Nat) : Nat :=
  unionMasks (freePairs.map (fun p => flipWordMask p.1 (flipWordMask p.2 mask)))

private theorem freeContactMask_bit (mask : Nat) (u : Fin 32) :
    (freeContactMask mask).testBit u.val =
      freeSteps.any (fun step => mask.testBit (u.val ^^^ step)) := by
  rw [freeContactMask, unionMasks_bit,
    ← show freeAxes.map (fun i => 2 ^ i.val) = freeSteps from rfl]
  simp only [List.any_map]
  exact List.any_congr rfl (fun i => flipWordMask_bit i u mask)

private theorem twoFreeMask_bit (mask : Nat) (u : Fin 32) :
    (twoFreeMask mask).testBit u.val =
      freePairSteps.any (fun step => mask.testBit (u.val ^^^ step)) := by
  rw [twoFreeMask, unionMasks_bit, ← show freePairs.map (fun p => 2 ^ p.1.val ^^^ 2 ^ p.2.val) =
      freePairSteps from rfl]
  simp only [List.any_map]
  apply List.any_congr rfl
  intro p
  dsimp only [Function.comp_apply]
  rw [flipWordMask_bit p.1 u]
  let v : Fin 32 := ⟨u.val ^^^ (2 ^ p.1.val), Nat.xor_lt_two_pow u.isLt (by
    have h := p.1.isLt
    exact Nat.pow_lt_pow_right (by decide) h)⟩
  change (flipWordMask p.2 mask).testBit v.val = _
  rw [flipWordMask_bit p.2 v]
  simp [v, Nat.xor_assoc]

private def wordParityMask (p : Nat) : Nat :=
  if oddBits 4 p then 0x96696996 else 0x69969669

private theorem wordParityMask_bit (p : Fin 16) (u : Fin 32) :
    (wordParityMask p.val).testBit u.val = chosenParity p.val u.val := by
  revert p u
  decide +kernel

private def bankCapacityMask (banks : Nat → Bool) (mask pairs fixed : Nat) (masks : Array Nat)
    (p : Nat) : Nat :=
  let freeBlocked := freeContactMask (masks[p]?.getD 0)
  let crossBlocked := unionMasks (transverseSteps.map fun step => masks[p ^^^ step]?.getD 0)
  let inBank := if banks p then mask ||| pairs else 0
  let crossContact := if transverseSteps.any (fun step => banks (p ^^^ step)) then fixed else 0
  wordParityMask p &&& ((2^32 - 1) ^^^ (freeBlocked ||| crossBlocked ||| inBank ||| crossContact))

private theorem bankCapacityMask_bit (banks : Nat → Bool) (mask : Nat) (masks : Array Nat)
    (p : Fin 16) (u : Fin 32) :
    (bankCapacityMask banks mask (twoFreeMask mask) (flipWordMask 0 mask) masks p.val).testBit u.val =
      allowedWithDegree (chosenWithMask banks mask)
        (neighborCount (cachedOpposite masks) p.val u.val) p.val u.val := by
  rw [bankCapacityMask]
  have hfull : ∀ u : Fin 32, (2^32 - 1 : Nat).testBit u.val = true := by decide +kernel
  have hxor : ∀ (p : Fin 16) (u : Fin 32) (s : Fin 16), s.val ∈ transverseSteps →
      chosenParity (p.val ^^^ s.val) (u.val ^^^ 1) = chosenParity p.val u.val := by
    decide +kernel
  have hpair : ∀ (p : Fin 16) (u t : Fin 32), t.val ∈ freePairSteps →
      chosenParity p.val (u.val ^^^ t.val) = chosenParity p.val u.val := by decide +kernel
  simp only [Nat.testBit_and, wordParityMask_bit, Nat.testBit_xor, hfull, Bool.true_bne,
    Nat.testBit_or, allowedWithDegree]
  cases hp : chosenParity p.val u.val
  · simp
  · have hfree := freeContactMask_bit (masks[p.val]?.getD 0) u
    have hcross :
        (unionMasks (transverseSteps.map fun step => masks[p.val ^^^ step]?.getD 0)).testBit u.val =
        transverseSteps.any (fun s => cachedOpposite masks (p.val ^^^ s) u.val) := by
      simp only [unionMasks_bit, cachedOpposite, List.any_map]
      rfl
    have hdegree : (neighborCount (cachedOpposite masks) p.val u.val == 0) =
        !(freeSteps.any (fun t => cachedOpposite masks p.val (u.val ^^^ t)) ||
          transverseSteps.any (fun t => cachedOpposite masks (p.val ^^^ t) u.val)) := by
      apply Bool.eq_iff_iff.mpr
      simp [neighborCount, Nat.add_eq_zero_iff, List.countP_eq_zero, List.any_eq_false]
    have hpair' : freePairSteps.any (fun t => chosenWithMask banks mask p.val (u.val ^^^ t)) =
        (banks p.val && (twoFreeMask mask).testBit u.val) := by
      rw [twoFreeMask_bit]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true_iff]
      constructor
      · rintro ⟨t, ht, hc⟩
        have hlt : t < 32 := by simp [freePairSteps] at ht; omega
        have hpar := hpair p u ⟨t, hlt⟩ ht
        simp only [chosenWithMask, Bool.and_eq_true_iff, hpar, hp] at hc
        exact ⟨hc.1.1, t, ht, hc.2⟩
      · rintro ⟨hi, t, ht, hc⟩
        have hlt : t < 32 := by simp [freePairSteps] at ht; omega
        exact ⟨t, ht, by simp [chosenWithMask, hi, hpair p u ⟨t, hlt⟩ ht, hp, hc]⟩
    have htouch : transverseSteps.any (fun s => chosenWithMask banks mask (p.val ^^^ s) (u.val ^^^ 1)) =
        ((transverseSteps.any (fun s => banks (p.val ^^^ s))) &&
          (flipWordMask 0 mask).testBit u.val) := by
      rw [flipWordMask_bit, show (2 ^ (0 : Fin 5).val : Nat) = 1 from rfl]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true_iff]
      constructor
      · rintro ⟨s, hs, hc⟩
        have hlt : s < 16 := by simp [transverseSteps] at hs; omega
        simp only [chosenWithMask, Bool.and_eq_true_iff, hxor p u ⟨s, hlt⟩ hs, hp] at hc
        exact ⟨⟨s, hs, hc.1.1⟩, hc.2⟩
      · rintro ⟨⟨s, hs, hi⟩, hc⟩
        have hlt : s < 16 := by simp [transverseSteps] at hs; omega
        exact ⟨s, hs, by simp [chosenWithMask, hi, hxor p u ⟨s, hlt⟩ hs, hp, hc]⟩
    rw [hfree, hcross, hdegree, hpair', htouch]
    change (_ : Bool) = _
    cases hi : banks p.val <;>
      cases ht : transverseSteps.any (fun s => banks (p.val ^^^ s)) <;>
      simp [hp, hi, chosenWithMask, cachedOpposite, Bool.not_or, Bool.and_assoc,
        Bool.and_left_comm, Bool.and_comm]

private def packedAllowedMasks (banks : Nat → Bool) (mask : Nat) (masks : Array Nat) : Array Nat :=
  let pairs := twoFreeMask mask
  let fixed := flipWordMask 0 mask
  Array.ofFn fun p : Fin 16 => bankCapacityMask banks mask pairs fixed masks p.val

private def cachedCapacity (banks : Nat → Bool) (mask : Nat) (masks : Array Nat) : Nat :=
  let allowed := packedAllowedMasks banks mask masks
  chosenCount banks mask + (List.range 512).countP
    (fun x => (allowed[x / 32]?.getD 0).testBit (x % 32))

private theorem cachedCapacity_eq (banks : Nat → Bool) (label : Nat) :
    cachedCapacity banks (chosenFreeMask label) (oppositeMasks banks (chosenFreeMask label)) =
      chosenCount banks (chosenFreeMask label) + (List.range 512).countP (fun x =>
        allowedAtOn banks label (x / 32) (x % 32)) := by
  unfold cachedCapacity
  apply congrArg (chosenCount banks (chosenFreeMask label) + ·)
  apply List.countP_congr
  intro x hx
  have h := List.mem_range.mp hx
  have hp : x / 32 < 16 := by omega
  have hu : x % 32 < 32 := Nat.mod_lt x (by decide)
  simp only [packedAllowedMasks, Array.getElem?_ofFn, hp, dite_true, Option.getD_some]
  rw [bankCapacityMask_bit banks _ _ ⟨x / 32, hp⟩ ⟨x % 32, hu⟩]
  rw [cachedDegree_eq banks label _ _ hp hu]
  rfl

-- A vertex certificate for each rejected label, or 512 if the label passes.
private def firstDegreeFailure (a : Fin 7) (label : Nat) : Nat :=
  let witnesses : List Nat :=
    if a.val = 0 then
      [512, 15, 15, 23, 15, 15, 23, 15, 15, 27, 15, 15, 23, 15, 15, 23,
      15, 15, 27, 15, 15, 23, 15, 15, 23, 15, 15, 29, 15, 15, 23, 15,
      15, 23, 15, 15, 27, 15, 15, 23, 512, 58, 23, 60, 512, 27, 15, 15,
      23, 46, 15, 23, 512, 54, 29, 15, 15, 23, 15, 15, 23, 15, 15, 27,
      15, 15, 23, 54, 512, 23, 15, 46, 27, 15, 15, 23, 512, 60, 23, 58,
      512, 30, 15, 15, 23, 15, 15, 23, 15, 15, 27, 15, 15, 23, 53, 512,
      23, 15, 45, 27, 15, 15, 23, 512, 60, 23, 57, 512, 29, 15, 15, 23,
      512, 58, 23, 57, 512, 27, 53, 512, 512, 23, 27, 45, 29, 15, 27, 512,
      54, 46, 15, 30, 512, 27, 23, 29, 15, 15, 23, 51, 512, 23, 15, 43,
      27, 15, 39, 39, 23, 15, 23, 63, 15, 27, 51, 512, 512, 23, 29, 43,
      27, 15, 30, 15, 15, 23, 15, 15, 23, 15, 15, 27, 15, 15, 23, 512,
      57, 23, 60, 512, 27, 15, 15, 23, 45, 15, 23, 512, 53, 29, 15, 15,
      23, 43, 15, 23, 512, 51, 27, 512, 51, 43, 15, 27, 512, 29, 23, 27,
      39, 15, 23, 15, 63, 39, 15, 23, 29, 15, 15, 23, 512, 57, 23, 58,
      512, 27, 54, 512, 512, 23, 27, 46, 30, 15, 27, 512, 53, 45, 15, 29,
      512, 27, 23]
    else
      [512, 15, 15, 23, 39, 63, 23, 63, 39, 27, 63, 43, 51, 39, 43, 63,
      512, 39, 27, 43, 63, 63, 39, 512, 51, 43, 39, 29, 45, 63, 63, 39,
      512, 53, 45, 39, 57, 45, 43, 43, 39, 27, 45, 29, 39, 63, 39, 512,
      512, 15, 63, 39, 43, 23, 29, 63, 45, 53, 39, 45, 63, 512, 39, 63,
      512, 39, 39, 23, 43, 512, 63, 15, 57, 43, 45, 45, 39, 29, 43, 27,
      39, 30, 63, 46, 54, 39, 46, 63, 512, 39, 63, 512, 39, 39, 23, 43,
      512, 63, 15, 58, 43, 46, 46, 39, 30, 43, 27, 39, 60, 45, 46, 46,
      39, 30, 45, 29, 39, 45, 29, 39, 39, 23, 27, 29, 29, 15, 46, 39,
      30, 30, 15, 30, 39, 27, 23, 63, 512, 39, 39, 23, 43, 512, 63, 15,
      512, 63, 15, 23, 23, 15, 63, 15, 15, 43, 27, 39, 39, 23, 29, 27,
      27, 15, 30, 46, 63, 63, 39, 512, 54, 46, 39, 58, 46, 43, 43, 39,
      27, 46, 30, 39, 63, 39, 512, 512, 15, 63, 39, 43, 23, 63, 39, 512,
      512, 15, 63, 39, 43, 23, 43, 39, 27, 27, 15, 27, 39, 29, 23, 512,
      15, 63, 63, 15, 15, 23, 15, 23, 60, 46, 45, 45, 39, 29, 46, 30,
      39, 46, 30, 39, 39, 23, 27, 30, 30, 15, 45, 39, 29, 29, 15, 29,
      39, 27, 23]
  witnesses.getD label 512

private def pointDegree (a : Fin 7) (mask p u : Nat) : Nat :=
  neighborCount (fun q v => !chosenParity q v &&
    (neighborCount (chosenWithMask (inSeven a) mask) q v % 2 == 1)) p u

private def check (a : Fin 7) (label : Nat) : Bool :=
  if label = 0 then true else
    let mask := chosenFreeMask label
    let x := firstDegreeFailure a label
    if x < 512 then
      chosenWithMask (inSeven a) mask (x / 32) (x % 32) &&
        (pointDegree a mask (x / 32) (x % 32) != 3)
    else decide (cachedCapacity (inSeven a) mask (oppositeMasks (inSeven a) mask) ≤ 125)

private def checkBatch (start : Nat) : Bool :=
  (List.range' start 27).all (fun label => check 0 label && check 1 label)

set_option maxRecDepth 4096

set_option maxHeartbeats 8000000 in
-- Verify a block using one local degree witness for each rejected label.
private theorem batch0 : checkBatch 0 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Verify a block using one local degree witness for each rejected label.
private theorem batch1 : checkBatch 27 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Verify a block using one local degree witness for each rejected label.
private theorem batch2 : checkBatch 54 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Verify a block using one local degree witness for each rejected label.
private theorem batch3 : checkBatch 81 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Verify a block using one local degree witness for each rejected label.
private theorem batch4 : checkBatch 108 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Verify a block using one local degree witness for each rejected label.
private theorem batch5 : checkBatch 135 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Verify a block using one local degree witness for each rejected label.
private theorem batch6 : checkBatch 162 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Verify a block using one local degree witness for each rejected label.
private theorem batch7 : checkBatch 189 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Verify a block using one local degree witness for each rejected label.
private theorem batch8 : checkBatch 216 = true := by decide +kernel

private theorem checked (label : Label) : check 0 label.val = true ∧ check 1 label.val = true := by
  have hbatch (i : Nat) (hi : i < 9) : checkBatch (27 * i) = true := by
    interval_cases i
    · exact batch0
    · exact batch1
    · exact batch2
    · exact batch3
    · exact batch4
    · exact batch5
    · exact batch6
    · exact batch7
    · exact batch8
  have hlt := label.isLt
  have hi : label.val / 27 < 9 := by omega
  have hm : label.val ∈ List.range' (27 * (label.val / 27)) 27 := by
    rw [List.mem_range'_1]
    omega
  exact Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (hbatch (label.val / 27) hi) label.val hm)

private def baseAnchor (a : Fin 7) : Fin 7 :=
  if oddBits 4 (anchorWord a) then 1 else 0

private def bankMove (a : Fin 7) (p : Nat) : Nat :=
  p ^^^ (anchorWord a ^^^ anchorWord (baseAnchor a))

private theorem bankMove_lt (a : Fin 7) {p : Nat} (hp : p < 16) : bankMove a p < 16 := by
  have hd : ∀ a : Fin 7, anchorWord a ^^^ anchorWord (baseAnchor a) < 16 := by decide +kernel
  exact Nat.xor_lt_two_pow (n := 4) hp (hd a)

private theorem bankMove_inv (a : Fin 7) (p : Nat) : bankMove a (bankMove a p) = p := by
  simp [bankMove, Nat.xor_assoc]

private theorem bankMove_step (a : Fin 7) (p step : Nat) :
    bankMove a p ^^^ step = bankMove a (p ^^^ step) := by
  simp only [bankMove]
  ac_rfl

private theorem bankMove_odd (a : Fin 7) (p : Fin 16) :
    oddBits 4 (bankMove a p.val) = oddBits 4 p.val := by
  revert a p
  decide +kernel

private theorem bankMove_chosenParity (a : Fin 7) {p : Nat} (hp : p < 16) (u : Nat) :
    chosenParity (bankMove a p) u = chosenParity p u := by
  simp only [chosenParity, bankMove_odd a ⟨p, hp⟩]

private theorem bankMove_chosen (a : Fin 7) (label : Nat) {p : Nat} (hp : p < 16) (u : Nat) :
    chosenAt (baseAnchor a) label (bankMove a p) u = chosenAt a label p u := by
  have hi : inSeven (baseAnchor a) (bankMove a p) = inSeven a p := by
    unfold inSeven bankMove
    simp [Nat.xor_assoc]
  simp only [chosenAt, chosenAtOn, hi, bankMove_chosenParity a hp]

private theorem bankMove_neighbors (a : Fin 7) {f g : Nat → Nat → Bool}
    (hf : ∀ p < 16, ∀ u, f (bankMove a p) u = g p u) {p : Nat} (hp : p < 16) (u : Nat) :
    neighborCount f (bankMove a p) u = neighborCount g p u := by
  unfold neighborCount
  apply congrArg₂ Nat.add
  · apply List.countP_congr
    intro s _
    rw [hf p hp]
  · apply List.countP_congr
    intro s hs
    have hlt : s < 16 := by simp [transverseSteps] at hs; omega
    rw [bankMove_step, hf _ (Nat.xor_lt_two_pow (n := 4) hp hlt)]

private theorem bankMove_opposite (a : Fin 7) (label : Nat) {p : Nat} (hp : p < 16) (u : Nat) :
    oppositeAt (baseAnchor a) label (bankMove a p) u = oppositeAt a label p u := by
  change (!chosenParity (bankMove a p) u &&
      (neighborCount (chosenAt (baseAnchor a) label) (bankMove a p) u % 2 == 1)) =
    (!chosenParity p u && (neighborCount (chosenAt a label) p u % 2 == 1))
  rw [bankMove_chosenParity a hp,
    bankMove_neighbors a (fun _ hs => bankMove_chosen a label hs) hp]

private theorem bankMove_degree (a : Fin 7) (label : Nat) {p : Nat} (hp : p < 16) (u : Nat) :
    chosenDegree (baseAnchor a) label (bankMove a p) u = chosenDegree a label p u :=
  bankMove_neighbors a (fun _ hs => bankMove_opposite a label hs) hp u

private theorem bankMove_allowed (a : Fin 7) (label : Nat) {p : Nat} (hp : p < 16) (u : Nat) :
    allowedAt (baseAnchor a) label (bankMove a p) u = allowedAt a label p u := by
  unfold allowedAt allowedAtOn allowedWithDegree
  change (chosenParity (bankMove a p) u && !chosenAt (baseAnchor a) label (bankMove a p) u &&
    (chosenDegree (baseAnchor a) label (bankMove a p) u == 0) &&
    !(freePairSteps.any (fun s => chosenAt (baseAnchor a) label (bankMove a p) (u ^^^ s))) &&
    !(transverseSteps.any (fun s => chosenAt (baseAnchor a) label (bankMove a p ^^^ s) (u ^^^ 1)))) =
    (chosenParity p u && !chosenAt a label p u && (chosenDegree a label p u == 0) &&
    !(freePairSteps.any (fun s => chosenAt a label p (u ^^^ s))) &&
    !(transverseSteps.any (fun s => chosenAt a label (p ^^^ s) (u ^^^ 1))))
  rw [bankMove_chosenParity a hp, bankMove_chosen a label hp, bankMove_degree a label hp]
  have hf : freePairSteps.any (fun s => chosenAt (baseAnchor a) label (bankMove a p) (u ^^^ s)) =
      freePairSteps.any (fun s => chosenAt a label p (u ^^^ s)) := by
    simp only [bankMove_chosen a label hp]
  have hg : transverseSteps.any
      (fun s => chosenAt (baseAnchor a) label (bankMove a p ^^^ s) (u ^^^ 1)) =
      transverseSteps.any (fun s => chosenAt a label (p ^^^ s) (u ^^^ 1)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    apply exists_congr
    intro s
    apply and_congr_right
    intro hs
    have hlt : s < 16 := by simp [transverseSteps] at hs; omega
    rw [bankMove_step, bankMove_chosen a label (Nat.xor_lt_two_pow (n := 4) hp hlt)]
  rw [hf, hg]

private def packedMove (a : Fin 7) (x : Nat) : Nat :=
  32 * bankMove a (x / 32) + x % 32

private theorem packedMove_coords (a : Fin 7) (x : Nat) :
    packedMove a x / 32 = bankMove a (x / 32) ∧ packedMove a x % 32 = x % 32 := by
  unfold packedMove
  have h := Nat.mod_lt x (by decide : 0 < 32)
  omega

private theorem packedMove_range (a : Fin 7) {x : Nat} (hx : x < 512) : packedMove a x < 512 := by
  have h := bankMove_lt a (show x / 32 < 16 by omega)
  have hu := Nat.mod_lt x (by decide : 0 < 32)
  unfold packedMove
  omega

private theorem packedMove_inv (a : Fin 7) (x : Nat) : packedMove a (packedMove a x) = x := by
  change 32 * bankMove a (packedMove a x / 32) + packedMove a x % 32 = x
  rw [(packedMove_coords a x).1, (packedMove_coords a x).2, bankMove_inv]
  omega

private theorem packedMove_perm (a : Fin 7) :
    List.Perm ((List.range 512).map (packedMove a)) (List.range 512) := by
  have hi : Function.Injective (packedMove a) :=
    (show Function.Involutive (packedMove a) from packedMove_inv a).injective
  have hn : ((List.range 512).map (packedMove a)).Nodup :=
    List.Pairwise.map (packedMove a) (fun _ _ h h' => h (hi h')) List.nodup_range
  apply (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr
  intro x
  constructor
  · rintro hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (packedMove_range a (List.mem_range.mp hy))
  · intro hx
    exact List.mem_map.mpr
      ⟨_, List.mem_range.mpr (packedMove_range a (List.mem_range.mp hx)), packedMove_inv a x⟩

private theorem count_rebase (a : Fin 7) (f g : Nat → Nat → Bool)
    (hf : ∀ p < 16, ∀ u, f (bankMove a p) u = g p u) :
    (List.range 512).countP (fun x => f (x / 32) (x % 32)) =
      (List.range 512).countP (fun x => g (x / 32) (x % 32)) := by
  rw [← (packedMove_perm a).countP_eq (fun x => f (x / 32) (x % 32)), List.countP_map]
  apply List.countP_congr
  intro x hx
  have h := List.mem_range.mp hx
  simp only [Function.comp_apply, (packedMove_coords a x).1, (packedMove_coords a x).2,
    hf _ (show x / 32 < 16 by omega)]

/-- For every nonzero label cubic on its chosen side, the joint chosen capacity
with all second-color banks available is at most 125. -/
theorem capacity_le_125 (a : Fin 7) (label : Label) (hne : label.val ≠ 0)
    (hdeg : ∀ (p : Fin 16) (u : Fin 32),
      chosenAt a label.val p.val u.val = true → chosenDegree a label.val p.val u.val = 3) :
    (List.range 512).countP (fun x => chosenAt a label.val (x / 32) (x % 32)) +
      (List.range 512).countP (fun x => allowedAt a label.val (x / 32) (x % 32)) ≤ 125 := by
  let a₀ := baseAnchor a
  have hdeg₀ (p : Fin 16) (u : Fin 32)
      (hc : chosenAt a₀ label.val p.val u.val = true) :
      chosenDegree a₀ label.val p.val u.val = 3 := by
    let q : Fin 16 := ⟨bankMove a p.val, bankMove_lt a p.isLt⟩
    have hq : bankMove a q.val = p.val := bankMove_inv a p.val
    have he := bankMove_chosen a label.val q.isLt u.val
    rw [hq] at he
    have hh := bankMove_degree a label.val q.isLt u.val
    rw [hq, hdeg q u (he.symm ▸ hc)] at hh
    exact hh
  have h : check a₀ label.val = true := by
    cases hw : oddBits 4 (anchorWord a) with
    | false => simpa [a₀, baseAnchor, hw] using (checked label).1
    | true => simpa [a₀, baseAnchor, hw] using (checked label).2
  let x := firstDegreeFailure a₀ label.val
  by_cases hx : x < 512
  · have h' : chosenAt a₀ label.val (x / 32) (x % 32) = true ∧
        chosenDegree a₀ label.val (x / 32) (x % 32) ≠ 3 := by
      simpa [check, hne, x, hx, chosenAt, chosenWithMask, pointDegree, chosenDegree, chosenDegreeOn,
        oppositeAt, oppositeAtOn, chosenAtOn, neighborCount] using h
    let p : Fin 16 := ⟨x / 32, by omega⟩
    let u : Fin 32 := ⟨x % 32, by omega⟩
    exact (h'.2 (hdeg₀ p u h'.1)).elim
  have hcap : cachedCapacity (inSeven a₀) (chosenFreeMask label.val)
      (oppositeMasks (inSeven a₀) (chosenFreeMask label.val)) ≤ 125 := by
    simpa only [check, hne, ite_false, show ¬ firstDegreeFailure a₀ label.val < 512 from hx,
      decide_eq_true_eq] using h
  rw [cachedCapacity_eq] at hcap
  change (List.range 512).countP (fun x => chosenAt a₀ label.val (x / 32) (x % 32)) +
    (List.range 512).countP (fun x => allowedAt a₀ label.val (x / 32) (x % 32)) ≤ 125 at hcap
  rw [count_rebase a _ _ (fun _ hp => bankMove_chosen a label.val hp),
    count_rebase a _ _ (fun _ hp => bankMove_allowed a label.val hp)] at hcap
  exact hcap

#print axioms capacity_le_125

end Q9SevenShellCapacity
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement

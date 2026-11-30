/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureOrbitChecks
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Verify transverse orbit witnesses and the exterior modular row obstructions. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureOrbitData
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureExclusion

/-! Orbit and signed exterior-row cover for normalized fourteen-pure layouts. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitCover

open Finset Q9FourteenPureOrbitData
open scoped BigOperators
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9IsotropicHuang (flipSign)
open Q9FifteenPureOrbitCover (ExteriorCondition)
open Q9ModThreeRowCovariance (RowSupported rowSupported_map_iff not_rowSupported_of_row_certificate)
open private actionAt axesAt actionAt_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private decode supportCode decode_supportCode supportCode_lt bitIndices_supportCode from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureOrbitCover
open private noSingleton bit_noSingleton from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FifteenPureOrbitCover
open private liftMaskAction liftMaskAction_flip transport_support from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureExclusion

/-- Sectors are ordered by distance 1 to 4, then by number of mixed banks 0 to 2. -/
abbrev Sector := Fin 12

def distance (s : Sector) : Nat := s.val / 3 + 1

def exceptionalMask (s : Sector) : Mask := Fin.ofNat 16 (2 ^ distance s - 1)

private def exceptionalCode (s : Sector) : Nat := 1 + 2 ^ (exceptionalMask s).val

private def pureCode (s : Sector) : Nat := 65535 ^^^ exceptionalCode s

private def mixedCode (s : Sector) : Nat :=
  match s.val % 3 with
  | 0 => 0
  | 1 => 2 ^ (exceptionalMask s).val
  | _ => exceptionalCode s

/-- Fourteen banks are pure. The exceptional masks are zero and `2^distance - 1`. -/
def pure (s : Sector) : Finset Mask := decode (pureCode s)

/-- In the one-mixed sector the nonzero exceptional mask is mixed. -/
def mixed (s : Sector) : Finset Mask := decode (mixedCode s)

theorem pure_eq (s : Sector) : pure s = univ \ {0, exceptionalMask s} := by
  fin_cases s <;> decide

theorem mixed_eq (s : Sector) :
    mixed s = (match s.val % 3 with
      | 0 => ∅
      | 1 => {exceptionalMask s}
      | _ => {0, exceptionalMask s}) := by
  fin_cases s <;> decide

def redSupport (s : Sector) (red : Finset Mask) : Finset Mask := red ∪ mixed s

def blueSupport (s : Sector) (red : Finset Mask) : Finset Mask := (pure s \ red) ∪ mixed s

abbrev Case := Fin 39

/-- The sector and pure red banks of upstream case `k + 1`. -/
def namedCase (k : Case) : Sector × Finset Mask :=
  let (s, code) := namedCases[k.val]?.getD (0, 0)
  (s, decode code)

def orientedRed (s : Sector) (red : Finset Mask) (swap : Bool) : Finset Mask :=
  if swap then blueSupport s red else redSupport s red

def orientedBlue (s : Sector) (red : Finset Mask) (swap : Bool) : Finset Mask :=
  if swap then redSupport s red else blueSupport s red

/-- Both chosen supports are the images of the named case under one transverse cube relabeling
preserving the exceptional and mixed banks, with optional exchange of the colours. -/
def NamedOrbit (s : Sector) (R B : Finset Mask) : Prop :=
  ∃ (k : Case) (E : Mask ≃ Mask) (π : Equiv.Perm (Fin 4)) (swap : Bool),
    (namedCase k).1 = s ∧
    (∀ p i, E (maskFlip p i) = maskFlip (E p) (π i)) ∧
    (pure s).map E.toEmbedding = pure s ∧
    (mixed s).map E.toEmbedding = mixed s ∧
    R = (orientedRed s (namedCase k).2 swap).map E.toEmbedding ∧
    B = (orientedBlue s (namedCase k).2 swap).map E.toEmbedding

private def refRed (r : Reference) : Finset Mask :=
  match r with
  | .named k => (namedCase k).2
  | .modular code _ => decode code

private def obstructionSupport (s : Sector) (red : Finset Mask) (c : Obstruction) :
    Finset Mask :=
  if c.blueSide then blueSupport s red else redSupport s red

private def obstructionRows (c : Obstruction) : Finset Mask := (c.rows.map Prod.fst).toFinset

private def obstructionWeight (c : Obstruction) (p : Mask) : ZMod 3 :=
  (c.rows.lookup p).getD 0

private def ObstructionValid (s : Sector) (red : Finset Mask) (c : Obstruction) : Prop :=
  c.target ∈ obstructionSupport s red c ∧ Disjoint (obstructionRows c) (obstructionSupport s red c) ∧
  ∀ r ∈ obstructionSupport s red c,
    (∑ p ∈ obstructionRows c, ∑ i : Fin 4, if maskFlip p i = r then
      obstructionWeight c p * (flipSign i (cubeMask p) : ZMod 3) else 0) =
      if r = c.target then 1 else 0

private instance (s : Sector) (red : Finset Mask) (c : Obstruction) :
    Decidable (ObstructionValid s red c) := by unfold ObstructionValid; infer_instance

private theorem obstruction_excludes (s : Sector) (red : Finset Mask) (c : Obstruction)
    (hv : ObstructionValid s red c) : ¬ RowSupported ((obstructionSupport s red c).map cubeMask.toEmbedding) := by
  classical
  refine not_rowSupported_of_row_certificate
    (S := (obstructionSupport s red c).map cubeMask.toEmbedding) (T := (obstructionRows c).map cubeMask.toEmbedding)
    (q := cubeMask c.target) (mem_map.mpr ⟨_, hv.1, rfl⟩) ?_
    (fun p => obstructionWeight c (cubeMask.symm p)) ?_
  · rw [disjoint_left]
    intro r ht hs
    exact disjoint_left.mp hv.2.1 (mem_map_equiv.mp ht) (mem_map_equiv.mp hs)
  · intro r hmem
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hmem
    simpa [sum_map, ← decode_flip, Equiv.apply_eq_iff_eq] using hv.2.2 q hq

private def bitCount (z : Nat) : Nat :=
  Nat.binaryRec (motive := fun _ => Nat) 0 (fun b _ n => if b then n + 1 else n) z

private theorem bitCount_eq (z : Nat) : bitCount z = z.bitIndices.length := by
  induction z using Nat.binaryRec with
  | zero => simp [bitCount]
  | bit b n ih =>
    unfold bitCount
    rw [Nat.binaryRec_eq _ _ (.inl rfl)]
    change (if b then bitCount n + 1 else bitCount n) = (Nat.bit b n).bitIndices.length
    rw [ih]
    cases b <;> simp

private def admissible (s : Sector) (z : Nat) : Bool :=
  let count := bitCount z
  !z.testBit 0 && !z.testBit (exceptionalMask s).val &&
  (6 ≤ count + s.val % 3) && (count ≤ 7) &&
  noSingleton (z ||| mixedCode s) &&
  noSingleton ((z ^^^ pureCode s) ||| mixedCode s)

private theorem decode_or (x y : Nat) : decode (x ||| y) = decode x ∪ decode y := by
  ext p
  simp [decode]

private theorem decode_xor_sdiff {x y : Nat} (h : decode x ⊆ decode y) :
    decode (x ^^^ y) = decode y \ decode x := by
  ext p
  have hp : x.testBit p.val = true → y.testBit p.val = true := by
    simpa [decode] using @h p
  simp only [decode, mem_filter, mem_univ, true_and, mem_sdiff, Nat.testBit_xor]
  cases hx : x.testBit p.val <;> cases hy : y.testBit p.val <;> simp_all

private theorem admissible_of_supports (s : Sector) (red : Finset Mask)
    (hsub : red ⊆ pure s) (hlo : 6 ≤ (redSupport s red).card)
    (hhi : red.card ≤ 7) (hR : ExteriorCondition (redSupport s red))
    (hB : ExteriorCondition (blueSupport s red)) : admissible s (supportCode red) = true := by
  let z := supportCode red
  have hz : decode z = red := decode_supportCode red
  have hsub' : decode z ⊆ decode (pureCode s) := by simpa [hz, pure] using hsub
  have hbit (p : Mask) (hp : p ∈ ({0, exceptionalMask s} : Finset Mask)) :
      z.testBit p.val = false := by
    have hnot : p ∉ red := by
      intro hr
      have hh := hsub hr
      rw [pure_eq] at hh
      exact (mem_sdiff.mp hh).2 hp
    have hd : p ∉ decode z := by simpa only [hz] using hnot
    simpa [decode] using hd
  have hzero : z.testBit 0 = false := hbit 0 (by simp)
  have hexception := hbit (exceptionalMask s) (by simp)
  have hcard : z.bitIndices.length = red.card := by
    rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup, bitIndices_supportCode, card_map]
  have hmix : (mixed s).card = s.val % 3 := by fin_cases s <;> decide
  have hdis : Disjoint red (mixed s) :=
    disjoint_of_subset_left hsub (by fin_cases s <;> decide)
  have hlo' : 6 ≤ red.card + s.val % 3 := by
    simpa only [redSupport, card_union_of_disjoint hdis, hmix] using hlo
  have hred : noSingleton (z ||| mixedCode s) = true :=
    bit_noSingleton (by simpa [decode_or, hz, mixed, redSupport] using hR)
  have hblue : noSingleton ((z ^^^ pureCode s) ||| mixedCode s) = true :=
    bit_noSingleton (by
      rw [decode_or, decode_xor_sdiff hsub', hz]
      exact hB)
  change admissible s z = true
  simp [admissible, hzero, hexception, bitCount_eq, hcard, hlo', hhi, hred, hblue]

private def block (s : Sector) (high : Nat) : List Witness := (blocks s)[high]?.getD []

def coverBlock (s : Sector) (high : Nat) : Bool :=
  let codes := (block s high).map Witness.redCode
  (List.range 256).all fun low =>
    let z := 256 * high + low
    admissible s z == codes.contains z

def refCode (s : Sector) (r : Reference) : Bool :=
  match r with
  | .named k => (namedCase k).1 == s
  | .modular z certs => !certs.isEmpty && certs.all (fun c => decide (ObstructionValid s (decode z) c))

private def actionIndex (i : Fin 24) (shift : Mask) : Fin 384 :=
  Fin.ofNat 384 (16 * lexToLean[i.val]?.getD 0 + shift.val)

private def witnessCorrect (s : Sector) (w : Witness) (r : Reference) : Prop :=
  let E := actionAt (actionIndex w.permutation w.shift)
  let src := refRed r
  let red := decode w.redCode
  (pure s).map E.toEmbedding = pure s ∧
  (mixed s).map E.toEmbedding = mixed s ∧
  (orientedRed s src w.swap).map E.toEmbedding = redSupport s red ∧
  (orientedBlue s src w.swap).map E.toEmbedding = blueSupport s red

private instance (s : Sector) (w : Witness) (r : Reference) :
    Decidable (witnessCorrect s w r) := by unfold witnessCorrect; infer_instance

private def checkWitness (s : Sector) (w : Witness) : Bool :=
  match (references s)[w.reference]? with
  | none => false
  | some r => decide (witnessCorrect s w r)

def witnessBlock (s : Sector) (high : Nat) : Bool :=
  let ws := block s high
  decide (ws.map Witness.redCode).Nodup &&
    ws.all (fun w => w.redCode / 256 == high && checkWitness s w)

private theorem named_or_obstructed_of_witness (s : Sector) (w : Witness) (r : Reference)
    (hr : refCode s r = true) (hw : witnessCorrect s w r) :
    let red := decode w.redCode
    NamedOrbit s (redSupport s red) (blueSupport s red) ∨
      ¬ RowSupported ((redSupport s red).map cubeMask.toEmbedding) ∨
      ¬ RowSupported ((blueSupport s red).map cubeMask.toEmbedding) := by
  let E := actionAt (actionIndex w.permutation w.shift)
  let π := axesAt (actionIndex w.permutation w.shift)
  let red := decode w.redCode
  have hE : ∀ p i, E (maskFlip p i) = maskFlip (E p) (π i) := actionAt_flip (actionIndex w.permutation w.shift)
  have hinv (S : Finset Mask) (hS : RowSupported ((S.map E.toEmbedding).map cubeMask.toEmbedding)) :
      RowSupported (S.map cubeMask.toEmbedding) := by
    rw [← transport_support E S] at hS
    exact (rowSupported_map_iff (liftMaskAction E) π (liftMaskAction_flip E π hE) _).mp hS
  rcases hw with ⟨hpure, hmix, hR, hB⟩
  cases r with
  | named k =>
    exact Or.inl ⟨k, E, π, w.swap, beq_iff_eq.mp hr, hE, hpure, hmix, hR.symm, hB.symm⟩
  | modular code certs =>
    simp only [refCode, Bool.and_eq_true, Bool.not_eq_true'] at hr
    cases certs with
    | nil => simp at hr
    | cons c cs =>
      have hv := of_decide_eq_true (List.all_eq_true.mp hr.2 c (List.mem_cons_self))
      have hn := obstruction_excludes s (decode code) c hv
      change (orientedRed s (decode code) w.swap).map E.toEmbedding = redSupport s red at hR
      change (orientedBlue s (decode code) w.swap).map E.toEmbedding = blueSupport s red at hB
      cases hs : w.swap <;> cases hc : c.blueSide
      · right; left
        rw [← hR]
        exact fun h => hn (by simpa [orientedRed, obstructionSupport, hs, hc] using hinv _ h)
      · right; right
        rw [← hB]
        exact fun h => hn (by simpa [orientedBlue, obstructionSupport, hs, hc] using hinv _ h)
      · right; right
        rw [← hB]
        exact fun h => hn (by simpa [orientedBlue, obstructionSupport, hs, hc] using hinv _ h)
      · right; left
        rw [← hR]
        exact fun h => hn (by simpa [orientedRed, obstructionSupport, hs, hc] using hinv _ h)

theorem cover_of_checks (s : Sector)
    (hcover : ∀ h : Fin 256, coverBlock s h.val = true)
    (hwitness : ∀ h : Fin 256, witnessBlock s h.val = true)
    (hrefs : ((references s).toList.all (refCode s)) = true)
    (red : Finset Mask) (hsub : red ⊆ pure s)
    (hlo : 6 ≤ (redSupport s red).card) (hhi : red.card ≤ 7)
    (hR : ExteriorCondition (redSupport s red)) (hB : ExteriorCondition (blueSupport s red))
    (hmR : RowSupported ((redSupport s red).map cubeMask.toEmbedding))
    (hmB : RowSupported ((blueSupport s red).map cubeMask.toEmbedding)) :
    NamedOrbit s (redSupport s red) (blueSupport s red) := by
  let z := supportCode red
  let hi : Fin 256 := ⟨z / 256, by have := supportCode_lt red; omega⟩
  let lo := z % 256
  have hz : 256 * hi.val + lo = z := Nat.div_add_mod z 256
  have hlo' : lo ∈ List.range 256 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp (hcover hi) lo hlo'
  change (admissible s (256 * hi.val + lo) == ((block s hi.val).map Witness.redCode).contains
    (256 * hi.val + lo)) = true at h
  rw [hz, admissible_of_supports s red hsub hlo hhi hR hB] at h
  have hmem := List.contains_iff_mem.mp (beq_iff_eq.mp h).symm
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hmem
  have hblock := (Bool.and_eq_true_iff.mp (hwitness hi)).2
  have hv := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hblock w hw)).2
  unfold checkWitness at hv
  split at hv
  · contradiction
  · rename_i r hr
    have hr_mem : r ∈ (references s).toList := by
      rw [← Array.getElem?_toList] at hr
      exact List.mem_of_getElem? hr
    have hrc := List.all_eq_true.mp hrefs r hr_mem
    have hex := named_or_obstructed_of_witness s w r hrc (of_decide_eq_true hv)
    change w.redCode = supportCode red at he
    simp only [he, decode_supportCode] at hex
    exact hex.elim id (fun h => h.elim (fun hn => (hn hmR).elim) (fun hn => (hn hmB).elim))


/-- Python uses the lexicographic order of permutations of `0,1,2,3`. -/
theorem lex_axis_correspondence (i : Fin 24) (j : Fin 4) :
    (axesAt (actionIndex i 0) j).val =
      (lexAxes[i.val]?.getD [])[j.val]?.getD 0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The corresponding linear action sends each occupied source bit to Python's target bit. -/
theorem lex_mask_correspondence (i : Fin 24) (p : Mask) :
    (actionAt (actionIndex i 0) p).val =
      ((List.finRange 4).map fun j =>
        if p.val.testBit j.val then 2 ^ (lexAxes[i.val]?.getD [])[j.val]?.getD 0 else 0).sum := by
  fin_cases i <;> fin_cases p <;> decide +kernel

def slice (test : Sector → Nat → Bool) (s : Sector) (g : Fin 16) : Bool :=
  (List.range 16).all fun i => test s (16 * g.val + i)

theorem block_of_slices (test : Sector → Nat → Bool) (s : Sector)
    (h : ∀ g : Fin 16, slice test s g = true) (hi : Fin 256) : test s hi.val = true := by
  let g : Fin 16 := ⟨hi.val / 16, by have := hi.isLt; omega⟩
  let i := hi.val % 16
  have hm : i ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have ht := List.all_eq_true.mp (h g) i hm
  change test s (16 * g.val + i) = true at ht
  rw [show 16 * g.val + i = hi.val from Nat.div_add_mod _ _] at ht
  exact ht

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitCover

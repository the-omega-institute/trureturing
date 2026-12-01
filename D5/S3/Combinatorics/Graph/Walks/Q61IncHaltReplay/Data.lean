/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Data
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Data
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Decode packed quadratic frontier pairs and compose checked intervals. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltLossCertificate
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth00
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth01
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth02
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth03
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth04
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth05
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth06
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth07
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth08
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth09
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth10
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth11
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth12
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth13
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth14
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth15
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth16
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Depth17

/-! Exact coefficients and hint indices from the original bounded replay.
Words store consecutive 10-bit digits in little-endian order. One word
stores a pair's 12 signed coefficients with bias 512. Hint words store
32 codes each, with zero for a cutoff or an ignored hint and
`j + 1` for dominator index `j` in the destination bucket. -/

namespace Q61IncHaltLossCertificate
open Q61IncHaltPeriods

set_option linter.constructorNameAsVariable false


private def digit (word i : Nat) : Nat :=
  (word / (1024 ^ i)) % 1024

private def decodePair (word : Nat) : Pair :=
  let coefficient (i : Nat) : Int := (digit word i : Int) - 512
  let q (i : Nat) : Quad := ⟨coefficient i, coefficient (i + 1)⟩
  ⟨⟨q 0, q 2, q 4⟩, ⟨q 6, q 8, q 10⟩⟩

private def labelOffset : Operation → Nat
  | .advanceX => 0
  | .advanceY => 6
  | .prelude => 12
  | .clearX => 0
  | .afterX => 6
  | .clearY => 0
  | .seed => 6
  | .seedLoop => 0
  | .startMachine => 8
  | .incEntry => 0
  | .incBulk => 0
  | .incFirstExit => 4
  | .incTransfer => 0
  | .incSecondExit => 4
  | .halt => 0
  | .cleanup => 0
  | .close => 8

private def labelCount : Phase → Nat
  | .p => 21
  | .x => 18
  | .y => 14
  | .seed => 20
  | .q0 => 8
  | .left => 10
  | .right => 16
  | .halt => 12
  | .cleanup => 12

private def labelIndex (label : Label) : Nat :=
  labelOffset label.1 + label.2.val

private def labelOrderOk (phase : Phase) : Bool :=
  let outgoing := labels phase
  decide (outgoing.length = labelCount phase) &&
    outgoing.zipIdx.all (fun (label, i) => decide (labelIndex label = i))

theorem concreteLabelOrder (phase : Phase) : labelOrderOk phase = true := by
  have p : labelOrderOk .p = true := by decide +kernel
  have x : labelOrderOk .x = true := by decide +kernel
  have y : labelOrderOk .y = true := by decide +kernel
  have seed : labelOrderOk .seed = true := by decide +kernel
  have q0 : labelOrderOk .q0 = true := by decide +kernel
  have left : labelOrderOk .left = true := by decide +kernel
  have right : labelOrderOk .right = true := by decide +kernel
  have halt : labelOrderOk .halt = true := by decide +kernel
  have cleanup : labelOrderOk .cleanup = true := by decide +kernel
  cases phase with
  | p => exact p
  | x => exact x
  | y => exact y
  | seed => exact seed
  | q0 => exact q0
  | left => exact left
  | right => exact right
  | halt => exact halt
  | cleanup => exact cleanup

private def pairWords : Nat → Phase → Array Nat
  | 1, phase => ReplayData.pairWords01 phase
  | 2, phase => ReplayData.pairWords02 phase
  | 3, phase => ReplayData.pairWords03 phase
  | 4, phase => ReplayData.pairWords04 phase
  | 5, phase => ReplayData.pairWords05 phase
  | 6, phase => ReplayData.pairWords06 phase
  | 7, phase => ReplayData.pairWords07 phase
  | 8, phase => ReplayData.pairWords08 phase
  | 9, phase => ReplayData.pairWords09 phase
  | 10, phase => ReplayData.pairWords10 phase
  | 11, phase => ReplayData.pairWords11 phase
  | 12, phase => ReplayData.pairWords12 phase
  | 13, phase => ReplayData.pairWords13 phase
  | 14, phase => ReplayData.pairWords14 phase
  | 15, phase => ReplayData.pairWords15 phase
  | 16, phase => ReplayData.pairWords16 phase
  | 17, phase => ReplayData.pairWords17 phase
  | _, _ => #[]

def concreteFrontier : Nat → Frontier
  | 0 => startFrontier
  | n + 1 => fun phase => (pairWords (n + 1) phase).map decodePair

private def hintWords : Nat → Phase → Array Nat
  | 0, phase => ReplayData.hintWords00 phase
  | 1, phase => ReplayData.hintWords01 phase
  | 2, phase => ReplayData.hintWords02 phase
  | 3, phase => ReplayData.hintWords03 phase
  | 4, phase => ReplayData.hintWords04 phase
  | 5, phase => ReplayData.hintWords05 phase
  | 6, phase => ReplayData.hintWords06 phase
  | 7, phase => ReplayData.hintWords07 phase
  | 8, phase => ReplayData.hintWords08 phase
  | 9, phase => ReplayData.hintWords09 phase
  | 10, phase => ReplayData.hintWords10 phase
  | 11, phase => ReplayData.hintWords11 phase
  | 12, phase => ReplayData.hintWords12 phase
  | 13, phase => ReplayData.hintWords13 phase
  | 14, phase => ReplayData.hintWords14 phase
  | 15, phase => ReplayData.hintWords15 phase
  | 16, phase => ReplayData.hintWords16 phase
  | _, _ => #[]

def concreteHints (n : Nat) : Hints := fun phase i label =>
  let slot := i * labelCount phase + labelIndex label
  let word := ((hintWords n phase)[slot / 32]?).getD 0
  let code := digit word (slot % 32)
  if code = 0 then none else some (code - 1)

/-- Read a single packed pair without decoding its whole frontier. -/
private def replayPair : Nat → Phase → Nat → Option Pair
  | 0, p, i => (startFrontier p)[i]?
  | n + 1, p, i => ((pairWords (n + 1) p)[i]?).map decodePair

def replaySize : Nat → Phase → Nat
  | 0, p => (startFrontier p).size
  | n + 1, p => (pairWords (n + 1) p).size

private theorem replayPair_eq (n : Nat) (p : Phase) (i : Nat) :
    (concreteFrontier n p)[i]? = replayPair n p i := by
  cases n with
  | zero => rfl
  | succ n => exact Array.getElem?_map

private theorem replaySize_eq (n : Nat) (p : Phase) :
    (concreteFrontier n p).size = replaySize n p := by
  cases n with
  | zero => rfl
  | succ n => exact Array.size_map

def checkChunk (n : Nat) (p : Phase) (first count : Nat) : Bool :=
  checkBucketChunk n (replayPair n) (replayPair (n + 1)) (concreteHints n) p first count

theorem checkChunk_join {n : Nat} {p : Phase} {start a b : Nat}
    (ha : checkChunk n p start a = true) (hb : checkChunk n p (start + a) b = true) :
    checkChunk n p start (a + b) = true := by
  unfold checkChunk checkBucketChunk at *
  rw [← List.range'_append_1, List.all_append, ha, hb]
  rfl

theorem checkLayer_of_chunks {n : Nat}
    (h : ∀ p, checkChunk n p 0 (replaySize n p) = true) :
    checkLayer n (concreteFrontier n) (concreteFrontier (n + 1)) (concreteHints n) = true := by
  apply checkLayer_of_bucketChunks
  intro p
  simpa only [replayPair_eq, replaySize_eq, checkChunk] using h p

end Q61IncHaltLossCertificate

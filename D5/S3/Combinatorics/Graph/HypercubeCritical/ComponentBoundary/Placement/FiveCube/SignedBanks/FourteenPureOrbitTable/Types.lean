/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/FourteenPureOrbitTable/Types
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Orbit witness data and exact exterior modular row inputs. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FifteenPureOrbitCover

/-! Types and named representatives for the transverse action on fourteen-pure layouts. -/

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitData

open Q9MonochromaticProfiles (Mask)
set_option autoImplicit false
set_option maxRecDepth 10000

structure Obstruction where
  blueSide : Bool
  target : Mask
  rows : List (Mask × ZMod 3)

inductive Reference where
  | named (caseIndex : Fin 39)
  | modular (redCode : Nat) (certificates : List Obstruction)

structure Witness where
  redCode : Nat
  reference : Nat
  permutation : Fin 24
  shift : Mask
  swap : Bool

/-- The 24 axis maps in Python itertools lexicographic order. -/
def lexAxes : Array (List Nat) := #[
  [0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
  [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
  [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
  [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

/-- The corresponding indices into the existing Lean permutation enumeration. -/
def lexToLean : Array Nat := #[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10, 14, 15, 12, 13, 16, 17, 23, 22, 19, 18, 21, 20]

/-- One-based upstream case numbers are represented by zero-based Lean indices. -/
def namedCases : Array (Fin 12 × Nat) := #[
  (0, 828), -- case 1
  (0, 15552), -- case 2
  (2, 55320), -- case 3
  (2, 42012), -- case 4
  (2, 2456), -- case 5
  (2, 19544), -- case 6
  (2, 36392), -- case 7
  (2, 10176), -- case 8
  (2, 15360), -- case 9
  (2, 828), -- case 10
  (2, 39252), -- case 11
  (2, 15552), -- case 12
  (5, 54340), -- case 13
  (5, 8882), -- case 14
  (5, 60048), -- case 15
  (5, 2450), -- case 16
  (5, 19538), -- case 17
  (5, 49686), -- case 18
  (5, 8848), -- case 19
  (5, 25778), -- case 20
  (5, 4690), -- case 21
  (5, 53634), -- case 22
  (5, 37040), -- case 23
  (5, 23202), -- case 24
  (6, 49968), -- case 25
  (6, 59476), -- case 26
  (8, 12354), -- case 27
  (8, 36396), -- case 28
  (8, 2330), -- case 29
  (8, 37652), -- case 30
  (8, 44054), -- case 31
  (8, 15408), -- case 32
  (8, 12646), -- case 33
  (8, 50466), -- case 34
  (8, 6740), -- case 35
  (11, 20292), -- case 36
  (11, 12810), -- case 37
  (11, 9156), -- case 38
  (11, 27160) -- case 39
]

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitData

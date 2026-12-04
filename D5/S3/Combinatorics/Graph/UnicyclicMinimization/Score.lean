/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/Score
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Defines the score of a cycle with leaf bundles and one cut path. -/

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score

/-- Cycle size is `m + 3`, with the distinguished vertex indexed by zero. -/
structure Pattern (m : ℕ) where
  rootLeaves : ℕ
  endLeaves : ℕ
  leaves : Fin (m + 2) → ℕ

namespace Pattern

variable {m : ℕ} (p : Pattern m)

def leafCount : ℕ := p.rootLeaves + p.endLeaves + ∑ i, p.leaves i

def activeCount : ℕ := 1 + ((univ : Finset (Fin (m + 2))).filter fun i => p.leaves i ≠ 0).card

def Fits (d : ℕ) : Prop :=
  0 < p.endLeaves ∧ m + 3 + p.leafCount = d + p.activeCount

instance (d : ℕ) : Decidable (p.Fits d) := inferInstanceAs (Decidable (_ ∧ _))

/-- The ordinary leaves at a cycle vertex. The end bundle is counted separately. -/
def atRoot (i : Fin (m + 3)) : ℕ := Fin.cases p.rootLeaves p.leaves i

end Pattern

/-- All nonempty vertex sets inducing a connected graph on the core cycle. -/
def connectedSupports (m : ℕ) : Finset (Finset (Fin (m + 3))) := by
  let connected (s : Finset (Fin (m + 3))) : Prop :=
    ((cycleGraph (m + 3)).induce (s : Set _)).Connected
  letI (s : Finset (Fin (m + 3))) : Decidable (connected s) := by
    unfold connected
    exact inferInstance
  exact univ.filter connected

@[simp] theorem mem_connectedSupports {m : ℕ} {s : Finset (Fin (m + 3))} :
    s ∈ connectedSupports m ↔ ((cycleGraph (m + 3)).induce (s : Set _)).Connected := by
  simp [connectedSupports]

namespace Pattern

variable {m : ℕ} (p : Pattern m)

def avoiding : ℕ :=
  ∑ s ∈ (connectedSupports m).filter (fun s => 0 ∉ s), ∏ i ∈ s, 2 ^ p.atRoot i

def containing : ℕ :=
  ∑ s ∈ (connectedSupports m).filter (fun s => 0 ∈ s), ∏ i ∈ s.erase 0, 2 ^ p.atRoot i

def factorA : ℕ := 2 ^ p.rootLeaves * p.containing

def factorB : ℕ := 2 ^ p.endLeaves

/-- Score at cut count `c`. Its graph interpretation uses `activeCount ≤ c`. -/
def score (c : ℕ) : ℕ :=
  let x := c - p.activeCount
  p.leafCount + p.avoiding + x.choose 2 + (p.factorA + p.factorB) * x + p.factorA * p.factorB

def slope : ℤ := (p.factorA : ℤ) + p.factorB - p.activeCount

end Pattern

end D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score

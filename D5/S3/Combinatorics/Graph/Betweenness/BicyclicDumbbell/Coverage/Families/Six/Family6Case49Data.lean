/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Six/Family6Case49Data
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Specify the representative tree and transport data for an endpoint family. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.PackedAssembly

open MostafaLeaf MostafaSubdivision
namespace MostafaLeaf

def f6_49Endpoints : Fin 7 → Endpoints 6 :=
  ![(0, 2), (1, 2), (2, 3), (3, 4), (3, 4), (4, 5), (5, 5)]

def f6_49Shape : BlockShape f6_49Endpoints where
  loops := [6]
  parallels := [(3,4)]
  loop_spec := by decide +kernel
  parallel_spec := by decide +kernel

def f6_49Tree : RepTree := .empty

def f6_49Perms : List (Equiv.Perm (Fin 6)) :=
  []

def f6_49Witness : ℕ → ℕ → List ℕ

  | _, _ => []

end MostafaLeaf

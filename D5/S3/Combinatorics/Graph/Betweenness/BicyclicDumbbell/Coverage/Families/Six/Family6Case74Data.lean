/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Six/Family6Case74Data
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Specify the representative tree and transport data for an endpoint family. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.PackedAssembly

open MostafaLeaf MostafaSubdivision
namespace MostafaLeaf

def f6_74Endpoints : Fin 7 → Endpoints 6 :=
  ![(0, 2), (1, 3), (2, 3), (2, 4), (3, 5), (4, 4), (5, 5)]

def f6_74Shape : BlockShape f6_74Endpoints where
  loops := [5, 6]
  parallels := []
  loop_spec := by decide +kernel
  parallel_spec := by decide +kernel

def f6_74Tree : RepTree := .empty

def f6_74Perms : List (Equiv.Perm (Fin 6)) :=
  []

def f6_74Witness : ℕ → ℕ → List ℕ

  | _, _ => []

end MostafaLeaf

/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Six/Family6Case73Data
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Specify the representative tree and transport data for an endpoint family. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.PackedAssembly

open MostafaLeaf MostafaSubdivision
namespace MostafaLeaf

def f6_73Endpoints : Fin 7 → Endpoints 6 :=
  ![(0, 2), (1, 3), (2, 3), (2, 4), (3, 4), (4, 5), (5, 5)]

def f6_73Shape : BlockShape f6_73Endpoints where
  loops := [6]
  parallels := []
  loop_spec := by decide +kernel
  parallel_spec := by decide +kernel

def f6_73Tree : RepTree :=
  .branch (.branch (.branch (.empty) [32, 304, 560, 576, 832, 1104, 1364] (.empty)) [32, 304, 560, 576, 832, 1105, 1363] (.empty)) [32, 304, 560, 576, 833, 1104, 1363] (.branch (.branch (.empty) [32, 304, 561, 576, 832, 1104, 1363] (.empty)) [32, 305, 560, 576, 832, 1104, 1363] (.empty))

def f6_73Perms : List (Equiv.Perm (Fin 6)) :=
  [(Equiv.refl _), (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3))]

def f6_73Witness : ℕ → ℕ → List ℕ
  | 4, 0 => [0, 0, 0, 1, 0, 0]
  | 4, 1 => [1]
  | _, _ => []

end MostafaLeaf

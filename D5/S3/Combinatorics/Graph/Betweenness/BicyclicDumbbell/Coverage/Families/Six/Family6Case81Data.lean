/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Six/Family6Case81Data
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Specify the representative tree and transport data for an endpoint family. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.PackedAssembly

open MostafaLeaf MostafaSubdivision
namespace MostafaLeaf

def f6_81Endpoints : Fin 7 → Endpoints 6 :=
  ![(0, 2), (1, 3), (2, 4), (2, 4), (3, 5), (3, 5), (4, 5)]

def f6_81Shape : BlockShape f6_81Endpoints where
  loops := []
  parallels := [(2,3), (4,5)]
  loop_spec := by decide +kernel
  parallel_spec := by decide +kernel

def f6_81Tree : RepTree :=
  .branch (.branch (.empty) [32, 304, 576, 578, 848, 850, 1104] (.empty)) [32, 304, 576, 578, 849, 849, 1104] (.branch (.empty) [32, 304, 577, 577, 849, 849, 1104] (.empty))

def f6_81Perms : List (Equiv.Perm (Fin 6)) :=
  [(Equiv.refl _), ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 5))]

def f6_81Witness : ℕ → ℕ → List ℕ
  | 4, 0 => [0, 0, 1, 0]
  | _, _ => []

end MostafaLeaf

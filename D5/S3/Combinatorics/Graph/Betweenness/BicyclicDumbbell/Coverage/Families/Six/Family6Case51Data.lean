/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Six/Family6Case51Data
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Specify the representative tree and transport data for an endpoint family. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.PackedAssembly

open MostafaLeaf MostafaSubdivision
namespace MostafaLeaf

def f6_51Endpoints : Fin 7 → Endpoints 6 :=
  ![(0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5), (4, 5)]

def f6_51Shape : BlockShape f6_51Endpoints where
  loops := []
  parallels := [(5,6)]
  loop_spec := by decide +kernel
  parallel_spec := by decide +kernel

def f6_51Tree : RepTree :=
  .branch (.branch (.branch (.branch (.branch (.empty) [32, 288, 560, 832, 848, 1104, 1108] (.empty)) [32, 288, 560, 832, 848, 1105, 1107] (.branch (.empty) [32, 288, 560, 832, 848, 1106, 1106] (.empty))) [32, 288, 560, 832, 849, 1104, 1107] (.branch (.branch (.empty) [32, 288, 560, 832, 849, 1105, 1106] (.empty)) [32, 288, 560, 832, 850, 1104, 1106] (.empty))) [32, 288, 560, 832, 850, 1105, 1105] (.branch (.branch (.branch (.empty) [32, 288, 560, 833, 849, 1104, 1106] (.empty)) [32, 288, 560, 833, 849, 1105, 1105] (.empty)) [32, 288, 561, 832, 848, 1104, 1107] (.branch (.branch (.empty) [32, 288, 561, 832, 848, 1105, 1106] (.empty)) [32, 288, 561, 832, 849, 1104, 1106] (.empty)))) [32, 288, 561, 832, 849, 1105, 1105] (.branch (.branch (.branch (.branch (.empty) [32, 288, 562, 832, 848, 1104, 1106] (.empty)) [32, 288, 562, 832, 848, 1105, 1105] (.branch (.empty) [32, 289, 560, 832, 848, 1104, 1107] (.empty))) [32, 289, 560, 832, 848, 1105, 1106] (.branch (.branch (.empty) [32, 289, 560, 832, 849, 1104, 1106] (.empty)) [32, 289, 560, 832, 849, 1105, 1105] (.empty))) [32, 289, 561, 832, 848, 1104, 1106] (.branch (.branch (.branch (.empty) [32, 289, 561, 832, 848, 1105, 1105] (.empty)) [32, 290, 560, 832, 848, 1104, 1106] (.empty)) [32, 290, 560, 832, 848, 1105, 1105] (.branch (.branch (.empty) [33, 289, 560, 832, 848, 1104, 1106] (.empty)) [33, 289, 560, 832, 848, 1105, 1105] (.empty))))

def f6_51Perms : List (Equiv.Perm (Fin 6)) :=
  [(Equiv.refl _), ((Equiv.refl _).trans (Equiv.swap 4 5)), ((Equiv.refl _).trans (Equiv.swap 0 1)), (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 4 5))]

def f6_51Witness : ℕ → ℕ → List ℕ
  | 4, 0 => [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]
  | 4, 1 => [2, 2, 2, 2, 3, 3, 2, 2, 0, 0]
  | 4, 2 => [2, 2]
  | _, _ => []

end MostafaLeaf

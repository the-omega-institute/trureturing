/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Six/Family6Case85Data
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Specify the representative tree and transport data for an endpoint family. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.PackedAssembly

open MostafaLeaf MostafaSubdivision
namespace MostafaLeaf

def f6_85Endpoints : Fin 7 → Endpoints 6 :=
  ![(0, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

def f6_85Shape : BlockShape f6_85Endpoints where
  loops := []
  parallels := []
  loop_spec := by decide +kernel
  parallel_spec := by decide +kernel

def f6_85Tree : RepTree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.branch (.empty) [32, 304, 576, 592, 832, 848, 1108] (.empty)) [32, 304, 576, 592, 832, 849, 1107] (.empty)) [32, 304, 576, 592, 832, 850, 1106] (.branch (.empty) [32, 304, 576, 592, 832, 851, 1105] (.empty))) [32, 304, 576, 592, 832, 852, 1104] (.branch (.branch (.empty) [32, 304, 576, 592, 833, 849, 1106] (.empty)) [32, 304, 576, 592, 833, 850, 1105] (.branch (.empty) [32, 304, 576, 592, 833, 851, 1104] (.empty)))) [32, 304, 576, 592, 834, 850, 1104] (.branch (.branch (.branch (.empty) [32, 304, 576, 593, 832, 849, 1106] (.empty)) [32, 304, 576, 593, 832, 850, 1105] (.branch (.empty) [32, 304, 576, 593, 832, 851, 1104] (.empty))) [32, 304, 576, 593, 833, 848, 1106] (.branch (.branch (.empty) [32, 304, 576, 593, 833, 849, 1105] (.empty)) [32, 304, 576, 593, 833, 850, 1104] (.branch (.empty) [32, 304, 576, 593, 834, 848, 1105] (.empty))))) [32, 304, 576, 593, 834, 849, 1104] (.branch (.branch (.branch (.branch (.empty) [32, 304, 576, 593, 835, 848, 1104] (.empty)) [32, 304, 576, 594, 832, 850, 1104] (.branch (.empty) [32, 304, 576, 594, 833, 849, 1104] (.empty))) [32, 304, 576, 594, 834, 848, 1104] (.branch (.branch (.empty) [32, 304, 577, 593, 833, 849, 1104] (.empty)) [32, 305, 576, 592, 832, 848, 1107] (.branch (.empty) [32, 305, 576, 592, 832, 849, 1106] (.empty)))) [32, 305, 576, 592, 832, 850, 1105] (.branch (.branch (.branch (.empty) [32, 305, 576, 592, 832, 851, 1104] (.empty)) [32, 305, 576, 592, 833, 849, 1105] (.branch (.empty) [32, 305, 576, 592, 833, 850, 1104] (.empty))) [32, 305, 576, 593, 832, 848, 1106] (.branch (.branch (.empty) [32, 305, 576, 593, 832, 849, 1105] (.empty)) [32, 305, 576, 593, 832, 850, 1104] (.branch (.empty) [32, 305, 576, 593, 833, 848, 1105] (.empty)))))) [32, 305, 576, 593, 833, 849, 1104] (.branch (.branch (.branch (.branch (.branch (.branch (.empty) [32, 305, 576, 593, 834, 848, 1104] (.empty)) [32, 305, 576, 594, 832, 848, 1105] (.empty)) [32, 305, 576, 594, 832, 849, 1104] (.branch (.empty) [32, 305, 576, 594, 833, 848, 1104] (.empty))) [32, 305, 576, 595, 832, 848, 1104] (.branch (.branch (.empty) [32, 305, 577, 593, 832, 848, 1105] (.empty)) [32, 305, 577, 593, 832, 849, 1104] (.branch (.empty) [32, 305, 577, 594, 832, 848, 1104] (.empty)))) [32, 306, 576, 592, 832, 848, 1106] (.branch (.branch (.branch (.empty) [32, 306, 576, 592, 832, 849, 1105] (.empty)) [32, 306, 576, 592, 832, 850, 1104] (.branch (.empty) [32, 306, 576, 592, 833, 849, 1104] (.empty))) [32, 306, 576, 593, 832, 848, 1105] (.branch (.branch (.empty) [32, 306, 576, 593, 832, 849, 1104] (.empty)) [32, 306, 576, 593, 833, 848, 1104] (.branch (.empty) [32, 306, 576, 594, 832, 848, 1104] (.empty))))) [32, 306, 577, 593, 832, 848, 1104] (.branch (.branch (.branch (.branch (.empty) [32, 307, 576, 592, 832, 848, 1105] (.empty)) [32, 307, 576, 592, 832, 849, 1104] (.branch (.empty) [32, 307, 576, 593, 832, 848, 1104] (.empty))) [32, 308, 576, 592, 832, 848, 1104] (.branch (.branch (.empty) [33, 305, 576, 592, 832, 848, 1106] (.empty)) [33, 305, 576, 592, 832, 849, 1105] (.branch (.empty) [33, 305, 576, 592, 832, 850, 1104] (.empty)))) [33, 305, 576, 592, 833, 849, 1104] (.branch (.branch (.branch (.empty) [33, 305, 576, 593, 832, 849, 1104] (.empty)) [33, 305, 576, 593, 833, 848, 1104] (.branch (.empty) [33, 306, 576, 592, 832, 848, 1105] (.empty))) [33, 306, 576, 592, 832, 849, 1104] (.branch (.branch (.empty) [33, 306, 576, 593, 832, 848, 1104] (.empty)) [33, 307, 576, 592, 832, 848, 1104] (.branch (.empty) [34, 306, 576, 592, 832, 848, 1104] (.empty))))))

def f6_85Perms : List (Equiv.Perm (Fin 6)) :=
  [(Equiv.refl _), ((Equiv.refl _).trans (Equiv.swap 4 5)), (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)), ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 5))]

def f6_85Witness : ℕ → ℕ → List ℕ
  | 4, 0 => [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 3, 0, 0, 2, 2, 3, 2, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 0, 3, 2, 2, 3, 2, 3, 2, 1, 3, 1, 1, 3, 2, 3, 2, 3, 2, 3, 3, 3, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0]
  | 4, 1 => [2, 2, 2, 2, 3, 2, 2, 3, 3, 3, 2, 2, 2, 3, 2, 3, 2, 2, 3, 2, 3, 2, 2, 3, 3, 3, 2, 2, 3, 2, 3, 2, 3, 3, 3, 0, 0, 0, 1, 0, 1, 2, 0, 0, 2, 3, 1, 1, 2, 3, 0, 0, 1, 0, 1, 0]
  | 4, 2 => [2, 2, 2, 3, 2, 3, 2, 2, 3, 2, 3, 2, 3, 2, 3, 2, 2, 3, 2, 3, 0]
  | 4, 3 => [2, 2, 3, 2, 3, 2]
  | 4, 4 => [2]
  | _, _ => []

end MostafaLeaf

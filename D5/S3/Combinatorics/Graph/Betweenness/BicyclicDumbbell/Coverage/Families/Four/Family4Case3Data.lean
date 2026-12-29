/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Four/Family4Case3Data
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Specify the representative tree and transport data for an endpoint family. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.PackedAssembly

open MostafaLeaf MostafaSubdivision
namespace MostafaLeaf

def f4_3Endpoints : Fin 5 → Endpoints 4 :=
  ![(0, 1), (1, 2), (1, 3), (2, 2), (3, 3)]

def f4_3Shape : BlockShape f4_3Endpoints where
  loops := [3, 4]
  parallels := []
  loop_spec := by decide +kernel
  parallel_spec := by decide +kernel

def f4_3Tree : RepTree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.empty) [16, 288, 304, 547, 819] (.empty)) [16, 288, 304, 547, 820] (.empty)) [16, 288, 304, 547, 821] (.branch (.empty) [16, 288, 304, 547, 822] (.empty))) [16, 288, 304, 547, 823] (.branch (.branch (.empty) [16, 288, 304, 547, 824] (.empty)) [16, 288, 304, 548, 820] (.branch (.empty) [16, 288, 304, 548, 821] (.empty)))) [16, 288, 304, 548, 822] (.branch (.branch (.branch (.branch (.empty) [16, 288, 304, 548, 823] (.empty)) [16, 288, 304, 549, 821] (.empty)) [16, 288, 304, 549, 822] (.branch (.empty) [16, 288, 305, 547, 819] (.empty))) [16, 288, 305, 547, 820] (.branch (.branch (.empty) [16, 288, 305, 547, 821] (.empty)) [16, 288, 305, 547, 822] (.branch (.empty) [16, 288, 305, 547, 823] (.empty))))) [16, 288, 305, 548, 819] (.branch (.branch (.branch (.branch (.branch (.empty) [16, 288, 305, 548, 820] (.empty)) [16, 288, 305, 548, 821] (.empty)) [16, 288, 305, 548, 822] (.branch (.empty) [16, 288, 305, 549, 819] (.empty))) [16, 288, 305, 549, 820] (.branch (.branch (.empty) [16, 288, 305, 549, 821] (.empty)) [16, 288, 305, 550, 819] (.branch (.empty) [16, 288, 305, 550, 820] (.empty)))) [16, 288, 305, 551, 819] (.branch (.branch (.branch (.empty) [16, 288, 306, 547, 819] (.empty)) [16, 288, 306, 547, 820] (.branch (.empty) [16, 288, 306, 547, 821] (.empty))) [16, 288, 306, 547, 822] (.branch (.branch (.empty) [16, 288, 306, 548, 819] (.empty)) [16, 288, 306, 548, 820] (.branch (.empty) [16, 288, 306, 548, 821] (.empty)))))) [16, 288, 306, 549, 819] (.branch (.branch (.branch (.branch (.branch (.branch (.empty) [16, 288, 306, 549, 820] (.empty)) [16, 288, 306, 550, 819] (.empty)) [16, 288, 307, 547, 819] (.branch (.empty) [16, 288, 307, 547, 820] (.empty))) [16, 288, 307, 547, 821] (.branch (.branch (.empty) [16, 288, 307, 548, 819] (.empty)) [16, 288, 307, 548, 820] (.branch (.empty) [16, 288, 307, 549, 819] (.empty)))) [16, 288, 308, 547, 819] (.branch (.branch (.branch (.empty) [16, 288, 308, 547, 820] (.empty)) [16, 288, 308, 548, 819] (.branch (.empty) [16, 288, 309, 547, 819] (.empty))) [16, 289, 305, 547, 819] (.branch (.branch (.empty) [16, 289, 305, 547, 820] (.empty)) [16, 289, 305, 547, 821] (.branch (.empty) [16, 289, 305, 547, 822] (.empty))))) [16, 289, 305, 548, 820] (.branch (.branch (.branch (.branch (.branch (.empty) [16, 289, 305, 548, 821] (.empty)) [16, 289, 306, 547, 819] (.empty)) [16, 289, 306, 547, 820] (.branch (.empty) [16, 289, 306, 547, 821] (.empty))) [16, 289, 306, 548, 819] (.branch (.branch (.empty) [16, 289, 306, 548, 820] (.empty)) [16, 289, 306, 549, 819] (.branch (.empty) [16, 289, 307, 547, 819] (.empty)))) [16, 289, 307, 547, 820] (.branch (.branch (.branch (.empty) [16, 289, 307, 548, 819] (.empty)) [16, 289, 308, 547, 819] (.branch (.empty) [16, 290, 306, 547, 819] (.empty))) [16, 290, 306, 547, 820] (.branch (.branch (.empty) [16, 290, 307, 547, 819] (.empty)) [17, 288, 304, 547, 819] (.branch (.empty) [17, 288, 304, 547, 820] (.empty))))))) [17, 288, 304, 547, 821] (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.empty) [17, 288, 304, 547, 822] (.empty)) [17, 288, 304, 547, 823] (.empty)) [17, 288, 304, 548, 820] (.branch (.empty) [17, 288, 304, 548, 821] (.empty))) [17, 288, 304, 548, 822] (.branch (.branch (.empty) [17, 288, 304, 549, 821] (.empty)) [17, 288, 305, 547, 819] (.branch (.empty) [17, 288, 305, 547, 820] (.empty)))) [17, 288, 305, 547, 821] (.branch (.branch (.branch (.empty) [17, 288, 305, 547, 822] (.empty)) [17, 288, 305, 548, 819] (.branch (.empty) [17, 288, 305, 548, 820] (.empty))) [17, 288, 305, 548, 821] (.branch (.branch (.empty) [17, 288, 305, 549, 819] (.empty)) [17, 288, 305, 549, 820] (.branch (.empty) [17, 288, 305, 550, 819] (.empty))))) [17, 288, 306, 547, 819] (.branch (.branch (.branch (.branch (.branch (.empty) [17, 288, 306, 547, 820] (.empty)) [17, 288, 306, 547, 821] (.empty)) [17, 288, 306, 548, 819] (.branch (.empty) [17, 288, 306, 548, 820] (.empty))) [17, 288, 306, 549, 819] (.branch (.branch (.empty) [17, 288, 307, 547, 819] (.empty)) [17, 288, 307, 547, 820] (.branch (.empty) [17, 288, 307, 548, 819] (.empty)))) [17, 288, 308, 547, 819] (.branch (.branch (.branch (.empty) [17, 289, 305, 547, 819] (.empty)) [17, 289, 305, 547, 820] (.branch (.empty) [17, 289, 305, 547, 821] (.empty))) [17, 289, 305, 548, 820] (.branch (.branch (.empty) [17, 289, 306, 547, 819] (.empty)) [17, 289, 306, 547, 820] (.branch (.empty) [17, 289, 306, 548, 819] (.empty)))))) [17, 289, 307, 547, 819] (.branch (.branch (.branch (.branch (.branch (.branch (.empty) [17, 290, 306, 547, 819] (.empty)) [18, 288, 304, 547, 819] (.empty)) [18, 288, 304, 547, 820] (.branch (.empty) [18, 288, 304, 547, 821] (.empty))) [18, 288, 304, 547, 822] (.branch (.branch (.empty) [18, 288, 304, 548, 820] (.empty)) [18, 288, 304, 548, 821] (.branch (.empty) [18, 288, 305, 547, 819] (.empty)))) [18, 288, 305, 547, 820] (.branch (.branch (.branch (.empty) [18, 288, 305, 547, 821] (.empty)) [18, 288, 305, 548, 819] (.branch (.empty) [18, 288, 305, 548, 820] (.empty))) [18, 288, 305, 549, 819] (.branch (.branch (.empty) [18, 288, 306, 547, 819] (.empty)) [18, 288, 306, 547, 820] (.branch (.empty) [18, 288, 306, 548, 819] (.empty))))) [18, 288, 307, 547, 819] (.branch (.branch (.branch (.branch (.branch (.empty) [18, 289, 305, 547, 819] (.empty)) [18, 289, 305, 547, 820] (.empty)) [18, 289, 306, 547, 819] (.branch (.empty) [19, 288, 304, 547, 819] (.empty))) [19, 288, 304, 547, 820] (.branch (.branch (.empty) [19, 288, 304, 547, 821] (.empty)) [19, 288, 304, 548, 820] (.branch (.empty) [19, 288, 305, 547, 819] (.empty)))) [19, 288, 305, 547, 820] (.branch (.branch (.branch (.empty) [19, 288, 305, 548, 819] (.empty)) [19, 288, 306, 547, 819] (.branch (.empty) [19, 289, 305, 547, 819] (.empty))) [20, 288, 304, 547, 819] (.branch (.branch (.empty) [20, 288, 304, 547, 820] (.empty)) [20, 288, 305, 547, 819] (.branch (.empty) [21, 288, 304, 547, 819] (.empty)))))))

def f4_3Perms : List (Equiv.Perm (Fin 4)) :=
  [(Equiv.refl _), ((Equiv.refl _).trans (Equiv.swap 2 3))]

def f4_3Witness : ℕ → ℕ → List ℕ
  | 6, 0 => [0]
  | 7, 0 => [0, 1, 0, 1]
  | 7, 1 => [0]
  | 8, 0 => [0, 0, 1, 0, 0, 0, 1, 1, 0, 1]
  | 8, 1 => [0, 1, 0, 1]
  | 8, 2 => [0]
  | 9, 0 => [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1]
  | 9, 1 => [0, 0, 1, 0, 0, 0, 1, 1, 0, 1]
  | 9, 2 => [0, 1, 0, 1]
  | 9, 3 => [0]
  | 10, 0 => [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1]
  | 10, 1 => [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1]
  | 10, 2 => [0, 0, 1, 0, 0, 0, 1, 1, 0, 1]
  | 10, 3 => [0, 1, 0, 1]
  | 10, 4 => [0]
  | 11, 0 => [0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 11, 1 => [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1]
  | 11, 2 => [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1]
  | 11, 3 => [0, 0, 1, 0, 0, 0, 1, 1, 0, 1]
  | 11, 4 => [0, 1, 0, 1]
  | 11, 5 => [0]
  | _, _ => []

end MostafaLeaf

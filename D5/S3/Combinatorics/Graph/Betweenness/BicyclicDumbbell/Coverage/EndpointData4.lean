/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/EndpointData4
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Specify canonical endpoint families on four core vertices. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.EndpointCertificate
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case2Data
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case3Data
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case4Data

namespace MostafaLeaf

def families4 : List (Fin 5 → Endpoints 4) :=
  [f4_2Endpoints, f4_3Endpoints, f4_4Endpoints]

def pairs4 : List (Endpoints 4 × Endpoints 4) :=
  [((0, 1), (1, 1)), ((0, 1), (1, 2)), ((0, 1), (1, 3)), ((0, 1), (2, 2)), ((0, 1), (2, 3)), ((0, 1), (3, 3)), ((0, 2), (1, 1)), ((0, 2), (1, 2)), ((0, 2), (1, 3)), ((0, 2), (2, 2)), ((0, 2), (2, 3)), ((0, 2), (3, 3)), ((0, 3), (1, 1)), ((0, 3), (1, 2)), ((0, 3), (1, 3)), ((0, 3), (2, 2)), ((0, 3), (2, 3)), ((0, 3), (3, 3)), ((1, 1), (1, 2)), ((1, 1), (1, 3)), ((1, 1), (2, 2)), ((1, 1), (2, 3)), ((1, 1), (3, 3)), ((1, 2), (1, 2)), ((1, 2), (1, 3)), ((1, 2), (2, 2)), ((1, 2), (2, 3)), ((1, 2), (3, 3)), ((1, 3), (1, 3)), ((1, 3), (2, 2)), ((1, 3), (2, 3)), ((1, 3), (3, 3)), ((2, 2), (2, 3)), ((2, 2), (3, 3)), ((2, 3), (2, 3)), ((2, 3), (3, 3))]

theorem prefixes4_eq : firstPrefixes 4 = pairs4 := by decide +kernel
end MostafaLeaf

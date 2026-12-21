/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/EndpointData6
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Specify canonical endpoint families on six core vertices. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.EndpointCertificate
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case49Data
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case50Data
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case51Data
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case73Data
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case74Data
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case75Data
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case80Data
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case81Data
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case85Data

namespace MostafaLeaf

def families6 : List (Fin 7 → Endpoints 6) :=
  [f6_49Endpoints, f6_50Endpoints, f6_51Endpoints, f6_73Endpoints, f6_74Endpoints, f6_75Endpoints, f6_80Endpoints, f6_81Endpoints, f6_85Endpoints]

def pairs6 : List (Endpoints 6 × Endpoints 6) :=
  [((0, 1), (2, 2)), ((0, 1), (2, 3)), ((0, 1), (2, 4)), ((0, 1), (2, 5)), ((0, 1), (3, 3)), ((0, 1), (3, 4)), ((0, 1), (3, 5)), ((0, 1), (4, 4)), ((0, 1), (4, 5)), ((0, 1), (5, 5)), ((0, 2), (1, 2)), ((0, 2), (1, 3)), ((0, 2), (1, 4)), ((0, 2), (1, 5)), ((0, 2), (2, 2)), ((0, 2), (2, 3)), ((0, 2), (2, 4)), ((0, 2), (2, 5)), ((0, 2), (3, 3)), ((0, 2), (3, 4)), ((0, 2), (3, 5)), ((0, 2), (4, 4)), ((0, 2), (4, 5)), ((0, 2), (5, 5)), ((0, 3), (1, 2)), ((0, 3), (1, 3)), ((0, 3), (1, 4)), ((0, 3), (1, 5)), ((0, 3), (2, 2)), ((0, 3), (2, 3)), ((0, 3), (2, 4)), ((0, 3), (2, 5)), ((0, 3), (3, 3)), ((0, 3), (3, 4)), ((0, 3), (3, 5)), ((0, 3), (4, 4)), ((0, 3), (4, 5)), ((0, 3), (5, 5)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 4), (1, 4)), ((0, 4), (1, 5)), ((0, 4), (2, 2)), ((0, 4), (2, 3)), ((0, 4), (2, 4)), ((0, 4), (2, 5)), ((0, 4), (3, 3)), ((0, 4), (3, 4)), ((0, 4), (3, 5)), ((0, 4), (4, 4)), ((0, 4), (4, 5)), ((0, 4), (5, 5)), ((0, 5), (1, 2)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (1, 5)), ((0, 5), (2, 2)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((0, 5), (2, 5)), ((0, 5), (3, 3)), ((0, 5), (3, 4)), ((0, 5), (3, 5)), ((0, 5), (4, 4)), ((0, 5), (4, 5)), ((0, 5), (5, 5)), ((1, 2), (2, 2)), ((1, 2), (2, 3)), ((1, 2), (2, 4)), ((1, 2), (2, 5)), ((1, 2), (3, 3)), ((1, 2), (3, 4)), ((1, 2), (3, 5)), ((1, 2), (4, 4)), ((1, 2), (4, 5)), ((1, 2), (5, 5)), ((1, 3), (2, 2)), ((1, 3), (2, 3)), ((1, 3), (2, 4)), ((1, 3), (2, 5)), ((1, 3), (3, 3)), ((1, 3), (3, 4)), ((1, 3), (3, 5)), ((1, 3), (4, 4)), ((1, 3), (4, 5)), ((1, 3), (5, 5)), ((1, 4), (2, 2)), ((1, 4), (2, 3)), ((1, 4), (2, 4)), ((1, 4), (2, 5)), ((1, 4), (3, 3)), ((1, 4), (3, 4)), ((1, 4), (3, 5)), ((1, 4), (4, 4)), ((1, 4), (4, 5)), ((1, 4), (5, 5)), ((1, 5), (2, 2)), ((1, 5), (2, 3)), ((1, 5), (2, 4)), ((1, 5), (2, 5)), ((1, 5), (3, 3)), ((1, 5), (3, 4)), ((1, 5), (3, 5)), ((1, 5), (4, 4)), ((1, 5), (4, 5)), ((1, 5), (5, 5)), ((2, 2), (2, 3)), ((2, 2), (2, 4)), ((2, 2), (2, 5)), ((2, 2), (3, 3)), ((2, 2), (3, 4)), ((2, 2), (3, 5)), ((2, 2), (4, 4)), ((2, 2), (4, 5)), ((2, 2), (5, 5)), ((2, 3), (2, 3)), ((2, 3), (2, 4)), ((2, 3), (2, 5)), ((2, 3), (3, 3)), ((2, 3), (3, 4)), ((2, 3), (3, 5)), ((2, 3), (4, 4)), ((2, 3), (4, 5)), ((2, 3), (5, 5)), ((2, 4), (2, 4)), ((2, 4), (2, 5)), ((2, 4), (3, 3)), ((2, 4), (3, 4)), ((2, 4), (3, 5)), ((2, 4), (4, 4)), ((2, 4), (4, 5)), ((2, 4), (5, 5)), ((2, 5), (2, 5)), ((2, 5), (3, 3)), ((2, 5), (3, 4)), ((2, 5), (3, 5)), ((2, 5), (4, 4)), ((2, 5), (4, 5)), ((2, 5), (5, 5)), ((3, 3), (3, 4)), ((3, 3), (3, 5)), ((3, 3), (4, 4)), ((3, 3), (4, 5)), ((3, 3), (5, 5)), ((3, 4), (3, 4)), ((3, 4), (3, 5)), ((3, 4), (4, 4)), ((3, 4), (4, 5)), ((3, 4), (5, 5)), ((3, 5), (3, 5)), ((3, 5), (4, 4)), ((3, 5), (4, 5)), ((3, 5), (5, 5)), ((4, 4), (4, 5)), ((4, 4), (5, 5)), ((4, 5), (4, 5)), ((4, 5), (5, 5))]

theorem prefixes6_eq : firstPrefixes 6 = pairs6 := by decide +kernel
end MostafaLeaf

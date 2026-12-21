/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part15
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify routes for a partition of the subdivision endpoint arrays. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.EndpointData6
namespace MostafaLeaf

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def route6_120 : List (EndpointRoute 6 7) :=
    []

theorem route6_120_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (3, 5)))
      route6_120 = true := by
  decide +kernel

theorem classify6_120 :
    ∀ a ∈ afterPrefix 6 5 ((2, 3), (3, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_120_check

def route6_121 : List (EndpointRoute 6 7) :=
    []

theorem route6_121_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (4, 4)))
      route6_121 = true := by
  decide +kernel

theorem classify6_121 :
    ∀ a ∈ afterPrefix 6 5 ((2, 3), (4, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_121_check

def route6_122 : List (EndpointRoute 6 7) :=
    []

theorem route6_122_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (4, 5)))
      route6_122 = true := by
  decide +kernel

theorem classify6_122 :
    ∀ a ∈ afterPrefix 6 5 ((2, 3), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_122_check

def route6_123 : List (EndpointRoute 6 7) :=
    []

theorem route6_123_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (5, 5)))
      route6_123 = true := by
  decide +kernel

theorem classify6_123 :
    ∀ a ∈ afterPrefix 6 5 ((2, 3), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_123_check

def route6_124 : List (EndpointRoute 6 7) :=
    []

theorem route6_124_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (2, 4)))
      route6_124 = true := by
  decide +kernel

theorem classify6_124 :
    ∀ a ∈ afterPrefix 6 5 ((2, 4), (2, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_124_check

def route6_125 : List (EndpointRoute 6 7) :=
    []

theorem route6_125_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (2, 5)))
      route6_125 = true := by
  decide +kernel

theorem classify6_125 :
    ∀ a ∈ afterPrefix 6 5 ((2, 4), (2, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_125_check

def route6_126 : List (EndpointRoute 6 7) :=
    []

theorem route6_126_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (3, 3)))
      route6_126 = true := by
  decide +kernel

theorem classify6_126 :
    ∀ a ∈ afterPrefix 6 5 ((2, 4), (3, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_126_check

def route6_127 : List (EndpointRoute 6 7) :=
    []

theorem route6_127_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (3, 4)))
      route6_127 = true := by
  decide +kernel

theorem classify6_127 :
    ∀ a ∈ afterPrefix 6 5 ((2, 4), (3, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_127_check
end MostafaLeaf

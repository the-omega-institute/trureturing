/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part10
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

def route6_80 : List (EndpointRoute 6 7) :=
    []

theorem route6_80_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (3, 3)))
      route6_80 = true := by
  decide +kernel

theorem classify6_80 :
    ∀ a ∈ afterPrefix 6 5 ((1, 3), (3, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_80_check

def route6_81 : List (EndpointRoute 6 7) :=
    []

theorem route6_81_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (3, 4)))
      route6_81 = true := by
  decide +kernel

theorem classify6_81 :
    ∀ a ∈ afterPrefix 6 5 ((1, 3), (3, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_81_check

def route6_82 : List (EndpointRoute 6 7) :=
    []

theorem route6_82_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (3, 5)))
      route6_82 = true := by
  decide +kernel

theorem classify6_82 :
    ∀ a ∈ afterPrefix 6 5 ((1, 3), (3, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_82_check

def route6_83 : List (EndpointRoute 6 7) :=
    []

theorem route6_83_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (4, 4)))
      route6_83 = true := by
  decide +kernel

theorem classify6_83 :
    ∀ a ∈ afterPrefix 6 5 ((1, 3), (4, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_83_check

def route6_84 : List (EndpointRoute 6 7) :=
    []

theorem route6_84_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (4, 5)))
      route6_84 = true := by
  decide +kernel

theorem classify6_84 :
    ∀ a ∈ afterPrefix 6 5 ((1, 3), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_84_check

def route6_85 : List (EndpointRoute 6 7) :=
    []

theorem route6_85_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (5, 5)))
      route6_85 = true := by
  decide +kernel

theorem classify6_85 :
    ∀ a ∈ afterPrefix 6 5 ((1, 3), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_85_check

def route6_86 : List (EndpointRoute 6 7) :=
    []

theorem route6_86_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (2, 2)))
      route6_86 = true := by
  decide +kernel

theorem classify6_86 :
    ∀ a ∈ afterPrefix 6 5 ((1, 4), (2, 2)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_86_check

def route6_87 : List (EndpointRoute 6 7) :=
    []

theorem route6_87_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (2, 3)))
      route6_87 = true := by
  decide +kernel

theorem classify6_87 :
    ∀ a ∈ afterPrefix 6 5 ((1, 4), (2, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_87_check
end MostafaLeaf

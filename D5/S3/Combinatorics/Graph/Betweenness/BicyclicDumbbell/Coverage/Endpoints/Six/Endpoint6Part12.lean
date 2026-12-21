/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part12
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

def route6_96 : List (EndpointRoute 6 7) :=
    []

theorem route6_96_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (2, 2)))
      route6_96 = true := by
  decide +kernel

theorem classify6_96 :
    ∀ a ∈ afterPrefix 6 5 ((1, 5), (2, 2)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_96_check

def route6_97 : List (EndpointRoute 6 7) :=
    []

theorem route6_97_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (2, 3)))
      route6_97 = true := by
  decide +kernel

theorem classify6_97 :
    ∀ a ∈ afterPrefix 6 5 ((1, 5), (2, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_97_check

def route6_98 : List (EndpointRoute 6 7) :=
    []

theorem route6_98_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (2, 4)))
      route6_98 = true := by
  decide +kernel

theorem classify6_98 :
    ∀ a ∈ afterPrefix 6 5 ((1, 5), (2, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_98_check

def route6_99 : List (EndpointRoute 6 7) :=
    []

theorem route6_99_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (2, 5)))
      route6_99 = true := by
  decide +kernel

theorem classify6_99 :
    ∀ a ∈ afterPrefix 6 5 ((1, 5), (2, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_99_check

def route6_100 : List (EndpointRoute 6 7) :=
    []

theorem route6_100_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (3, 3)))
      route6_100 = true := by
  decide +kernel

theorem classify6_100 :
    ∀ a ∈ afterPrefix 6 5 ((1, 5), (3, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_100_check

def route6_101 : List (EndpointRoute 6 7) :=
    []

theorem route6_101_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (3, 4)))
      route6_101 = true := by
  decide +kernel

theorem classify6_101 :
    ∀ a ∈ afterPrefix 6 5 ((1, 5), (3, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_101_check

def route6_102 : List (EndpointRoute 6 7) :=
    []

theorem route6_102_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (3, 5)))
      route6_102 = true := by
  decide +kernel

theorem classify6_102 :
    ∀ a ∈ afterPrefix 6 5 ((1, 5), (3, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_102_check

def route6_103 : List (EndpointRoute 6 7) :=
    []

theorem route6_103_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (4, 4)))
      route6_103 = true := by
  decide +kernel

theorem classify6_103 :
    ∀ a ∈ afterPrefix 6 5 ((1, 5), (4, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_103_check
end MostafaLeaf

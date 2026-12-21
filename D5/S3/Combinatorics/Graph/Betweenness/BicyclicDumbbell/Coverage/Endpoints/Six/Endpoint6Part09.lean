/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part09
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

def route6_72 : List (EndpointRoute 6 7) :=
    []

theorem route6_72_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (3, 5)))
      route6_72 = true := by
  decide +kernel

theorem classify6_72 :
    ∀ a ∈ afterPrefix 6 5 ((1, 2), (3, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_72_check

def route6_73 : List (EndpointRoute 6 7) :=
    []

theorem route6_73_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (4, 4)))
      route6_73 = true := by
  decide +kernel

theorem classify6_73 :
    ∀ a ∈ afterPrefix 6 5 ((1, 2), (4, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_73_check

def route6_74 : List (EndpointRoute 6 7) :=
    []

theorem route6_74_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (4, 5)))
      route6_74 = true := by
  decide +kernel

theorem classify6_74 :
    ∀ a ∈ afterPrefix 6 5 ((1, 2), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_74_check

def route6_75 : List (EndpointRoute 6 7) :=
    []

theorem route6_75_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (5, 5)))
      route6_75 = true := by
  decide +kernel

theorem classify6_75 :
    ∀ a ∈ afterPrefix 6 5 ((1, 2), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_75_check

def route6_76 : List (EndpointRoute 6 7) :=
    []

theorem route6_76_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (2, 2)))
      route6_76 = true := by
  decide +kernel

theorem classify6_76 :
    ∀ a ∈ afterPrefix 6 5 ((1, 3), (2, 2)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_76_check

def route6_77 : List (EndpointRoute 6 7) :=
    []

theorem route6_77_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (2, 3)))
      route6_77 = true := by
  decide +kernel

theorem classify6_77 :
    ∀ a ∈ afterPrefix 6 5 ((1, 3), (2, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_77_check

def route6_78 : List (EndpointRoute 6 7) :=
    []

theorem route6_78_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (2, 4)))
      route6_78 = true := by
  decide +kernel

theorem classify6_78 :
    ∀ a ∈ afterPrefix 6 5 ((1, 3), (2, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_78_check

def route6_79 : List (EndpointRoute 6 7) :=
    []

theorem route6_79_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (2, 5)))
      route6_79 = true := by
  decide +kernel

theorem classify6_79 :
    ∀ a ∈ afterPrefix 6 5 ((1, 3), (2, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_79_check
end MostafaLeaf

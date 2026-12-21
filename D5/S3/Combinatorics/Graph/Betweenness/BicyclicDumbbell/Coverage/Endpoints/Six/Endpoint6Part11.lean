/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part11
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

def route6_88 : List (EndpointRoute 6 7) :=
    []

theorem route6_88_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (2, 4)))
      route6_88 = true := by
  decide +kernel

theorem classify6_88 :
    ∀ a ∈ afterPrefix 6 5 ((1, 4), (2, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_88_check

def route6_89 : List (EndpointRoute 6 7) :=
    []

theorem route6_89_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (2, 5)))
      route6_89 = true := by
  decide +kernel

theorem classify6_89 :
    ∀ a ∈ afterPrefix 6 5 ((1, 4), (2, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_89_check

def route6_90 : List (EndpointRoute 6 7) :=
    []

theorem route6_90_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (3, 3)))
      route6_90 = true := by
  decide +kernel

theorem classify6_90 :
    ∀ a ∈ afterPrefix 6 5 ((1, 4), (3, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_90_check

def route6_91 : List (EndpointRoute 6 7) :=
    []

theorem route6_91_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (3, 4)))
      route6_91 = true := by
  decide +kernel

theorem classify6_91 :
    ∀ a ∈ afterPrefix 6 5 ((1, 4), (3, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_91_check

def route6_92 : List (EndpointRoute 6 7) :=
    []

theorem route6_92_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (3, 5)))
      route6_92 = true := by
  decide +kernel

theorem classify6_92 :
    ∀ a ∈ afterPrefix 6 5 ((1, 4), (3, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_92_check

def route6_93 : List (EndpointRoute 6 7) :=
    []

theorem route6_93_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (4, 4)))
      route6_93 = true := by
  decide +kernel

theorem classify6_93 :
    ∀ a ∈ afterPrefix 6 5 ((1, 4), (4, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_93_check

def route6_94 : List (EndpointRoute 6 7) :=
    []

theorem route6_94_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (4, 5)))
      route6_94 = true := by
  decide +kernel

theorem classify6_94 :
    ∀ a ∈ afterPrefix 6 5 ((1, 4), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_94_check

def route6_95 : List (EndpointRoute 6 7) :=
    []

theorem route6_95_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (5, 5)))
      route6_95 = true := by
  decide +kernel

theorem classify6_95 :
    ∀ a ∈ afterPrefix 6 5 ((1, 4), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_95_check
end MostafaLeaf

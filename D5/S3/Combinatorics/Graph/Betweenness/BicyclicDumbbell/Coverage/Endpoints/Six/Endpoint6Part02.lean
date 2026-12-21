/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part02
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

def route6_16 : List (EndpointRoute 6 7) :=
    []

theorem route6_16_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (2, 4)))
      route6_16 = true := by
  decide +kernel

theorem classify6_16 :
    ∀ a ∈ afterPrefix 6 5 ((0, 2), (2, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_16_check

def route6_17 : List (EndpointRoute 6 7) :=
    []

theorem route6_17_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (2, 5)))
      route6_17 = true := by
  decide +kernel

theorem classify6_17 :
    ∀ a ∈ afterPrefix 6 5 ((0, 2), (2, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_17_check

def route6_18 : List (EndpointRoute 6 7) :=
    []

theorem route6_18_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (3, 3)))
      route6_18 = true := by
  decide +kernel

theorem classify6_18 :
    ∀ a ∈ afterPrefix 6 5 ((0, 2), (3, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_18_check

def route6_19 : List (EndpointRoute 6 7) :=
    []

theorem route6_19_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (3, 4)))
      route6_19 = true := by
  decide +kernel

theorem classify6_19 :
    ∀ a ∈ afterPrefix 6 5 ((0, 2), (3, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_19_check

def route6_20 : List (EndpointRoute 6 7) :=
    []

theorem route6_20_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (3, 5)))
      route6_20 = true := by
  decide +kernel

theorem classify6_20 :
    ∀ a ∈ afterPrefix 6 5 ((0, 2), (3, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_20_check

def route6_21 : List (EndpointRoute 6 7) :=
    []

theorem route6_21_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (4, 4)))
      route6_21 = true := by
  decide +kernel

theorem classify6_21 :
    ∀ a ∈ afterPrefix 6 5 ((0, 2), (4, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_21_check

def route6_22 : List (EndpointRoute 6 7) :=
    []

theorem route6_22_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (4, 5)))
      route6_22 = true := by
  decide +kernel

theorem classify6_22 :
    ∀ a ∈ afterPrefix 6 5 ((0, 2), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_22_check

def route6_23 : List (EndpointRoute 6 7) :=
    []

theorem route6_23_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (5, 5)))
      route6_23 = true := by
  decide +kernel

theorem classify6_23 :
    ∀ a ∈ afterPrefix 6 5 ((0, 2), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_23_check
end MostafaLeaf

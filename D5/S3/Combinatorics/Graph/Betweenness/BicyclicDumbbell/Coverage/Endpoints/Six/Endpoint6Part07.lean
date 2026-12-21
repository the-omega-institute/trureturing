/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part07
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

def route6_56 : List (EndpointRoute 6 7) :=
    []

theorem route6_56_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (2, 2)))
      route6_56 = true := by
  decide +kernel

theorem classify6_56 :
    ∀ a ∈ afterPrefix 6 5 ((0, 5), (2, 2)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_56_check

def route6_57 : List (EndpointRoute 6 7) :=
    []

theorem route6_57_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (2, 3)))
      route6_57 = true := by
  decide +kernel

theorem classify6_57 :
    ∀ a ∈ afterPrefix 6 5 ((0, 5), (2, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_57_check

def route6_58 : List (EndpointRoute 6 7) :=
    []

theorem route6_58_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (2, 4)))
      route6_58 = true := by
  decide +kernel

theorem classify6_58 :
    ∀ a ∈ afterPrefix 6 5 ((0, 5), (2, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_58_check

def route6_59 : List (EndpointRoute 6 7) :=
    []

theorem route6_59_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (2, 5)))
      route6_59 = true := by
  decide +kernel

theorem classify6_59 :
    ∀ a ∈ afterPrefix 6 5 ((0, 5), (2, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_59_check

def route6_60 : List (EndpointRoute 6 7) :=
    []

theorem route6_60_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (3, 3)))
      route6_60 = true := by
  decide +kernel

theorem classify6_60 :
    ∀ a ∈ afterPrefix 6 5 ((0, 5), (3, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_60_check

def route6_61 : List (EndpointRoute 6 7) :=
    []

theorem route6_61_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (3, 4)))
      route6_61 = true := by
  decide +kernel

theorem classify6_61 :
    ∀ a ∈ afterPrefix 6 5 ((0, 5), (3, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_61_check

def route6_62 : List (EndpointRoute 6 7) :=
    []

theorem route6_62_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (3, 5)))
      route6_62 = true := by
  decide +kernel

theorem classify6_62 :
    ∀ a ∈ afterPrefix 6 5 ((0, 5), (3, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_62_check

def route6_63 : List (EndpointRoute 6 7) :=
    []

theorem route6_63_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (4, 4)))
      route6_63 = true := by
  decide +kernel

theorem classify6_63 :
    ∀ a ∈ afterPrefix 6 5 ((0, 5), (4, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_63_check
end MostafaLeaf

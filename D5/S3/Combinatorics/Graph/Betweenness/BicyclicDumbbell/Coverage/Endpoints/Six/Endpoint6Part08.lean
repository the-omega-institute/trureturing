/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part08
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

def route6_64 : List (EndpointRoute 6 7) :=
    []

theorem route6_64_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (4, 5)))
      route6_64 = true := by
  decide +kernel

theorem classify6_64 :
    ∀ a ∈ afterPrefix 6 5 ((0, 5), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_64_check

def route6_65 : List (EndpointRoute 6 7) :=
    []

theorem route6_65_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (5, 5)))
      route6_65 = true := by
  decide +kernel

theorem classify6_65 :
    ∀ a ∈ afterPrefix 6 5 ((0, 5), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_65_check

def route6_66 : List (EndpointRoute 6 7) :=
    []

theorem route6_66_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (2, 2)))
      route6_66 = true := by
  decide +kernel

theorem classify6_66 :
    ∀ a ∈ afterPrefix 6 5 ((1, 2), (2, 2)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_66_check

def route6_67 : List (EndpointRoute 6 7) :=
    []

theorem route6_67_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (2, 3)))
      route6_67 = true := by
  decide +kernel

theorem classify6_67 :
    ∀ a ∈ afterPrefix 6 5 ((1, 2), (2, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_67_check

def route6_68 : List (EndpointRoute 6 7) :=
    []

theorem route6_68_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (2, 4)))
      route6_68 = true := by
  decide +kernel

theorem classify6_68 :
    ∀ a ∈ afterPrefix 6 5 ((1, 2), (2, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_68_check

def route6_69 : List (EndpointRoute 6 7) :=
    []

theorem route6_69_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (2, 5)))
      route6_69 = true := by
  decide +kernel

theorem classify6_69 :
    ∀ a ∈ afterPrefix 6 5 ((1, 2), (2, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_69_check

def route6_70 : List (EndpointRoute 6 7) :=
    []

theorem route6_70_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (3, 3)))
      route6_70 = true := by
  decide +kernel

theorem classify6_70 :
    ∀ a ∈ afterPrefix 6 5 ((1, 2), (3, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_70_check

def route6_71 : List (EndpointRoute 6 7) :=
    []

theorem route6_71_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (3, 4)))
      route6_71 = true := by
  decide +kernel

theorem classify6_71 :
    ∀ a ∈ afterPrefix 6 5 ((1, 2), (3, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_71_check
end MostafaLeaf

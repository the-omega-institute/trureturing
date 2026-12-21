/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part19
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

def route6_152 : List (EndpointRoute 6 7) :=
    []

theorem route6_152_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 5), (5, 5)))
      route6_152 = true := by
  decide +kernel

theorem classify6_152 :
    ∀ a ∈ afterPrefix 6 5 ((3, 5), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_152_check

def route6_153 : List (EndpointRoute 6 7) :=
    []

theorem route6_153_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((4, 4), (4, 5)))
      route6_153 = true := by
  decide +kernel

theorem classify6_153 :
    ∀ a ∈ afterPrefix 6 5 ((4, 4), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_153_check

def route6_154 : List (EndpointRoute 6 7) :=
    []

theorem route6_154_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((4, 4), (5, 5)))
      route6_154 = true := by
  decide +kernel

theorem classify6_154 :
    ∀ a ∈ afterPrefix 6 5 ((4, 4), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_154_check

def route6_155 : List (EndpointRoute 6 7) :=
    []

theorem route6_155_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((4, 5), (4, 5)))
      route6_155 = true := by
  decide +kernel

theorem classify6_155 :
    ∀ a ∈ afterPrefix 6 5 ((4, 5), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_155_check

def route6_156 : List (EndpointRoute 6 7) :=
    []

theorem route6_156_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((4, 5), (5, 5)))
      route6_156 = true := by
  decide +kernel

theorem classify6_156 :
    ∀ a ∈ afterPrefix 6 5 ((4, 5), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_156_check
end MostafaLeaf

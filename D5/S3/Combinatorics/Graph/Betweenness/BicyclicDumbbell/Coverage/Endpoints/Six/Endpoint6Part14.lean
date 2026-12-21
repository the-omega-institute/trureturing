/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part14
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

def route6_112 : List (EndpointRoute 6 7) :=
    []

theorem route6_112_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (4, 4)))
      route6_112 = true := by
  decide +kernel

theorem classify6_112 :
    ∀ a ∈ afterPrefix 6 5 ((2, 2), (4, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_112_check

def route6_113 : List (EndpointRoute 6 7) :=
    []

theorem route6_113_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (4, 5)))
      route6_113 = true := by
  decide +kernel

theorem classify6_113 :
    ∀ a ∈ afterPrefix 6 5 ((2, 2), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_113_check

def route6_114 : List (EndpointRoute 6 7) :=
    []

theorem route6_114_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (5, 5)))
      route6_114 = true := by
  decide +kernel

theorem classify6_114 :
    ∀ a ∈ afterPrefix 6 5 ((2, 2), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_114_check

def route6_115 : List (EndpointRoute 6 7) :=
    []

theorem route6_115_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (2, 3)))
      route6_115 = true := by
  decide +kernel

theorem classify6_115 :
    ∀ a ∈ afterPrefix 6 5 ((2, 3), (2, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_115_check

def route6_116 : List (EndpointRoute 6 7) :=
    []

theorem route6_116_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (2, 4)))
      route6_116 = true := by
  decide +kernel

theorem classify6_116 :
    ∀ a ∈ afterPrefix 6 5 ((2, 3), (2, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_116_check

def route6_117 : List (EndpointRoute 6 7) :=
    []

theorem route6_117_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (2, 5)))
      route6_117 = true := by
  decide +kernel

theorem classify6_117 :
    ∀ a ∈ afterPrefix 6 5 ((2, 3), (2, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_117_check

def route6_118 : List (EndpointRoute 6 7) :=
    []

theorem route6_118_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (3, 3)))
      route6_118 = true := by
  decide +kernel

theorem classify6_118 :
    ∀ a ∈ afterPrefix 6 5 ((2, 3), (3, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_118_check

def route6_119 : List (EndpointRoute 6 7) :=
    []

theorem route6_119_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (3, 4)))
      route6_119 = true := by
  decide +kernel

theorem classify6_119 :
    ∀ a ∈ afterPrefix 6 5 ((2, 3), (3, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_119_check
end MostafaLeaf

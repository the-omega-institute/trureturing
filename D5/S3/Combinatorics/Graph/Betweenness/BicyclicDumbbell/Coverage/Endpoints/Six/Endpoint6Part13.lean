/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part13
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

def route6_104 : List (EndpointRoute 6 7) :=
    []

theorem route6_104_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (4, 5)))
      route6_104 = true := by
  decide +kernel

theorem classify6_104 :
    ∀ a ∈ afterPrefix 6 5 ((1, 5), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_104_check

def route6_105 : List (EndpointRoute 6 7) :=
    []

theorem route6_105_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (5, 5)))
      route6_105 = true := by
  decide +kernel

theorem classify6_105 :
    ∀ a ∈ afterPrefix 6 5 ((1, 5), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_105_check

def route6_106 : List (EndpointRoute 6 7) :=
    []

theorem route6_106_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (2, 3)))
      route6_106 = true := by
  decide +kernel

theorem classify6_106 :
    ∀ a ∈ afterPrefix 6 5 ((2, 2), (2, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_106_check

def route6_107 : List (EndpointRoute 6 7) :=
    []

theorem route6_107_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (2, 4)))
      route6_107 = true := by
  decide +kernel

theorem classify6_107 :
    ∀ a ∈ afterPrefix 6 5 ((2, 2), (2, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_107_check

def route6_108 : List (EndpointRoute 6 7) :=
    []

theorem route6_108_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (2, 5)))
      route6_108 = true := by
  decide +kernel

theorem classify6_108 :
    ∀ a ∈ afterPrefix 6 5 ((2, 2), (2, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_108_check

def route6_109 : List (EndpointRoute 6 7) :=
    []

theorem route6_109_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (3, 3)))
      route6_109 = true := by
  decide +kernel

theorem classify6_109 :
    ∀ a ∈ afterPrefix 6 5 ((2, 2), (3, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_109_check

def route6_110 : List (EndpointRoute 6 7) :=
    []

theorem route6_110_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (3, 4)))
      route6_110 = true := by
  decide +kernel

theorem classify6_110 :
    ∀ a ∈ afterPrefix 6 5 ((2, 2), (3, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_110_check

def route6_111 : List (EndpointRoute 6 7) :=
    []

theorem route6_111_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (3, 5)))
      route6_111 = true := by
  decide +kernel

theorem classify6_111 :
    ∀ a ∈ afterPrefix 6 5 ((2, 2), (3, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_111_check
end MostafaLeaf

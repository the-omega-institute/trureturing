/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part17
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

def route6_136 : List (EndpointRoute 6 7) :=
    []

theorem route6_136_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 5), (4, 4)))
      route6_136 = true := by
  decide +kernel

theorem classify6_136 :
    ∀ a ∈ afterPrefix 6 5 ((2, 5), (4, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_136_check

def route6_137 : List (EndpointRoute 6 7) :=
    []

theorem route6_137_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 5), (4, 5)))
      route6_137 = true := by
  decide +kernel

theorem classify6_137 :
    ∀ a ∈ afterPrefix 6 5 ((2, 5), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_137_check

def route6_138 : List (EndpointRoute 6 7) :=
    []

theorem route6_138_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 5), (5, 5)))
      route6_138 = true := by
  decide +kernel

theorem classify6_138 :
    ∀ a ∈ afterPrefix 6 5 ((2, 5), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_138_check

def route6_139 : List (EndpointRoute 6 7) :=
    []

theorem route6_139_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 3), (3, 4)))
      route6_139 = true := by
  decide +kernel

theorem classify6_139 :
    ∀ a ∈ afterPrefix 6 5 ((3, 3), (3, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_139_check

def route6_140 : List (EndpointRoute 6 7) :=
    []

theorem route6_140_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 3), (3, 5)))
      route6_140 = true := by
  decide +kernel

theorem classify6_140 :
    ∀ a ∈ afterPrefix 6 5 ((3, 3), (3, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_140_check

def route6_141 : List (EndpointRoute 6 7) :=
    []

theorem route6_141_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 3), (4, 4)))
      route6_141 = true := by
  decide +kernel

theorem classify6_141 :
    ∀ a ∈ afterPrefix 6 5 ((3, 3), (4, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_141_check

def route6_142 : List (EndpointRoute 6 7) :=
    []

theorem route6_142_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 3), (4, 5)))
      route6_142 = true := by
  decide +kernel

theorem classify6_142 :
    ∀ a ∈ afterPrefix 6 5 ((3, 3), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_142_check

def route6_143 : List (EndpointRoute 6 7) :=
    []

theorem route6_143_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 3), (5, 5)))
      route6_143 = true := by
  decide +kernel

theorem classify6_143 :
    ∀ a ∈ afterPrefix 6 5 ((3, 3), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_143_check
end MostafaLeaf

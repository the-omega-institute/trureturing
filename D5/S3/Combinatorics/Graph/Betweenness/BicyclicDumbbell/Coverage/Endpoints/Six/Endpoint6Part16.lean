/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part16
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

def route6_128 : List (EndpointRoute 6 7) :=
    []

theorem route6_128_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (3, 5)))
      route6_128 = true := by
  decide +kernel

theorem classify6_128 :
    ∀ a ∈ afterPrefix 6 5 ((2, 4), (3, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_128_check

def route6_129 : List (EndpointRoute 6 7) :=
    []

theorem route6_129_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (4, 4)))
      route6_129 = true := by
  decide +kernel

theorem classify6_129 :
    ∀ a ∈ afterPrefix 6 5 ((2, 4), (4, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_129_check

def route6_130 : List (EndpointRoute 6 7) :=
    []

theorem route6_130_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (4, 5)))
      route6_130 = true := by
  decide +kernel

theorem classify6_130 :
    ∀ a ∈ afterPrefix 6 5 ((2, 4), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_130_check

def route6_131 : List (EndpointRoute 6 7) :=
    []

theorem route6_131_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (5, 5)))
      route6_131 = true := by
  decide +kernel

theorem classify6_131 :
    ∀ a ∈ afterPrefix 6 5 ((2, 4), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_131_check

def route6_132 : List (EndpointRoute 6 7) :=
    []

theorem route6_132_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 5), (2, 5)))
      route6_132 = true := by
  decide +kernel

theorem classify6_132 :
    ∀ a ∈ afterPrefix 6 5 ((2, 5), (2, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_132_check

def route6_133 : List (EndpointRoute 6 7) :=
    []

theorem route6_133_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 5), (3, 3)))
      route6_133 = true := by
  decide +kernel

theorem classify6_133 :
    ∀ a ∈ afterPrefix 6 5 ((2, 5), (3, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_133_check

def route6_134 : List (EndpointRoute 6 7) :=
    []

theorem route6_134_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 5), (3, 4)))
      route6_134 = true := by
  decide +kernel

theorem classify6_134 :
    ∀ a ∈ afterPrefix 6 5 ((2, 5), (3, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_134_check

def route6_135 : List (EndpointRoute 6 7) :=
    []

theorem route6_135_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 5), (3, 5)))
      route6_135 = true := by
  decide +kernel

theorem classify6_135 :
    ∀ a ∈ afterPrefix 6 5 ((2, 5), (3, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_135_check
end MostafaLeaf

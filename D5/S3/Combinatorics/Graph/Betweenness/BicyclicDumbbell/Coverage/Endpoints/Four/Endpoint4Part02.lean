/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Four/Endpoint4Part02
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify routes for a partition of the subdivision endpoint arrays. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.EndpointData4
namespace MostafaLeaf

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def route4_16 : List (EndpointRoute 4 5) :=
    []

theorem route4_16_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 3), (2, 3)))
      route4_16 = true := by
  decide +kernel

theorem classify4_16 :
    ∀ a ∈ afterPrefix 4 3 ((0, 3), (2, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_16_check

def route4_17 : List (EndpointRoute 4 5) :=
    []

theorem route4_17_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 3), (3, 3)))
      route4_17 = true := by
  decide +kernel

theorem classify4_17 :
    ∀ a ∈ afterPrefix 4 3 ((0, 3), (3, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_17_check

def route4_18 : List (EndpointRoute 4 5) :=
    []

theorem route4_18_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 1), (1, 2)))
      route4_18 = true := by
  decide +kernel

theorem classify4_18 :
    ∀ a ∈ afterPrefix 4 3 ((1, 1), (1, 2)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_18_check

def route4_19 : List (EndpointRoute 4 5) :=
    []

theorem route4_19_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 1), (1, 3)))
      route4_19 = true := by
  decide +kernel

theorem classify4_19 :
    ∀ a ∈ afterPrefix 4 3 ((1, 1), (1, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_19_check

def route4_20 : List (EndpointRoute 4 5) :=
    []

theorem route4_20_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 1), (2, 2)))
      route4_20 = true := by
  decide +kernel

theorem classify4_20 :
    ∀ a ∈ afterPrefix 4 3 ((1, 1), (2, 2)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_20_check

def route4_21 : List (EndpointRoute 4 5) :=
    []

theorem route4_21_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 1), (2, 3)))
      route4_21 = true := by
  decide +kernel

theorem classify4_21 :
    ∀ a ∈ afterPrefix 4 3 ((1, 1), (2, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_21_check

def route4_22 : List (EndpointRoute 4 5) :=
    []

theorem route4_22_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 1), (3, 3)))
      route4_22 = true := by
  decide +kernel

theorem classify4_22 :
    ∀ a ∈ afterPrefix 4 3 ((1, 1), (3, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_22_check

def route4_23 : List (EndpointRoute 4 5) :=
    []

theorem route4_23_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 2), (1, 2)))
      route4_23 = true := by
  decide +kernel

theorem classify4_23 :
    ∀ a ∈ afterPrefix 4 3 ((1, 2), (1, 2)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_23_check
end MostafaLeaf

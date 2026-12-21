/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Four/Endpoint4Part03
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

def route4_24 : List (EndpointRoute 4 5) :=
    []

theorem route4_24_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 2), (1, 3)))
      route4_24 = true := by
  decide +kernel

theorem classify4_24 :
    ∀ a ∈ afterPrefix 4 3 ((1, 2), (1, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_24_check

def route4_25 : List (EndpointRoute 4 5) :=
    []

theorem route4_25_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 2), (2, 2)))
      route4_25 = true := by
  decide +kernel

theorem classify4_25 :
    ∀ a ∈ afterPrefix 4 3 ((1, 2), (2, 2)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_25_check

def route4_26 : List (EndpointRoute 4 5) :=
    []

theorem route4_26_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 2), (2, 3)))
      route4_26 = true := by
  decide +kernel

theorem classify4_26 :
    ∀ a ∈ afterPrefix 4 3 ((1, 2), (2, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_26_check

def route4_27 : List (EndpointRoute 4 5) :=
    []

theorem route4_27_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 2), (3, 3)))
      route4_27 = true := by
  decide +kernel

theorem classify4_27 :
    ∀ a ∈ afterPrefix 4 3 ((1, 2), (3, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_27_check

def route4_28 : List (EndpointRoute 4 5) :=
    []

theorem route4_28_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 3), (1, 3)))
      route4_28 = true := by
  decide +kernel

theorem classify4_28 :
    ∀ a ∈ afterPrefix 4 3 ((1, 3), (1, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_28_check

def route4_29 : List (EndpointRoute 4 5) :=
    []

theorem route4_29_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 3), (2, 2)))
      route4_29 = true := by
  decide +kernel

theorem classify4_29 :
    ∀ a ∈ afterPrefix 4 3 ((1, 3), (2, 2)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_29_check

def route4_30 : List (EndpointRoute 4 5) :=
    []

theorem route4_30_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 3), (2, 3)))
      route4_30 = true := by
  decide +kernel

theorem classify4_30 :
    ∀ a ∈ afterPrefix 4 3 ((1, 3), (2, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_30_check

def route4_31 : List (EndpointRoute 4 5) :=
    []

theorem route4_31_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 3), (3, 3)))
      route4_31 = true := by
  decide +kernel

theorem classify4_31 :
    ∀ a ∈ afterPrefix 4 3 ((1, 3), (3, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_31_check
end MostafaLeaf

/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Four/Endpoint4Part04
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

def route4_32 : List (EndpointRoute 4 5) :=
    []

theorem route4_32_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((2, 2), (2, 3)))
      route4_32 = true := by
  decide +kernel

theorem classify4_32 :
    ∀ a ∈ afterPrefix 4 3 ((2, 2), (2, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_32_check

def route4_33 : List (EndpointRoute 4 5) :=
    []

theorem route4_33_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((2, 2), (3, 3)))
      route4_33 = true := by
  decide +kernel

theorem classify4_33 :
    ∀ a ∈ afterPrefix 4 3 ((2, 2), (3, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_33_check

def route4_34 : List (EndpointRoute 4 5) :=
    []

theorem route4_34_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((2, 3), (2, 3)))
      route4_34 = true := by
  decide +kernel

theorem classify4_34 :
    ∀ a ∈ afterPrefix 4 3 ((2, 3), (2, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_34_check

def route4_35 : List (EndpointRoute 4 5) :=
    []

theorem route4_35_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((2, 3), (3, 3)))
      route4_35 = true := by
  decide +kernel

theorem classify4_35 :
    ∀ a ∈ afterPrefix 4 3 ((2, 3), (3, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_35_check
end MostafaLeaf

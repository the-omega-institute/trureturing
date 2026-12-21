/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part00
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

def route6_0 : List (EndpointRoute 6 7) :=
    [.cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3]

theorem route6_0_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (2, 2)))
      route6_0 = true := by
  decide +kernel

theorem classify6_0 :
    ∀ a ∈ afterPrefix 6 5 ((0, 1), (2, 2)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_0_check

def route6_1 : List (EndpointRoute 6 7) :=
    [.cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3]

theorem route6_1_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (2, 3)))
      route6_1 = true := by
  decide +kernel

theorem classify6_1 :
    ∀ a ∈ afterPrefix 6 5 ((0, 1), (2, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_1_check

def route6_2 : List (EndpointRoute 6 7) :=
    [.cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3]

theorem route6_2_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (2, 4)))
      route6_2 = true := by
  decide +kernel

theorem classify6_2 :
    ∀ a ∈ afterPrefix 6 5 ((0, 1), (2, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_2_check

def route6_3 : List (EndpointRoute 6 7) :=
    [.cut 3,
    .cut 3]

theorem route6_3_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (2, 5)))
      route6_3 = true := by
  decide +kernel

theorem classify6_3 :
    ∀ a ∈ afterPrefix 6 5 ((0, 1), (2, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_3_check

def route6_4 : List (EndpointRoute 6 7) :=
    []

theorem route6_4_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (3, 3)))
      route6_4 = true := by
  decide +kernel

theorem classify6_4 :
    ∀ a ∈ afterPrefix 6 5 ((0, 1), (3, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_4_check

def route6_5 : List (EndpointRoute 6 7) :=
    []

theorem route6_5_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (3, 4)))
      route6_5 = true := by
  decide +kernel

theorem classify6_5 :
    ∀ a ∈ afterPrefix 6 5 ((0, 1), (3, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_5_check

def route6_6 : List (EndpointRoute 6 7) :=
    []

theorem route6_6_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (3, 5)))
      route6_6 = true := by
  decide +kernel

theorem classify6_6 :
    ∀ a ∈ afterPrefix 6 5 ((0, 1), (3, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_6_check

def route6_7 : List (EndpointRoute 6 7) :=
    []

theorem route6_7_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (4, 4)))
      route6_7 = true := by
  decide +kernel

theorem classify6_7 :
    ∀ a ∈ afterPrefix 6 5 ((0, 1), (4, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_7_check
end MostafaLeaf

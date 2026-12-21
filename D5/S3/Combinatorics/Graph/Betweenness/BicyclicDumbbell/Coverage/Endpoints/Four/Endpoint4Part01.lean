/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Four/Endpoint4Part01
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

def route4_8 : List (EndpointRoute 4 5) :=
    [.cut 5]

theorem route4_8_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 2), (1, 3)))
      route4_8 = true := by
  decide +kernel

theorem classify4_8 :
    ∀ a ∈ afterPrefix 4 3 ((0, 2), (1, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_8_check

def route4_9 : List (EndpointRoute 4 5) :=
    []

theorem route4_9_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 2), (2, 2)))
      route4_9 = true := by
  decide +kernel

theorem classify4_9 :
    ∀ a ∈ afterPrefix 4 3 ((0, 2), (2, 2)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_9_check

def route4_10 : List (EndpointRoute 4 5) :=
    []

theorem route4_10_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 2), (2, 3)))
      route4_10 = true := by
  decide +kernel

theorem classify4_10 :
    ∀ a ∈ afterPrefix 4 3 ((0, 2), (2, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_10_check

def route4_11 : List (EndpointRoute 4 5) :=
    []

theorem route4_11_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 2), (3, 3)))
      route4_11 = true := by
  decide +kernel

theorem classify4_11 :
    ∀ a ∈ afterPrefix 4 3 ((0, 2), (3, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_11_check

def route4_12 : List (EndpointRoute 4 5) :=
    [.cut 6,
    .move 0 ((Equiv.refl _).trans (Equiv.swap 1 3)) ((((Equiv.refl _).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 1 2)) [false, true, true, true, false],
    .move 1 (((Equiv.refl _).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 1)) ((((Equiv.refl _).trans (Equiv.swap 1 2)).trans (Equiv.swap 1 4)).trans (Equiv.swap 3 1)) [false, true, true, false, false]]

theorem route4_12_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 3), (1, 1)))
      route4_12 = true := by
  decide +kernel

theorem classify4_12 :
    ∀ a ∈ afterPrefix 4 3 ((0, 3), (1, 1)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_12_check

def route4_13 : List (EndpointRoute 4 5) :=
    [.cut 6,
    .move 2 (((Equiv.refl _).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 1)) (((Equiv.refl _).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 4)) [false, true, true, false, false],
    .move 0 (((Equiv.refl _).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 1)) (((Equiv.refl _).trans (Equiv.swap 1 2)).trans (Equiv.swap 1 3)) [false, true, true, false, false]]

theorem route4_13_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 3), (1, 2)))
      route4_13 = true := by
  decide +kernel

theorem classify4_13 :
    ∀ a ∈ afterPrefix 4 3 ((0, 3), (1, 2)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_13_check

def route4_14 : List (EndpointRoute 4 5) :=
    []

theorem route4_14_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 3), (1, 3)))
      route4_14 = true := by
  decide +kernel

theorem classify4_14 :
    ∀ a ∈ afterPrefix 4 3 ((0, 3), (1, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_14_check

def route4_15 : List (EndpointRoute 4 5) :=
    []

theorem route4_15_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 3), (2, 2)))
      route4_15 = true := by
  decide +kernel

theorem classify4_15 :
    ∀ a ∈ afterPrefix 4 3 ((0, 3), (2, 2)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_15_check
end MostafaLeaf

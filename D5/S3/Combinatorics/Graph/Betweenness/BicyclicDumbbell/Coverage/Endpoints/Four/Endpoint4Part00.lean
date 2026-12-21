/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Four/Endpoint4Part00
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

def route4_0 : List (EndpointRoute 4 5) :=
    [.cut 3,
    .cut 3]

theorem route4_0_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 1), (1, 1)))
      route4_0 = true := by
  decide +kernel

theorem classify4_0 :
    ∀ a ∈ afterPrefix 4 3 ((0, 1), (1, 1)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_0_check

def route4_1 : List (EndpointRoute 4 5) :=
    [.move 0 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false],
    .move 1 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false],
    .move 2 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false]]

theorem route4_1_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 1), (1, 2)))
      route4_1 = true := by
  decide +kernel

theorem classify4_1 :
    ∀ a ∈ afterPrefix 4 3 ((0, 1), (1, 2)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_1_check

def route4_2 : List (EndpointRoute 4 5) :=
    [.move 0 ((Equiv.refl _).trans (Equiv.swap 2 3)) ((Equiv.refl _).trans (Equiv.swap 3 4)) [false, false, false, true, false]]

theorem route4_2_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 1), (1, 3)))
      route4_2 = true := by
  decide +kernel

theorem classify4_2 :
    ∀ a ∈ afterPrefix 4 3 ((0, 1), (1, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_2_check

def route4_3 : List (EndpointRoute 4 5) :=
    []

theorem route4_3_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 1), (2, 2)))
      route4_3 = true := by
  decide +kernel

theorem classify4_3 :
    ∀ a ∈ afterPrefix 4 3 ((0, 1), (2, 2)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_3_check

def route4_4 : List (EndpointRoute 4 5) :=
    []

theorem route4_4_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 1), (2, 3)))
      route4_4 = true := by
  decide +kernel

theorem classify4_4 :
    ∀ a ∈ afterPrefix 4 3 ((0, 1), (2, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_4_check

def route4_5 : List (EndpointRoute 4 5) :=
    []

theorem route4_5_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 1), (3, 3)))
      route4_5 = true := by
  decide +kernel

theorem classify4_5 :
    ∀ a ∈ afterPrefix 4 3 ((0, 1), (3, 3)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_5_check

def route4_6 : List (EndpointRoute 4 5) :=
    [.move 1 ((Equiv.refl _).trans (Equiv.swap 1 2)) (((Equiv.refl _).trans (Equiv.swap 1 2)).trans (Equiv.swap 1 3)) [false, true, false, false, false],
    .cut 5,
    .move 0 (((Equiv.refl _).trans (Equiv.swap 1 2)).trans (Equiv.swap 1 3)) ((((Equiv.refl _).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 1 2)) [false, false, false, true, false]]

theorem route4_6_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 2), (1, 1)))
      route4_6 = true := by
  decide +kernel

theorem classify4_6 :
    ∀ a ∈ afterPrefix 4 3 ((0, 2), (1, 1)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_6_check

def route4_7 : List (EndpointRoute 4 5) :=
    [.move 0 ((Equiv.refl _).trans (Equiv.swap 1 2)) (Equiv.refl _) [false, true, true, false, false],
    .move 2 ((Equiv.refl _).trans (Equiv.swap 1 2)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) [false, true, false, false, false]]

theorem route4_7_check :
    pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 2), (1, 2)))
      route4_7 = true := by
  decide +kernel

theorem classify4_7 :
    ∀ a ∈ afterPrefix 4 3 ((0, 2), (1, 2)), EndpointClassified families4 a :=
  endpointRoutes_sound route4_7_check
end MostafaLeaf

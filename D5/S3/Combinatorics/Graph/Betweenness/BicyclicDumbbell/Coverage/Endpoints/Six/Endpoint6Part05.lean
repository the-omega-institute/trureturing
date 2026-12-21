/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part05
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

def route6_40 : List (EndpointRoute 6 7) :=
    [.cut 12,
    .move 1 ((Equiv.refl _).trans (Equiv.swap 2 4)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) [false, false, true, true, false, false, false],
    .move 0 ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 3)) ((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)) [false, false, false, true, true, true, false],
    .cut 23,
    .cut 23,
    .cut 27,
    .move 1 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) ((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 2)) [false, false, false, true, true, false, false],
    .move 0 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 6)) [false, false, true, false, false, true, false],
    .cut 12,
    .move 0 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) [false, false, true, false, false, false, false],
    .move 0 ((Equiv.refl _).trans (Equiv.swap 2 4)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) [false, false, true, true, true, false, false],
    .move 2 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) (((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 2)) [false, false, false, true, true, false, false],
    .move 1 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) ((Equiv.refl _).trans (Equiv.swap 2 3)) [false, false, true, false, false, false, false],
    .move 2 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) ((Equiv.refl _).trans (Equiv.swap 2 3)) [false, false, true, false, false, false, false],
    .move 0 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) (((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 5 2)) [false, false, false, true, true, false, false],
    .move 2 ((Equiv.refl _).trans (Equiv.swap 2 4)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 6)) [false, false, true, true, false, false, false],
    .move 0 ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5)) ((Equiv.refl _).trans (Equiv.swap 5 6)) [false, false, true, false, false, true, false],
    .cut 27]

theorem route6_40_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (1, 4)))
      route6_40 = true := by
  decide +kernel

theorem classify6_40 :
    ∀ a ∈ afterPrefix 6 5 ((0, 4), (1, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_40_check

def route6_41 : List (EndpointRoute 6 7) :=
    [.cut 12,
    .cut 12,
    .cut 29,
    .move 3 ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 3)) ((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)) [false, false, false, true, true, true, false],
    .cut 17,
    .cut 29,
    .move 4 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) ((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 2)) [false, false, false, true, true, false, false],
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)) (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 2 3)) [false, false, true, true, true, true, false],
    .move 4 ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 3)) ((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)) [false, false, false, true, true, false, false],
    .cut 17,
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 3)) ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 6)) [false, false, true, true, true, true, false],
    .cut 12,
    .cut 12,
    .cut 29,
    .move 5 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) (((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 2)) [false, false, false, true, true, false, false],
    .move 5 ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 3)) ((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 2)) [false, false, false, true, true, true, true],
    .cut 17,
    .cut 29,
    .move 7 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) (((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)).trans (Equiv.swap 2 6)) [false, false, true, true, true, true, false],
    .move 3 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) (((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 5 2)) [false, false, false, true, true, false, false],
    .move 8 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)).trans (Equiv.swap 2 6)) [false, false, true, true, true, true, false],
    .cut 17,
    .move 7 ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 3)) (((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 3)).trans (Equiv.swap 2 4)) [false, false, true, true, true, true, true],
    .move 6 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) ((Equiv.refl _).trans (Equiv.swap 5 6)) [false, false, true, true, true, true, false],
    .move 6 (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 2)) (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 5 6)) [false, false, true, true, true, true, false]]

theorem route6_41_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (1, 5)))
      route6_41 = true := by
  decide +kernel

theorem classify6_41 :
    ∀ a ∈ afterPrefix 6 5 ((0, 4), (1, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_41_check

def route6_42 : List (EndpointRoute 6 7) :=
    []

theorem route6_42_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (2, 2)))
      route6_42 = true := by
  decide +kernel

theorem classify6_42 :
    ∀ a ∈ afterPrefix 6 5 ((0, 4), (2, 2)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_42_check

def route6_43 : List (EndpointRoute 6 7) :=
    []

theorem route6_43_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (2, 3)))
      route6_43 = true := by
  decide +kernel

theorem classify6_43 :
    ∀ a ∈ afterPrefix 6 5 ((0, 4), (2, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_43_check

def route6_44 : List (EndpointRoute 6 7) :=
    []

theorem route6_44_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (2, 4)))
      route6_44 = true := by
  decide +kernel

theorem classify6_44 :
    ∀ a ∈ afterPrefix 6 5 ((0, 4), (2, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_44_check

def route6_45 : List (EndpointRoute 6 7) :=
    []

theorem route6_45_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (2, 5)))
      route6_45 = true := by
  decide +kernel

theorem classify6_45 :
    ∀ a ∈ afterPrefix 6 5 ((0, 4), (2, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_45_check

def route6_46 : List (EndpointRoute 6 7) :=
    []

theorem route6_46_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (3, 3)))
      route6_46 = true := by
  decide +kernel

theorem classify6_46 :
    ∀ a ∈ afterPrefix 6 5 ((0, 4), (3, 3)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_46_check

def route6_47 : List (EndpointRoute 6 7) :=
    []

theorem route6_47_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (3, 4)))
      route6_47 = true := by
  decide +kernel

theorem classify6_47 :
    ∀ a ∈ afterPrefix 6 5 ((0, 4), (3, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_47_check
end MostafaLeaf

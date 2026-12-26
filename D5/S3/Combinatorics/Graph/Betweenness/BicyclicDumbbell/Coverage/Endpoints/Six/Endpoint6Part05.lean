/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part05
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Provide literal routes and proof terms for a partition of the subdivision endpoint arrays. -/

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

macro "replayMostafaClassify6_40" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 4), (1, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (1, 4)))
              route6_40 = true
        from Eq.refl true)
  )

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

macro "replayMostafaClassify6_41" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 4), (1, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (1, 5)))
              route6_41 = true
        from Eq.refl true)
  )

def route6_42 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_42" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 4), (2, 2)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (2, 2)))
              route6_42 = true
        from Eq.refl true)
  )

def route6_43 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_43" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 4), (2, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (2, 3)))
              route6_43 = true
        from Eq.refl true)
  )

def route6_44 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_44" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 4), (2, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (2, 4)))
              route6_44 = true
        from Eq.refl true)
  )

def route6_45 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_45" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 4), (2, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (2, 5)))
              route6_45 = true
        from Eq.refl true)
  )

def route6_46 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_46" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 4), (3, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (3, 3)))
              route6_46 = true
        from Eq.refl true)
  )

def route6_47 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_47" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 4), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (3, 4)))
              route6_47 = true
        from Eq.refl true)
  )
end MostafaLeaf

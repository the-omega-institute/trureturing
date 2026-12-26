/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part04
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

def route6_32 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_32" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 3), (3, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 3), (3, 3)))
              route6_32 = true
        from Eq.refl true)
  )

def route6_33 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_33" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 3), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 3), (3, 4)))
              route6_33 = true
        from Eq.refl true)
  )

def route6_34 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_34" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 3), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 3), (3, 5)))
              route6_34 = true
        from Eq.refl true)
  )

def route6_35 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_35" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 3), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 3), (4, 4)))
              route6_35 = true
        from Eq.refl true)
  )

def route6_36 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_36" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 3), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 3), (4, 5)))
              route6_36 = true
        from Eq.refl true)
  )

def route6_37 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_37" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 3), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 3), (5, 5)))
              route6_37 = true
        from Eq.refl true)
  )

def route6_38 : List (EndpointRoute 6 7) :=
    [.cut 6,
    .cut 6,
    .cut 6,
    .cut 6,
    .cut 6,
    .cut 6,
    .move 6 (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 3 4)) ((Equiv.refl _).trans (Equiv.swap 0 1)) [false, false, false, false, true, false, false],
    .cut 17,
    .move 7 ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5)) (((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3)) [false, false, false, false, false, false, true],
    .move 4 ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5)) (((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 6)) [false, false, true, false, false, false, false],
    .move 3 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) [false, false, true, true, false, false, false],
    .move 5 ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5)) (((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 5 4)) [false, false, true, false, false, true, true],
    .cut 17,
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 3)) [false, false, false, false, false, false, false],
    .move 6 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) [false, false, true, true, false, false, false],
    .move 8 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 6)).trans (Equiv.swap 5 3)) [false, false, true, false, false, false, false],
    .cut 17,
    .cut 23,
    .cut 23,
    .move 4 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)) [false, false, true, true, false, false, false],
    .move 3 ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5)) (((Equiv.refl _).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 3)) [false, false, true, false, false, true, false],
    .move 5 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) ((Equiv.refl _).trans (Equiv.swap 3 4)) [false, false, true, true, false, false, false],
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)) (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 4 6)) [false, false, false, false, false, true, false],
    .cut 17,
    .move 7 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) [false, false, true, true, false, false, false]]

macro "replayMostafaClassify6_38" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 4), (1, 2)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (1, 2)))
              route6_38 = true
        from Eq.refl true)
  )

def route6_39 : List (EndpointRoute 6 7) :=
    [.move 4 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 6)) [false, false, true, false, true, false, false],
    .cut 17,
    .move 6 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 2 3)) [false, false, false, false, false, true, false],
    .cut 10,
    .move 4 ((Equiv.refl _).trans (Equiv.swap 2 4)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) [false, false, true, true, false, false, false],
    .move 6 (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 6)) [false, false, false, false, false, true, false],
    .cut 10,
    .cut 10,
    .cut 27,
    .move 3 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 6)).trans (Equiv.swap 2 5)).trans (Equiv.swap 2 3)) [false, false, true, false, false, true, false],
    .cut 17,
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) ((Equiv.refl _).trans (Equiv.swap 0 1)) [false, false, true, true, true, false, false],
    .cut 17,
    .move 7 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3)) [false, false, false, false, true, true, true],
    .move 6 ((Equiv.refl _).trans (Equiv.swap 2 4)) (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) [false, false, true, true, true, false, false],
    .move 3 ((Equiv.refl _).trans (Equiv.swap 2 4)) (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) [false, false, true, true, true, false, false],
    .move 8 ((Equiv.refl _).trans (Equiv.swap 2 4)) ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 2)) [false, false, true, false, true, false, false],
    .move 5 (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3)) [false, false, true, false, true, true, true],
    .cut 17,
    .cut 10,
    .move 7 ((Equiv.refl _).trans (Equiv.swap 2 4)) (((Equiv.refl _).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 6)) [false, false, true, true, false, false, false],
    .cut 10,
    .move 5 ((Equiv.refl _).trans (Equiv.swap 2 4)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 6)) [false, false, true, true, false, false, false],
    .cut 10,
    .cut 27]

macro "replayMostafaClassify6_39" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 4), (1, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (1, 3)))
              route6_39 = true
        from Eq.refl true)
  )
end MostafaLeaf

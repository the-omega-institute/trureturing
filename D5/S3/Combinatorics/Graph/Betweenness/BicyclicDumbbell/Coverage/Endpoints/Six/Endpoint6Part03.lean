/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part03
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

def route6_24 : List (EndpointRoute 6 7) :=
    [.cut 6,
    .cut 6,
    .cut 6,
    .cut 6,
    .cut 6,
    .cut 6,
    .cut 15,
    .cut 15,
    .move 3 ((Equiv.refl _).trans (Equiv.swap 2 3)) ((Equiv.refl _).trans (Equiv.swap 3 4)) [false, false, true, false, false, false, false],
    .move 4 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 5)) (((Equiv.refl _).trans (Equiv.swap 3 4)).trans (Equiv.swap 5 6)) [false, false, true, false, false, false, false],
    .move 5 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 5)) ((Equiv.refl _).trans (Equiv.swap 3 4)) [false, false, true, false, false, true, true],
    .move 4 ((Equiv.refl _).trans (Equiv.swap 2 3)) ((Equiv.refl _).trans (Equiv.swap 3 4)) [false, false, true, false, false, false, false],
    .move 5 ((Equiv.refl _).trans (Equiv.swap 2 3)) ((Equiv.refl _).trans (Equiv.swap 3 4)) [false, false, true, false, false, false, false],
    .move 3 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 5)) (((Equiv.refl _).trans (Equiv.swap 3 4)).trans (Equiv.swap 5 6)) [false, false, true, false, false, true, false],
    .cut 9,
    .move 6 ((Equiv.refl _).trans (Equiv.swap 0 1)) ((Equiv.refl _).trans (Equiv.swap 0 1)) [false, false, false, false, false, false, false],
    .move 7 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 5)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) [false, false, false, false, false, false, true],
    .cut 9,
    .cut 9,
    .move 6 ((Equiv.refl _).trans (Equiv.swap 2 3)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) [false, false, false, false, false, false, false],
    .move 8 ((Equiv.refl _).trans (Equiv.swap 2 3)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) [false, false, false, false, false, false, false],
    .move 6 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 5)) ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 3)) [false, false, false, false, false, false, false],
    .cut 9,
    .move 7 ((Equiv.refl _).trans (Equiv.swap 2 3)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) [false, false, false, false, false, false, false],
    .move 6 (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 4 5)) (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 4 5)) [false, false, false, false, false, false, false]]

macro "replayMostafaClassify6_24" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 3), (1, 2)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 3), (1, 2)))
              route6_24 = true
        from Eq.refl true)
  )

def route6_25 : List (EndpointRoute 6 7) :=
    [.cut 15,
    .cut 15,
    .move 1 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) [false, false, false, true, false, false, false],
    .cut 20,
    .move 0 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)) ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 6)) [false, false, false, true, true, true, false],
    .cut 27,
    .move 0 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 6)) [false, false, false, false, false, true, false],
    .move 1 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 6)).trans (Equiv.swap 5 2)) [false, false, false, true, true, false, false],
    .move 0 ((Equiv.refl _).trans (Equiv.swap 2 3)) (Equiv.refl _) [false, false, true, false, false, false, false],
    .move 1 ((Equiv.refl _).trans (Equiv.swap 2 3)) (Equiv.refl _) [false, false, true, false, false, false, false],
    .move 2 ((Equiv.refl _).trans (Equiv.swap 2 3)) (Equiv.refl _) [false, false, true, false, false, false, false],
    .move 0 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 5)) ((Equiv.refl _).trans (Equiv.swap 5 6)) [false, false, true, false, false, true, false],
    .cut 20,
    .move 0 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) [false, false, false, true, true, false, false],
    .move 2 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 6)) [false, false, false, true, true, false, false],
    .move 2 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 6)) [false, false, false, true, false, false, false],
    .move 0 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) ((Equiv.refl _).trans (Equiv.swap 2 5)) [false, false, false, true, true, false, false],
    .cut 27]

macro "replayMostafaClassify6_25" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 3), (1, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 3), (1, 3)))
              route6_25 = true
        from Eq.refl true)
  )

def route6_26 : List (EndpointRoute 6 7) :=
    [.move 4 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) [false, false, false, true, false, false, false],
    .cut 18,
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 2 3)) [false, false, false, false, false, true, false],
    .cut 9,
    .move 4 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 6)) [false, false, false, false, true, false, false],
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 6)) [false, false, false, false, false, true, false],
    .cut 9,
    .cut 9,
    .cut 27,
    .move 3 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 6)) [false, false, false, false, false, true, false],
    .cut 18,
    .move 6 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) (Equiv.refl _) [false, false, true, true, true, false, false],
    .cut 18,
    .move 7 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) (((Equiv.refl _).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 6)) [false, false, true, true, false, false, false],
    .move 6 (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)) ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) [false, false, true, true, true, false, false],
    .move 3 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) [false, false, false, true, true, false, false],
    .move 8 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) ((((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)).trans (Equiv.swap 4 6)) [false, false, true, false, true, false, false],
    .move 5 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 6)) [false, false, false, true, false, false, false],
    .cut 18,
    .cut 9,
    .move 7 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3)) [false, false, false, false, true, true, true],
    .cut 9,
    .move 5 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3)) [false, false, false, false, true, true, true],
    .cut 9,
    .cut 27]

macro "replayMostafaClassify6_26" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 3), (1, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 3), (1, 4)))
              route6_26 = true
        from Eq.refl true)
  )

def route6_27 : List (EndpointRoute 6 7) :=
    [.cut 29,
    .move 6 (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 2 3)) [false, false, true, true, false, true, false],
    .move 4 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 6)).trans (Equiv.swap 5 2)) [false, false, false, true, true, false, false],
    .cut 9,
    .cut 9,
    .cut 29,
    .move 3 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 6)).trans (Equiv.swap 2 3)) [false, false, false, false, true, true, false],
    .cut 20,
    .cut 9,
    .move 6 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)) ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 6)) [false, false, false, false, true, true, false],
    .move 4 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)).trans (Equiv.swap 2 6)) [false, false, false, false, true, false, false],
    .cut 29,
    .move 7 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) (((Equiv.refl _).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 6)) [false, false, true, true, true, true, false],
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) ((Equiv.refl _).trans (Equiv.swap 5 6)) [false, false, true, true, true, true, false],
    .cut 29,
    .move 5 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 6)) [false, false, false, true, true, false, false],
    .move 8 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) (((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 6)) [false, false, true, false, true, true, false],
    .move 3 ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)) [false, false, false, true, true, false, false],
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) [false, false, true, true, true, false, false],
    .cut 9,
    .cut 20,
    .cut 9,
    .move 5 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)) ((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 2)) [false, false, false, false, true, true, true],
    .cut 9,
    .move 7 (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 3)).trans (Equiv.swap 2 4)) [false, false, false, false, true, true, true]]

macro "replayMostafaClassify6_27" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 3), (1, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 3), (1, 5)))
              route6_27 = true
        from Eq.refl true)
  )

def route6_28 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_28" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 3), (2, 2)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 3), (2, 2)))
              route6_28 = true
        from Eq.refl true)
  )

def route6_29 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_29" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 3), (2, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 3), (2, 3)))
              route6_29 = true
        from Eq.refl true)
  )

def route6_30 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_30" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 3), (2, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 3), (2, 4)))
              route6_30 = true
        from Eq.refl true)
  )

def route6_31 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_31" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 3), (2, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 3), (2, 5)))
              route6_31 = true
        from Eq.refl true)
  )
end MostafaLeaf

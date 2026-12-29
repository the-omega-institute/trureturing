/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part01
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

def route6_8 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_8" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 1), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (4, 5)))
              route6_8 = true
        from Eq.refl true)
  )

def route6_9 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_9" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 1), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (5, 5)))
              route6_9 = true
        from Eq.refl true)
  )

def route6_10 : List (EndpointRoute 6 7) :=
    [.cut 15,
    .cut 15,
    .move 0 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false, false, false],
    .move 1 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false, false, false],
    .move 2 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false, false, false],
    .move 0 ((Equiv.refl _).trans (Equiv.swap 4 5)) ((Equiv.refl _).trans (Equiv.swap 5 6)) [false, false, false, false, false, true, false],
    .move 1 ((Equiv.refl _).trans (Equiv.swap 3 4)) (((Equiv.refl _).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)) [false, false, false, true, false, false, false],
    .cut 23,
    .move 0 (((Equiv.refl _).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)) ((((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 6)).trans (Equiv.swap 3 4)) [false, false, false, false, false, true, false],
    .move 0 ((Equiv.refl _).trans (Equiv.swap 3 4)) (Equiv.refl _) [false, false, false, true, true, false, false],
    .move 2 ((Equiv.refl _).trans (Equiv.swap 3 4)) (((Equiv.refl _).trans (Equiv.swap 4 6)).trans (Equiv.swap 5 4)) [false, false, false, true, false, false, false],
    .cut 23,
    .cut 24,
    .move 0 ((Equiv.refl _).trans (Equiv.swap 3 5)) ((((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 6)).trans (Equiv.swap 3 4)) [false, false, false, true, true, true, false],
    .move 1 (((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)) ((((Equiv.refl _).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 6)).trans (Equiv.swap 5 3)) [false, false, false, true, true, false, false],
    .cut 24,
    .move 2 (((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)) (((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 6)) [false, false, false, true, true, false, false],
    .move 0 (((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)) (((Equiv.refl _).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)) [false, false, false, true, true, false, false]]

macro "replayMostafaClassify6_10" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 2), (1, 2)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (1, 2)))
              route6_10 = true
        from Eq.refl true)
  )

def route6_11 : List (EndpointRoute 6 7) :=
    [.cut 5,
    .cut 5,
    .cut 5,
    .cut 5,
    .cut 5,
    .cut 5,
    .cut 15,
    .cut 15,
    .move 3 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false, false, false],
    .move 4 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false, false, false],
    .move 5 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false, false, false],
    .move 4 ((Equiv.refl _).trans (Equiv.swap 4 5)) ((Equiv.refl _).trans (Equiv.swap 5 6)) [false, false, false, false, false, false, false],
    .move 5 ((Equiv.refl _).trans (Equiv.swap 4 5)) (Equiv.refl _) [false, false, false, false, false, true, true],
    .move 3 ((Equiv.refl _).trans (Equiv.swap 4 5)) ((Equiv.refl _).trans (Equiv.swap 5 6)) [false, false, false, false, false, true, false],
    .cut 10,
    .move 6 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false, false, false],
    .move 7 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false, false, false],
    .cut 10,
    .cut 10,
    .move 6 (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)) ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) [false, false, false, false, false, false, false],
    .move 8 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false, false, false],
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 5)) (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 3)) [false, false, false, false, false, false, false],
    .cut 10,
    .move 7 ((Equiv.refl _).trans (Equiv.swap 4 5)) (Equiv.refl _) [false, false, false, false, false, false, true],
    .move 6 ((Equiv.refl _).trans (Equiv.swap 4 5)) ((Equiv.refl _).trans (Equiv.swap 4 5)) [false, false, false, false, false, false, false]]

macro "replayMostafaClassify6_11" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 2), (1, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (1, 3)))
              route6_11 = true
        from Eq.refl true)
  )

def route6_12 : List (EndpointRoute 6 7) :=
    [.cut 5,
    .cut 5,
    .cut 5,
    .cut 5,
    .cut 5,
    .cut 5,
    .move 6 ((Equiv.refl _).trans (Equiv.swap 3 4)) (Equiv.refl _) [false, false, false, false, true, false, false],
    .cut 18,
    .move 7 ((Equiv.refl _).trans (Equiv.swap 3 4)) (((Equiv.refl _).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 6)) [false, false, false, false, false, false, false],
    .move 4 ((Equiv.refl _).trans (Equiv.swap 3 4)) (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 5)) [false, false, false, false, false, false, false],
    .move 3 ((Equiv.refl _).trans (Equiv.swap 3 4)) ((Equiv.refl _).trans (Equiv.swap 2 3)) [false, false, false, false, true, false, false],
    .move 5 ((Equiv.refl _).trans (Equiv.swap 3 4)) ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 6)).trans (Equiv.swap 5 4)) [false, false, false, false, false, false, false],
    .cut 18,
    .move 6 (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5)) (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 3)) [false, false, false, false, false, false, false],
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) [false, false, true, true, false, false, false],
    .move 8 ((Equiv.refl _).trans (Equiv.swap 3 4)) ((Equiv.refl _).trans (Equiv.swap 5 6)) [false, false, false, false, true, false, false],
    .cut 18,
    .cut 23,
    .cut 23,
    .move 4 (((Equiv.refl _).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)) (((Equiv.refl _).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 6)) [false, false, false, false, true, false, false],
    .move 3 (((Equiv.refl _).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)) ((Equiv.refl _).trans (Equiv.swap 4 6)) [false, false, false, false, false, true, false],
    .move 5 (((Equiv.refl _).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)) (Equiv.refl _) [false, false, false, false, true, true, true],
    .move 6 (((Equiv.refl _).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)) ((Equiv.refl _).trans (Equiv.swap 4 6)) [false, false, false, false, false, true, false],
    .cut 18,
    .move 7 (((Equiv.refl _).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)) (Equiv.refl _) [false, false, false, false, true, true, true]]

macro "replayMostafaClassify6_12" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 2), (1, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (1, 4)))
              route6_12 = true
        from Eq.refl true)
  )

def route6_13 : List (EndpointRoute 6 7) :=
    [.cut 5,
    .cut 5,
    .cut 5,
    .cut 5,
    .cut 5,
    .cut 5,
    .cut 29,
    .move 7 (((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)) (((Equiv.refl _).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 6)) [false, false, false, false, true, true, false],
    .move 6 (((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)) ((Equiv.refl _).trans (Equiv.swap 5 6)) [false, false, false, false, true, true, false],
    .cut 29,
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)) (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 3)) [false, false, true, true, false, false, false],
    .cut 29,
    .move 8 (((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)) (((Equiv.refl _).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 6)) [false, false, false, false, true, true, false],
    .move 6 (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) [false, false, true, true, false, false, false],
    .move 4 (((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)) ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 6)).trans (Equiv.swap 5 4)) [false, false, false, false, true, false, false],
    .move 5 (((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)) ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 6)).trans (Equiv.swap 5 4)) [false, false, false, false, true, false, false],
    .move 3 (((Equiv.refl _).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)) (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 5)) [false, false, false, false, true, false, false],
    .cut 29,
    .move 6 ((Equiv.refl _).trans (Equiv.swap 3 5)) ((Equiv.refl _).trans (Equiv.swap 4 6)) [false, false, false, false, true, true, false],
    .move 7 ((Equiv.refl _).trans (Equiv.swap 3 5)) (((Equiv.refl _).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 6)) [false, false, false, false, true, true, true],
    .move 3 ((Equiv.refl _).trans (Equiv.swap 3 5)) (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 6)) [false, false, false, false, true, true, false],
    .move 4 ((Equiv.refl _).trans (Equiv.swap 3 5)) ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 6)) [false, false, false, false, true, false, false],
    .move 5 ((Equiv.refl _).trans (Equiv.swap 3 5)) ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 6)).trans (Equiv.swap 5 4)) [false, false, false, false, true, true, true],
    .cut 24,
    .cut 24]

macro "replayMostafaClassify6_13" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 2), (1, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (1, 5)))
              route6_13 = true
        from Eq.refl true)
  )

def route6_14 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_14" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 2), (2, 2)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (2, 2)))
              route6_14 = true
        from Eq.refl true)
  )

def route6_15 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_15" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 2), (2, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (2, 3)))
              route6_15 = true
        from Eq.refl true)
  )
end MostafaLeaf

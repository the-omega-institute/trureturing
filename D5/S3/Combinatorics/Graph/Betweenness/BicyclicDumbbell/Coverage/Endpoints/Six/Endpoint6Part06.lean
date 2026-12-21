/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part06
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

def route6_48 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_48" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 4), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (3, 5)))
              route6_48 = true
        from Eq.refl true)
  )

def route6_49 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_49" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 4), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (4, 4)))
              route6_49 = true
        from Eq.refl true)
  )

def route6_50 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_50" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 4), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (4, 5)))
              route6_50 = true
        from Eq.refl true)
  )

def route6_51 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_51" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 4), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 4), (5, 5)))
              route6_51 = true
        from Eq.refl true)
  )

def route6_52 : List (EndpointRoute 6 7) :=
    [.cut 6,
    .cut 6,
    .cut 6,
    .cut 6,
    .cut 6,
    .cut 6,
    .cut 30,
    .move 7 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)) (((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3)) [false, false, true, true, false, false, true],
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)) (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 5 6)) [false, false, false, false, true, true, false],
    .cut 30,
    .move 6 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 3)) [false, false, true, true, false, false, false],
    .cut 30,
    .move 8 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) (((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3)) [false, false, true, true, false, false, false],
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) [false, false, true, true, false, false, false],
    .move 4 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)) ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 2)) [false, false, true, true, false, false, false],
    .move 5 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)) (((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 5 4)) [false, false, true, true, false, true, true],
    .move 3 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) [false, false, true, true, false, false, false],
    .cut 30,
    .move 6 (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 3 5)) (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 4 6)) [false, false, false, false, true, true, false],
    .move 7 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) (((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3)) [false, false, true, true, false, false, false],
    .move 3 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)) ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 2)) [false, false, true, true, false, true, false],
    .move 4 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) [false, false, true, true, false, false, false],
    .move 5 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) (((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 5 4)) [false, false, true, true, false, false, false],
    .cut 24,
    .cut 24]

macro "replayMostafaClassify6_52" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 5), (1, 2)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (1, 2)))
              route6_52 = true
        from Eq.refl true)
  )

def route6_53 : List (EndpointRoute 6 7) :=
    [.cut 30,
    .move 6 ((Equiv.refl _).trans (Equiv.swap 2 5)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 2 3)) [false, false, true, true, false, true, false],
    .move 4 ((Equiv.refl _).trans (Equiv.swap 2 5)) ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 6)).trans (Equiv.swap 2 3)) [false, false, true, true, true, false, false],
    .cut 10,
    .cut 10,
    .cut 30,
    .move 3 ((Equiv.refl _).trans (Equiv.swap 2 5)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 2 3)) [false, false, true, true, false, true, false],
    .cut 20,
    .cut 10,
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 6)) [false, false, false, false, true, true, false],
    .move 4 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) ((Equiv.refl _).trans (Equiv.swap 2 5)) [false, false, true, true, false, false, false],
    .cut 30,
    .move 7 ((Equiv.refl _).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3)) [false, false, true, true, true, true, true],
    .move 6 (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 5 6)) [false, false, true, true, true, true, false],
    .cut 30,
    .move 5 ((Equiv.refl _).trans (Equiv.swap 2 5)) (((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3)) [false, false, true, true, true, true, true],
    .move 8 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 6)) [false, false, true, true, true, false, false],
    .move 3 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 2)) [false, false, true, true, true, false, false],
    .move 6 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) (((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)) [false, false, true, true, true, false, false],
    .cut 10,
    .cut 20,
    .cut 10,
    .move 5 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) (((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 2)) [false, false, true, true, false, false, false],
    .cut 10,
    .move 7 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) (((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)).trans (Equiv.swap 2 6)) [false, false, true, true, false, false, false]]

macro "replayMostafaClassify6_53" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 5), (1, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (1, 3)))
              route6_53 = true
        from Eq.refl true)
  )

def route6_54 : List (EndpointRoute 6 7) :=
    [.cut 12,
    .cut 12,
    .cut 30,
    .move 3 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)) (((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 5)) [false, false, true, true, true, true, false],
    .cut 18,
    .cut 30,
    .move 4 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)) ((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)) [false, false, true, true, true, false, false],
    .move 6 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 2 3)) [false, false, true, true, true, true, false],
    .move 4 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 2)) ((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 2)) [false, false, true, true, true, false, false],
    .cut 18,
    .move 6 (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 3)) (((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 6)) [false, false, true, true, true, true, false],
    .cut 12,
    .cut 12,
    .cut 30,
    .move 5 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)) ((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 2)) [false, false, true, true, true, true, true],
    .move 5 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 2)) (((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 2)) [false, false, true, true, true, false, false],
    .cut 18,
    .cut 30,
    .move 7 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)) (((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 3)).trans (Equiv.swap 2 4)) [false, false, true, true, true, true, true],
    .move 3 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 2)) ((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 4)).trans (Equiv.swap 5 2)) [false, false, true, true, true, false, false],
    .move 8 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 2)) ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 6)).trans (Equiv.swap 2 3)) [false, false, true, true, true, true, false],
    .cut 18,
    .move 7 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 2)) (((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 2 5)).trans (Equiv.swap 2 6)) [false, false, true, true, true, true, false],
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)) (((Equiv.refl _).trans (Equiv.swap 0 1)).trans (Equiv.swap 5 6)) [false, false, true, true, true, true, false],
    .move 6 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 2)) ((((Equiv.refl _).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 5 6)) [false, false, true, true, true, true, false]]

macro "replayMostafaClassify6_54" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 5), (1, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (1, 4)))
              route6_54 = true
        from Eq.refl true)
  )

def route6_55 : List (EndpointRoute 6 7) :=
    [.cut 12,
    .move 0 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)) ((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)) [false, false, true, true, true, true, false],
    .move 1 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) ((Equiv.refl _).trans (Equiv.swap 2 5)) [false, false, true, true, false, false, false],
    .move 1 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 2)) ((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 2)) [false, false, true, true, true, false, false],
    .cut 20,
    .move 0 ((Equiv.refl _).trans (Equiv.swap 2 5)) ((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)) [false, false, true, false, false, true, false],
    .cut 24,
    .cut 24,
    .cut 12,
    .move 2 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 2)) (((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 2)) [false, false, true, true, true, false, false],
    .move 0 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) [false, false, true, true, true, false, false],
    .move 0 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) [false, false, true, false, false, false, false],
    .move 0 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 2)) (((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 5 2)) [false, false, true, true, true, false, false],
    .move 2 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 4 2)) (((((Equiv.refl _).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 3)) [false, false, true, true, false, false, false],
    .move 1 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) [false, false, true, false, false, false, false],
    .move 2 ((((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) [false, false, true, false, false, false, false],
    .cut 20,
    .move 0 (((Equiv.refl _).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)) ((((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 5 6)) [false, false, true, false, false, true, false]]

macro "replayMostafaClassify6_55" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 5), (1, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (1, 5)))
              route6_55 = true
        from Eq.refl true)
  )
end MostafaLeaf

/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Four/Endpoint4Part00
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Provide literal routes and proof terms for a partition of the subdivision endpoint arrays. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.EndpointData4
namespace MostafaLeaf

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def route4_0 : List (EndpointRoute 4 5) :=
    [.cut 3,
    .cut 3]

macro "replayMostafaClassify4_0" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 1), (1, 1)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 1), (1, 1)))
              route4_0 = true
        from Eq.refl true)
  )

def route4_1 : List (EndpointRoute 4 5) :=
    [.move 0 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false],
    .move 1 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false],
    .move 2 (Equiv.refl _) (Equiv.refl _) [false, false, false, false, false]]

macro "replayMostafaClassify4_1" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 1), (1, 2)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 1), (1, 2)))
              route4_1 = true
        from Eq.refl true)
  )

def route4_2 : List (EndpointRoute 4 5) :=
    [.move 0 ((Equiv.refl _).trans (Equiv.swap 2 3)) ((Equiv.refl _).trans (Equiv.swap 3 4)) [false, false, false, true, false]]

macro "replayMostafaClassify4_2" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 1), (1, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 1), (1, 3)))
              route4_2 = true
        from Eq.refl true)
  )

def route4_3 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_3" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 1), (2, 2)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 1), (2, 2)))
              route4_3 = true
        from Eq.refl true)
  )

def route4_4 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_4" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 1), (2, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 1), (2, 3)))
              route4_4 = true
        from Eq.refl true)
  )

def route4_5 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_5" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 1), (3, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 1), (3, 3)))
              route4_5 = true
        from Eq.refl true)
  )

def route4_6 : List (EndpointRoute 4 5) :=
    [.move 1 ((Equiv.refl _).trans (Equiv.swap 1 2)) (((Equiv.refl _).trans (Equiv.swap 1 2)).trans (Equiv.swap 1 3)) [false, true, false, false, false],
    .cut 5,
    .move 0 (((Equiv.refl _).trans (Equiv.swap 1 2)).trans (Equiv.swap 1 3)) ((((Equiv.refl _).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 1 2)) [false, false, false, true, false]]

macro "replayMostafaClassify4_6" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 2), (1, 1)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 2), (1, 1)))
              route4_6 = true
        from Eq.refl true)
  )

def route4_7 : List (EndpointRoute 4 5) :=
    [.move 0 ((Equiv.refl _).trans (Equiv.swap 1 2)) (Equiv.refl _) [false, true, true, false, false],
    .move 2 ((Equiv.refl _).trans (Equiv.swap 1 2)) (((Equiv.refl _).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) [false, true, false, false, false]]

macro "replayMostafaClassify4_7" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 2), (1, 2)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 2), (1, 2)))
              route4_7 = true
        from Eq.refl true)
  )
end MostafaLeaf

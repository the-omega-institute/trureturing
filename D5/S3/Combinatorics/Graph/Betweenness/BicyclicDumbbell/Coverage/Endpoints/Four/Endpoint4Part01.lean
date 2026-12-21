/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Four/Endpoint4Part01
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

def route4_8 : List (EndpointRoute 4 5) :=
    [.cut 5]

macro "replayMostafaClassify4_8" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 2), (1, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 2), (1, 3)))
              route4_8 = true
        from Eq.refl true)
  )

def route4_9 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_9" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 2), (2, 2)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 2), (2, 2)))
              route4_9 = true
        from Eq.refl true)
  )

def route4_10 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_10" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 2), (2, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 2), (2, 3)))
              route4_10 = true
        from Eq.refl true)
  )

def route4_11 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_11" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 2), (3, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 2), (3, 3)))
              route4_11 = true
        from Eq.refl true)
  )

def route4_12 : List (EndpointRoute 4 5) :=
    [.cut 6,
    .move 0 ((Equiv.refl _).trans (Equiv.swap 1 3)) ((((Equiv.refl _).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 1 2)) [false, true, true, true, false],
    .move 1 (((Equiv.refl _).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 1)) ((((Equiv.refl _).trans (Equiv.swap 1 2)).trans (Equiv.swap 1 4)).trans (Equiv.swap 3 1)) [false, true, true, false, false]]

macro "replayMostafaClassify4_12" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 3), (1, 1)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 3), (1, 1)))
              route4_12 = true
        from Eq.refl true)
  )

def route4_13 : List (EndpointRoute 4 5) :=
    [.cut 6,
    .move 2 (((Equiv.refl _).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 1)) (((Equiv.refl _).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 4)) [false, true, true, false, false],
    .move 0 (((Equiv.refl _).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 1)) (((Equiv.refl _).trans (Equiv.swap 1 2)).trans (Equiv.swap 1 3)) [false, true, true, false, false]]

macro "replayMostafaClassify4_13" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 3), (1, 2)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 3), (1, 2)))
              route4_13 = true
        from Eq.refl true)
  )

def route4_14 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_14" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 3), (1, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 3), (1, 3)))
              route4_14 = true
        from Eq.refl true)
  )

def route4_15 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_15" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 3), (2, 2)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 3), (2, 2)))
              route4_15 = true
        from Eq.refl true)
  )
end MostafaLeaf

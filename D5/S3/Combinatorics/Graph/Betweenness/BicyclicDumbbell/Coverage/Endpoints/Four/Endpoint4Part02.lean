/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Four/Endpoint4Part02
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

def route4_16 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_16" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 3), (2, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 3), (2, 3)))
              route4_16 = true
        from Eq.refl true)
  )

def route4_17 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_17" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((0, 3), (3, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((0, 3), (3, 3)))
              route4_17 = true
        from Eq.refl true)
  )

def route4_18 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_18" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((1, 1), (1, 2)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 1), (1, 2)))
              route4_18 = true
        from Eq.refl true)
  )

def route4_19 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_19" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((1, 1), (1, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 1), (1, 3)))
              route4_19 = true
        from Eq.refl true)
  )

def route4_20 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_20" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((1, 1), (2, 2)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 1), (2, 2)))
              route4_20 = true
        from Eq.refl true)
  )

def route4_21 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_21" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((1, 1), (2, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 1), (2, 3)))
              route4_21 = true
        from Eq.refl true)
  )

def route4_22 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_22" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((1, 1), (3, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 1), (3, 3)))
              route4_22 = true
        from Eq.refl true)
  )

def route4_23 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_23" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((1, 2), (1, 2)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 2), (1, 2)))
              route4_23 = true
        from Eq.refl true)
  )
end MostafaLeaf

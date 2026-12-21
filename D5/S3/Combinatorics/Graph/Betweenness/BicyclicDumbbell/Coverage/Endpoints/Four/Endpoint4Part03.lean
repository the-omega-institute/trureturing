/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Four/Endpoint4Part03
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

def route4_24 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_24" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((1, 2), (1, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 2), (1, 3)))
              route4_24 = true
        from Eq.refl true)
  )

def route4_25 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_25" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((1, 2), (2, 2)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 2), (2, 2)))
              route4_25 = true
        from Eq.refl true)
  )

def route4_26 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_26" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((1, 2), (2, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 2), (2, 3)))
              route4_26 = true
        from Eq.refl true)
  )

def route4_27 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_27" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((1, 2), (3, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 2), (3, 3)))
              route4_27 = true
        from Eq.refl true)
  )

def route4_28 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_28" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((1, 3), (1, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 3), (1, 3)))
              route4_28 = true
        from Eq.refl true)
  )

def route4_29 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_29" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((1, 3), (2, 2)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 3), (2, 2)))
              route4_29 = true
        from Eq.refl true)
  )

def route4_30 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_30" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((1, 3), (2, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 3), (2, 3)))
              route4_30 = true
        from Eq.refl true)
  )

def route4_31 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_31" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((1, 3), (3, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((1, 3), (3, 3)))
              route4_31 = true
        from Eq.refl true)
  )
end MostafaLeaf

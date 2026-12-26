/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part02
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

def route6_16 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_16" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 2), (2, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (2, 4)))
              route6_16 = true
        from Eq.refl true)
  )

def route6_17 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_17" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 2), (2, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (2, 5)))
              route6_17 = true
        from Eq.refl true)
  )

def route6_18 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_18" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 2), (3, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (3, 3)))
              route6_18 = true
        from Eq.refl true)
  )

def route6_19 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_19" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 2), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (3, 4)))
              route6_19 = true
        from Eq.refl true)
  )

def route6_20 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_20" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 2), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (3, 5)))
              route6_20 = true
        from Eq.refl true)
  )

def route6_21 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_21" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 2), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (4, 4)))
              route6_21 = true
        from Eq.refl true)
  )

def route6_22 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_22" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 2), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (4, 5)))
              route6_22 = true
        from Eq.refl true)
  )

def route6_23 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_23" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 2), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 2), (5, 5)))
              route6_23 = true
        from Eq.refl true)
  )
end MostafaLeaf

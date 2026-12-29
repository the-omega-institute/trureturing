/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part10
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

def route6_80 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_80" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 3), (3, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (3, 3)))
              route6_80 = true
        from Eq.refl true)
  )

def route6_81 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_81" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 3), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (3, 4)))
              route6_81 = true
        from Eq.refl true)
  )

def route6_82 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_82" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 3), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (3, 5)))
              route6_82 = true
        from Eq.refl true)
  )

def route6_83 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_83" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 3), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (4, 4)))
              route6_83 = true
        from Eq.refl true)
  )

def route6_84 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_84" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 3), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (4, 5)))
              route6_84 = true
        from Eq.refl true)
  )

def route6_85 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_85" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 3), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (5, 5)))
              route6_85 = true
        from Eq.refl true)
  )

def route6_86 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_86" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 4), (2, 2)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (2, 2)))
              route6_86 = true
        from Eq.refl true)
  )

def route6_87 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_87" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 4), (2, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (2, 3)))
              route6_87 = true
        from Eq.refl true)
  )
end MostafaLeaf

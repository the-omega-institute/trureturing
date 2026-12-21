/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part15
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

def route6_120 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_120" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 3), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (3, 5)))
              route6_120 = true
        from Eq.refl true)
  )

def route6_121 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_121" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 3), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (4, 4)))
              route6_121 = true
        from Eq.refl true)
  )

def route6_122 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_122" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 3), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (4, 5)))
              route6_122 = true
        from Eq.refl true)
  )

def route6_123 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_123" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 3), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (5, 5)))
              route6_123 = true
        from Eq.refl true)
  )

def route6_124 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_124" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 4), (2, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (2, 4)))
              route6_124 = true
        from Eq.refl true)
  )

def route6_125 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_125" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 4), (2, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (2, 5)))
              route6_125 = true
        from Eq.refl true)
  )

def route6_126 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_126" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 4), (3, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (3, 3)))
              route6_126 = true
        from Eq.refl true)
  )

def route6_127 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_127" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 4), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (3, 4)))
              route6_127 = true
        from Eq.refl true)
  )
end MostafaLeaf

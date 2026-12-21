/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part17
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

def route6_136 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_136" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 5), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 5), (4, 4)))
              route6_136 = true
        from Eq.refl true)
  )

def route6_137 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_137" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 5), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 5), (4, 5)))
              route6_137 = true
        from Eq.refl true)
  )

def route6_138 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_138" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 5), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 5), (5, 5)))
              route6_138 = true
        from Eq.refl true)
  )

def route6_139 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_139" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((3, 3), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 3), (3, 4)))
              route6_139 = true
        from Eq.refl true)
  )

def route6_140 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_140" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((3, 3), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 3), (3, 5)))
              route6_140 = true
        from Eq.refl true)
  )

def route6_141 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_141" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((3, 3), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 3), (4, 4)))
              route6_141 = true
        from Eq.refl true)
  )

def route6_142 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_142" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((3, 3), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 3), (4, 5)))
              route6_142 = true
        from Eq.refl true)
  )

def route6_143 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_143" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((3, 3), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 3), (5, 5)))
              route6_143 = true
        from Eq.refl true)
  )
end MostafaLeaf

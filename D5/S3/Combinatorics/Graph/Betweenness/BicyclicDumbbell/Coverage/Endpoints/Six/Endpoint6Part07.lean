/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part07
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

def route6_56 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_56" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 5), (2, 2)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (2, 2)))
              route6_56 = true
        from Eq.refl true)
  )

def route6_57 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_57" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 5), (2, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (2, 3)))
              route6_57 = true
        from Eq.refl true)
  )

def route6_58 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_58" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 5), (2, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (2, 4)))
              route6_58 = true
        from Eq.refl true)
  )

def route6_59 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_59" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 5), (2, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (2, 5)))
              route6_59 = true
        from Eq.refl true)
  )

def route6_60 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_60" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 5), (3, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (3, 3)))
              route6_60 = true
        from Eq.refl true)
  )

def route6_61 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_61" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 5), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (3, 4)))
              route6_61 = true
        from Eq.refl true)
  )

def route6_62 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_62" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 5), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (3, 5)))
              route6_62 = true
        from Eq.refl true)
  )

def route6_63 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_63" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 5), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (4, 4)))
              route6_63 = true
        from Eq.refl true)
  )
end MostafaLeaf

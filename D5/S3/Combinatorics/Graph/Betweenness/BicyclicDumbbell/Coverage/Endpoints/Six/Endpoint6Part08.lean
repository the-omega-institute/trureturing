/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part08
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

def route6_64 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_64" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 5), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (4, 5)))
              route6_64 = true
        from Eq.refl true)
  )

def route6_65 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_65" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 5), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 5), (5, 5)))
              route6_65 = true
        from Eq.refl true)
  )

def route6_66 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_66" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 2), (2, 2)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (2, 2)))
              route6_66 = true
        from Eq.refl true)
  )

def route6_67 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_67" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 2), (2, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (2, 3)))
              route6_67 = true
        from Eq.refl true)
  )

def route6_68 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_68" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 2), (2, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (2, 4)))
              route6_68 = true
        from Eq.refl true)
  )

def route6_69 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_69" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 2), (2, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (2, 5)))
              route6_69 = true
        from Eq.refl true)
  )

def route6_70 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_70" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 2), (3, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (3, 3)))
              route6_70 = true
        from Eq.refl true)
  )

def route6_71 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_71" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 2), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (3, 4)))
              route6_71 = true
        from Eq.refl true)
  )
end MostafaLeaf

/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part12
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

def route6_96 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_96" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 5), (2, 2)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (2, 2)))
              route6_96 = true
        from Eq.refl true)
  )

def route6_97 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_97" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 5), (2, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (2, 3)))
              route6_97 = true
        from Eq.refl true)
  )

def route6_98 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_98" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 5), (2, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (2, 4)))
              route6_98 = true
        from Eq.refl true)
  )

def route6_99 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_99" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 5), (2, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (2, 5)))
              route6_99 = true
        from Eq.refl true)
  )

def route6_100 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_100" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 5), (3, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (3, 3)))
              route6_100 = true
        from Eq.refl true)
  )

def route6_101 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_101" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 5), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (3, 4)))
              route6_101 = true
        from Eq.refl true)
  )

def route6_102 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_102" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 5), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (3, 5)))
              route6_102 = true
        from Eq.refl true)
  )

def route6_103 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_103" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 5), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (4, 4)))
              route6_103 = true
        from Eq.refl true)
  )
end MostafaLeaf

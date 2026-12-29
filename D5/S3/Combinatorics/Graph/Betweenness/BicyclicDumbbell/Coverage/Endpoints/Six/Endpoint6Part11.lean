/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part11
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

def route6_88 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_88" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 4), (2, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (2, 4)))
              route6_88 = true
        from Eq.refl true)
  )

def route6_89 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_89" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 4), (2, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (2, 5)))
              route6_89 = true
        from Eq.refl true)
  )

def route6_90 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_90" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 4), (3, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (3, 3)))
              route6_90 = true
        from Eq.refl true)
  )

def route6_91 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_91" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 4), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (3, 4)))
              route6_91 = true
        from Eq.refl true)
  )

def route6_92 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_92" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 4), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (3, 5)))
              route6_92 = true
        from Eq.refl true)
  )

def route6_93 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_93" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 4), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (4, 4)))
              route6_93 = true
        from Eq.refl true)
  )

def route6_94 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_94" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 4), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (4, 5)))
              route6_94 = true
        from Eq.refl true)
  )

def route6_95 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_95" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 4), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 4), (5, 5)))
              route6_95 = true
        from Eq.refl true)
  )
end MostafaLeaf

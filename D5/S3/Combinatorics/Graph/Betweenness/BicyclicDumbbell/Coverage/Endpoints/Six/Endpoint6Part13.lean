/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part13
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

def route6_104 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_104" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 5), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (4, 5)))
              route6_104 = true
        from Eq.refl true)
  )

def route6_105 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_105" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 5), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 5), (5, 5)))
              route6_105 = true
        from Eq.refl true)
  )

def route6_106 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_106" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 2), (2, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (2, 3)))
              route6_106 = true
        from Eq.refl true)
  )

def route6_107 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_107" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 2), (2, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (2, 4)))
              route6_107 = true
        from Eq.refl true)
  )

def route6_108 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_108" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 2), (2, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (2, 5)))
              route6_108 = true
        from Eq.refl true)
  )

def route6_109 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_109" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 2), (3, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (3, 3)))
              route6_109 = true
        from Eq.refl true)
  )

def route6_110 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_110" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 2), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (3, 4)))
              route6_110 = true
        from Eq.refl true)
  )

def route6_111 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_111" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 2), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (3, 5)))
              route6_111 = true
        from Eq.refl true)
  )
end MostafaLeaf

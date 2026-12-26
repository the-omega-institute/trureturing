/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part14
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

def route6_112 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_112" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 2), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (4, 4)))
              route6_112 = true
        from Eq.refl true)
  )

def route6_113 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_113" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 2), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (4, 5)))
              route6_113 = true
        from Eq.refl true)
  )

def route6_114 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_114" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 2), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 2), (5, 5)))
              route6_114 = true
        from Eq.refl true)
  )

def route6_115 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_115" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 3), (2, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (2, 3)))
              route6_115 = true
        from Eq.refl true)
  )

def route6_116 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_116" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 3), (2, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (2, 4)))
              route6_116 = true
        from Eq.refl true)
  )

def route6_117 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_117" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 3), (2, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (2, 5)))
              route6_117 = true
        from Eq.refl true)
  )

def route6_118 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_118" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 3), (3, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (3, 3)))
              route6_118 = true
        from Eq.refl true)
  )

def route6_119 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_119" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 3), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 3), (3, 4)))
              route6_119 = true
        from Eq.refl true)
  )
end MostafaLeaf

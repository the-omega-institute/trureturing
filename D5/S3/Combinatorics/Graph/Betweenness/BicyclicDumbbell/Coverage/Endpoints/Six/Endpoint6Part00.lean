/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part00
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

def route6_0 : List (EndpointRoute 6 7) :=
    [.cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3]

macro "replayMostafaClassify6_0" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 1), (2, 2)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (2, 2)))
              route6_0 = true
        from Eq.refl true)
  )

def route6_1 : List (EndpointRoute 6 7) :=
    [.cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3]

macro "replayMostafaClassify6_1" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 1), (2, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (2, 3)))
              route6_1 = true
        from Eq.refl true)
  )

def route6_2 : List (EndpointRoute 6 7) :=
    [.cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3,
    .cut 3]

macro "replayMostafaClassify6_2" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 1), (2, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (2, 4)))
              route6_2 = true
        from Eq.refl true)
  )

def route6_3 : List (EndpointRoute 6 7) :=
    [.cut 3,
    .cut 3]

macro "replayMostafaClassify6_3" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 1), (2, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (2, 5)))
              route6_3 = true
        from Eq.refl true)
  )

def route6_4 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_4" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 1), (3, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (3, 3)))
              route6_4 = true
        from Eq.refl true)
  )

def route6_5 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_5" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 1), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (3, 4)))
              route6_5 = true
        from Eq.refl true)
  )

def route6_6 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_6" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 1), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (3, 5)))
              route6_6 = true
        from Eq.refl true)
  )

def route6_7 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_7" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((0, 1), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((0, 1), (4, 4)))
              route6_7 = true
        from Eq.refl true)
  )
end MostafaLeaf

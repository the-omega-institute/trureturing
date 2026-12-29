/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part09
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

def route6_72 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_72" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 2), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (3, 5)))
              route6_72 = true
        from Eq.refl true)
  )

def route6_73 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_73" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 2), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (4, 4)))
              route6_73 = true
        from Eq.refl true)
  )

def route6_74 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_74" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 2), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (4, 5)))
              route6_74 = true
        from Eq.refl true)
  )

def route6_75 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_75" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 2), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 2), (5, 5)))
              route6_75 = true
        from Eq.refl true)
  )

def route6_76 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_76" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 3), (2, 2)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (2, 2)))
              route6_76 = true
        from Eq.refl true)
  )

def route6_77 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_77" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 3), (2, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (2, 3)))
              route6_77 = true
        from Eq.refl true)
  )

def route6_78 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_78" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 3), (2, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (2, 4)))
              route6_78 = true
        from Eq.refl true)
  )

def route6_79 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_79" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((1, 3), (2, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((1, 3), (2, 5)))
              route6_79 = true
        from Eq.refl true)
  )
end MostafaLeaf

/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part18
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

def route6_144 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_144" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((3, 4), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 4), (3, 4)))
              route6_144 = true
        from Eq.refl true)
  )

def route6_145 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_145" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((3, 4), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 4), (3, 5)))
              route6_145 = true
        from Eq.refl true)
  )

def route6_146 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_146" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((3, 4), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 4), (4, 4)))
              route6_146 = true
        from Eq.refl true)
  )

def route6_147 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_147" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((3, 4), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 4), (4, 5)))
              route6_147 = true
        from Eq.refl true)
  )

def route6_148 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_148" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((3, 4), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 4), (5, 5)))
              route6_148 = true
        from Eq.refl true)
  )

def route6_149 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_149" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((3, 5), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 5), (3, 5)))
              route6_149 = true
        from Eq.refl true)
  )

def route6_150 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_150" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((3, 5), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 5), (4, 4)))
              route6_150 = true
        from Eq.refl true)
  )

def route6_151 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_151" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((3, 5), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 5), (4, 5)))
              route6_151 = true
        from Eq.refl true)
  )
end MostafaLeaf

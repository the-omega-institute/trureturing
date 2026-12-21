/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part19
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

def route6_152 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_152" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((3, 5), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 5), (5, 5)))
              route6_152 = true
        from Eq.refl true)
  )

def route6_153 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_153" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((4, 4), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((4, 4), (4, 5)))
              route6_153 = true
        from Eq.refl true)
  )

def route6_154 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_154" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((4, 4), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((4, 4), (5, 5)))
              route6_154 = true
        from Eq.refl true)
  )

def route6_155 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_155" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((4, 5), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((4, 5), (4, 5)))
              route6_155 = true
        from Eq.refl true)
  )

def route6_156 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_156" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((4, 5), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((4, 5), (5, 5)))
              route6_156 = true
        from Eq.refl true)
  )
end MostafaLeaf

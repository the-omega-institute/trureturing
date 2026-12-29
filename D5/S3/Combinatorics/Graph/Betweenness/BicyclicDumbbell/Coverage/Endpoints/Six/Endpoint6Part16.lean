/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part16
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

def route6_128 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_128" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 4), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (3, 5)))
              route6_128 = true
        from Eq.refl true)
  )

def route6_129 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_129" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 4), (4, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (4, 4)))
              route6_129 = true
        from Eq.refl true)
  )

def route6_130 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_130" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 4), (4, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (4, 5)))
              route6_130 = true
        from Eq.refl true)
  )

def route6_131 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_131" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 4), (5, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 4), (5, 5)))
              route6_131 = true
        from Eq.refl true)
  )

def route6_132 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_132" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 5), (2, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 5), (2, 5)))
              route6_132 = true
        from Eq.refl true)
  )

def route6_133 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_133" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 5), (3, 3)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 5), (3, 3)))
              route6_133 = true
        from Eq.refl true)
  )

def route6_134 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_134" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 5), (3, 4)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 5), (3, 4)))
              route6_134 = true
        from Eq.refl true)
  )

def route6_135 : List (EndpointRoute 6 7) :=
    []

macro "replayMostafaClassify6_135" : term =>
  `(
    show ∀ a ∈ afterPrefix 6 5 ((2, 5), (3, 5)), EndpointClassified families6 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families6) (afterPrefix 6 5 ((2, 5), (3, 5)))
              route6_135 = true
        from Eq.refl true)
  )
end MostafaLeaf

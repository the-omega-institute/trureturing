/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Four/Endpoint4Part04
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Provide literal routes and proof terms for a partition of the subdivision endpoint arrays. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.EndpointData4
namespace MostafaLeaf

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def route4_32 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_32" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((2, 2), (2, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((2, 2), (2, 3)))
              route4_32 = true
        from Eq.refl true)
  )

def route4_33 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_33" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((2, 2), (3, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((2, 2), (3, 3)))
              route4_33 = true
        from Eq.refl true)
  )

def route4_34 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_34" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((2, 3), (2, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((2, 3), (2, 3)))
              route4_34 = true
        from Eq.refl true)
  )

def route4_35 : List (EndpointRoute 4 5) :=
    []

macro "replayMostafaClassify4_35" : term =>
  `(
    show ∀ a ∈ afterPrefix 4 3 ((2, 3), (3, 3)), EndpointClassified families4 a from
      endpointRoutes_sound (show
        pairedCheck (checkRoute families4) (afterPrefix 4 3 ((2, 3), (3, 3)))
              route4_35 = true
        from Eq.refl true)
  )
end MostafaLeaf

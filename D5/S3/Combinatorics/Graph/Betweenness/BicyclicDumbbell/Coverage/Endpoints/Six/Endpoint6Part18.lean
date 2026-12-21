/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Six/Endpoint6Part18
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify routes for a partition of the subdivision endpoint arrays. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.EndpointData6
namespace MostafaLeaf

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def route6_144 : List (EndpointRoute 6 7) :=
    []

theorem route6_144_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 4), (3, 4)))
      route6_144 = true := by
  decide +kernel

theorem classify6_144 :
    ∀ a ∈ afterPrefix 6 5 ((3, 4), (3, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_144_check

def route6_145 : List (EndpointRoute 6 7) :=
    []

theorem route6_145_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 4), (3, 5)))
      route6_145 = true := by
  decide +kernel

theorem classify6_145 :
    ∀ a ∈ afterPrefix 6 5 ((3, 4), (3, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_145_check

def route6_146 : List (EndpointRoute 6 7) :=
    []

theorem route6_146_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 4), (4, 4)))
      route6_146 = true := by
  decide +kernel

theorem classify6_146 :
    ∀ a ∈ afterPrefix 6 5 ((3, 4), (4, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_146_check

def route6_147 : List (EndpointRoute 6 7) :=
    []

theorem route6_147_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 4), (4, 5)))
      route6_147 = true := by
  decide +kernel

theorem classify6_147 :
    ∀ a ∈ afterPrefix 6 5 ((3, 4), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_147_check

def route6_148 : List (EndpointRoute 6 7) :=
    []

theorem route6_148_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 4), (5, 5)))
      route6_148 = true := by
  decide +kernel

theorem classify6_148 :
    ∀ a ∈ afterPrefix 6 5 ((3, 4), (5, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_148_check

def route6_149 : List (EndpointRoute 6 7) :=
    []

theorem route6_149_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 5), (3, 5)))
      route6_149 = true := by
  decide +kernel

theorem classify6_149 :
    ∀ a ∈ afterPrefix 6 5 ((3, 5), (3, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_149_check

def route6_150 : List (EndpointRoute 6 7) :=
    []

theorem route6_150_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 5), (4, 4)))
      route6_150 = true := by
  decide +kernel

theorem classify6_150 :
    ∀ a ∈ afterPrefix 6 5 ((3, 5), (4, 4)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_150_check

def route6_151 : List (EndpointRoute 6 7) :=
    []

theorem route6_151_check :
    pairedCheck (checkRoute families6) (afterPrefix 6 5 ((3, 5), (4, 5)))
      route6_151 = true := by
  decide +kernel

theorem classify6_151 :
    ∀ a ∈ afterPrefix 6 5 ((3, 5), (4, 5)), EndpointClassified families6 a :=
  endpointRoutes_sound route6_151_check
end MostafaLeaf

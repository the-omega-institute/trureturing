/- GID: D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Reversible patrol rules, capture radii, and triod parameters. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Reversible patrol on finite graphs -/

public section

namespace KowalReversiblePatrol

open MeasureTheory

@[expose] def GraphMove {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

/-- A robber observes the full physical cop history and remembers its own vertices.
Both lists are newest first. Their lengths also give the turn number. -/
abbrev ObservedStrategy (V : Type*) := List V → List V → V

@[expose] def robberStep {V : Type*} (σ : ObservedStrategy V) (c' : V)
    (h : List V × List V) : List V × List V :=
  (c' :: h.1, σ h.1 h.2 :: h.2)

@[expose] def history {V : Type*} (σ : ObservedStrategy V) (c : ℕ → V)
    (h : List V × List V) : ℕ → List V × List V
  | 0 => h
  | t + 1 => robberStep σ (c (t + 1)) (history σ c h t)

@[expose] def robberAt {V : Type*} (σ : ObservedStrategy V) (c : ℕ → V)
    (h : List V × List V) (t : ℕ) : V :=
  (history σ c h t).2.headD (c 0)

/-- A move in the fixed walk may stay or change the index by one. Index zero
allows a stay or a forward move. -/
@[expose] def IndexStep (length i j : ℕ) : Prop :=
  i ≤ length ∧ j ≤ length ∧ (j = i ∨ j = i + 1 ∨ i = j + 1)

/-- A strategy can be extended by any legal moves on histories off its actual plays. -/
@[expose] def LegalStrategyFor {V : Type*} (G : SimpleGraph V) (σ : ObservedStrategy V) : Prop :=
  ∀ (cs rs : List V) (r : V), GraphMove G r (σ cs (r :: rs))

/-- The patrol is announced before play and the cop starts at index zero. Each
trace step stays at its current index or traverses one edge of this fixed walk. -/
@[expose] def FollowsPatrol (length : ℕ) (indices : ℕ → ℕ) : Prop :=
  indices 0 = 0 ∧ ∀ t, IndexStep length (indices t) (indices (t + 1))

/-- Capture on placement or after either player's move, at graph distance at
most the given radius. The robber moves before the cop in each round. -/
@[expose] def CapturesWithin {V : Type*} (G : SimpleGraph V) (radius : ℕ)
    (σ : ObservedStrategy V) (c : ℕ → V) (r : V) (n : ℕ) : Prop :=
  G.dist (c 0) r ≤ radius ∨
    ∃ t < n, let v := robberAt σ c ([c 0], [r]) (t + 1)
      G.dist (c t) v ≤ radius ∨ G.dist (c (t + 1)) v ≤ radius

/-- A sure strategy has a winning trace independent of the robber. With no
robber observations, any realization of an unconditional winning cop policy
would itself be such a trace. -/
@[expose] def SureAt {V : Type*} (G : SimpleGraph V) (radius : ℕ) : Prop :=
  ∃ (length : ℕ) (walk : ℕ → V) (indices : ℕ → ℕ),
    (∀ i < length, G.Adj (walk i) (walk (i + 1))) ∧ FollowsPatrol length indices ∧
    ∀ σ, LegalStrategyFor G σ → ∀ r,
      ∃ n, CapturesWithin G radius σ (walk ∘ indices) r n

/-- One announced walk and a probability law on blind cop play, with almost
sure capture for each legal observable robber policy and initial vertex. -/
@[expose] def AlmostSureAt {V : Type*} (G : SimpleGraph V) (radius : ℕ) : Prop :=
  ∃ (length : ℕ) (walk : ℕ → V),
    (∀ i < length, G.Adj (walk i) (walk (i + 1))) ∧
    ∃ (Ω : Type) (m : MeasurableSpace Ω), by
      letI := m
      exact ∃ (μ : Measure Ω) (indices : Ω → ℕ → ℕ),
        IsProbabilityMeasure μ ∧ Measurable indices ∧
        (∀ ω, FollowsPatrol length (indices ω)) ∧
        ∀ σ, LegalStrategyFor G σ → ∀ r,
          ∀ᵐ ω ∂μ, ∃ n, CapturesWithin G radius σ (walk ∘ indices ω) r n

@[expose] def inducedDegree {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (v : V) : ℕ :=
  (s.filter (G.Adj v)).card

/-- Kowal's induced triods, with their unique degree-three origin. -/
@[expose] def GraphTriod {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (o : (s : Set V)) : Prop :=
  (G.induce (s : Set V)).IsTree ∧ (G.induce (s : Set V)).degree o = 3 ∧
  (∀ v : (s : Set V), (G.induce (s : Set V)).degree v = 3 → v = o) ∧
  (s.filter (fun v => inducedDegree G s v = 1)).card = 3

/-- The closest leaf is at distance `k` in the triod. -/
@[expose] def GraphTriodSize {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (o : (s : Set V)) (k : ℕ) : Prop :=
  (∀ v : (s : Set V), (G.induce (s : Set V)).degree v = 1 →
    k ≤ (G.induce (s : Set V)).dist o v) ∧
  ∃ v : (s : Set V), (G.induce (s : Set V)).degree v = 1 ∧
    (G.induce (s : Set V)).dist o v = k

/-- The greatest distance in the ambient tree to the nearest vertex of `s`. -/
@[expose] def GraphTriodEccentricity {V : Type*} (G : SimpleGraph V) (s : Finset V) (k : ℕ) : Prop :=
  (∀ u : V, ∃ v ∈ s, G.dist u v ≤ k) ∧
  ∃ u : V, ∀ v ∈ s, k ≤ G.dist u v

/-- When a triod exists, both optimizations range over all induced triods. -/
@[expose] def HasTriodParameters {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (size ecc : ℕ) : Prop :=
  (∃ s o, GraphTriod G s o ∧ GraphTriodSize G s o size ∧ GraphTriodEccentricity G s ecc) ∧
  (∀ s o k, GraphTriod G s o → GraphTriodSize G s o k → k ≤ size) ∧
  (∀ s o k, GraphTriod G s o → GraphTriodSize G s o size → GraphTriodEccentricity G s k →
    ecc ≤ k)

/-- Both parameters are zero in the absence of a triod. -/
@[expose] def GraphTriodParameters {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (size ecc : ℕ) : Prop :=
  (size = 0 ∧ ecc = 0 ∧ ¬ ∃ s o, GraphTriod G s o) ∨ HasTriodParameters G size ecc

end KowalReversiblePatrol

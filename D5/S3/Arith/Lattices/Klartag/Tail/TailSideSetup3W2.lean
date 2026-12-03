/- GID: D5/S3/Arith/Lattices/Klartag/Tail/TailSideSetup3W2
   generality: G
   mirror-B: D5/B/S3/Arith/Lattices/Klartag/Tail/TailSideSetup3W2
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lattice tail bounds along the matrix walk. -/

/- Copyright 2026 Lean FRO, LLC. Licensed under Apache-2.0.
   Source: mlgraham/lean-eval-klartag-submission, commit
   270b3358a135f64a6688636660c07772e8db0173.
   Attribution and full license: Library/QuadraticForms/klartag2025packing.md. -/

import D5.S3.Arith.Lattices.Klartag.Tail.TailSideSetup2
import D5.S3.Arith.Lattices.Klartag.Tail.TailSideSetup3
import D5.S3.Arith.Lattices.Klartag.State.PaddedLawSetupRW2
import D5.S3.Arith.Lattices.Klartag.Construction.LatticeDataRW2
import D5.S3.Arith.Lattices.Klartag.State.RawDataInst2RW2

set_option linter.unusedSectionVars false

open D5.S3.Arith.Lattices.Klartag.Completion
open D5.S3.Arith.Lattices.Klartag.Construction
open D5.S3.Arith.Lattices.Klartag.Contact
open D5.S3.Arith.Lattices.Klartag.Drift
open D5.S3.Arith.Lattices.Klartag.Drift.Stopped
open D5.S3.Arith.Lattices.Klartag.Gaussian
open D5.S3.Arith.Lattices.Klartag.State
open D5.S3.Arith.Lattices.Klartag.Tail
open D5.S3.Arith.Lattices.Klartag.Walk

namespace D5.S3.Arith.Lattices.Klartag.Tail.TailSideSetup3W2

open MeasureTheory
open ProbabilityTheory
open Finset
open scoped ENNReal NNReal RealInnerProductSpace
open D5.S3.Arith.Lattices.Klartag
open D5.S3.Arith.Lattices.Klartag.Walk.Increments
open D5.S3.Arith.Lattices.Klartag.Walk.ChainSetup
open D5.S3.Arith.Lattices.Klartag.State.PaddedLawSetup
open D5.S3.Arith.Lattices.Klartag.Tail.TailSideSetup
open D5.S3.Arith.Lattices.Klartag.Tail.TailSideSetup2
open D5.S3.Arith.Lattices.Klartag.State.PaddedLawSetupRW2
open D5.S3.Arith.Lattices.Klartag.Construction.Tiling
open D5.S3.Arith.Lattices.Klartag.Construction.Section5
open D5.S3.Arith.Lattices.Klartag.Construction.ConstructionA

noncomputable section

/-- The tail bound uses the initial gap, the positive scale, and the walk's norm data. -/
theorem tailSideHyp_of_gap {n : ℕ} {α : ℝ}
    {q : (Fin n → ℤ) → EuclideanSpace ℝ (UT n)} {W : Finset (Fin n → ℤ)}
    {A₀ : EuclideanSpace ℝ (UT n)}
    (hA₀ : ∀ y ∈ W, (1 : ℝ) < ⟪A₀, q y⟫) (hr : ∀ y ∈ W, 0 < α * ‖toE n y‖)
    (hnd : NormData n α q W A₀) (hn : 3 ≤ n) :
    TailSideHyp n (Real.sqrt (ParamsAdopted2.stepSizeAdopted2 n)) α q W A₀ :=
  TailSideSetup3.tailSideHyp_of_gap hA₀ hr hnd hn

theorem tailSideHyp_of_rawDataR {p n : ℕ} {α R : ℝ}
    {q : (Fin n → ℤ) → EuclideanSpace ℝ (UT n)} {W : Finset (Fin n → ℤ)}
    {A₀ : EuclideanSpace ℝ (UT n)}
    (hraw : RawDataR p n α R q W A₀) (hnd : NormData n α q W A₀) (hn : 3 ≤ n) :
    TailSideHypR n (Real.sqrt (ParamsAdopted2.stepSizeAdopted2 n)) α q W A₀ :=
  tailSideHyp_of_gap hraw.hA₀ hraw.hr hnd hn

open Classical in
/-- The same at the drift side's lattice filter. -/
theorem tailSideHyp_latZR' {p n : ℕ} {α R : ℝ}
    {q : (Fin n → ℤ) → EuclideanSpace ℝ (UT n)} {W : Finset (Fin n → ℤ)}
    {A₀ : EuclideanSpace ℝ (UT n)}
    (h : RawDataR p n α R q W A₀) (hnd : NormData n α q W A₀) (hn : 3 ≤ n)
    (g : Fin n → ZMod p) :
    TailSideHypR n (Real.sqrt (ParamsAdopted2.stepSizeAdopted2 n)) α q
      (W.filter (fun y => y ∈ latZ p n g)) A₀ :=
  LatticeDataRW2.tailSideHyp_latZR h hnd hn
    (fun _ h₁ hnd₁ => tailSideHyp_of_rawDataR h₁ hnd₁ hn) g

end

end D5.S3.Arith.Lattices.Klartag.Tail.TailSideSetup3W2

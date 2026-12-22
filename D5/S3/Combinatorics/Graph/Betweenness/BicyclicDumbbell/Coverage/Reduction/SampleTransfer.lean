/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Reduction/SampleTransfer
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Injectively serialize subdivision codes and replay the low-core and distinguished checks. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.MostafaChunks
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.TrySingleCode

open MostafaLeaf MostafaSubdivision

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

macro "mostafaConnectedSample" : term =>
  `(show fastCheckCode representative = true from by
      rw [fastCheckCode_eq]
      decide +kernel)

def serial {k m : ℕ} (c : Code k m) :=
  (List.ofFn (fun i => (c.left i).val), List.ofFn (fun i => (c.right i).val), List.ofFn c.extra)

theorem serial_injective {k m : ℕ} : Function.Injective (@serial k m) := by
  rintro ⟨l,r,x⟩ ⟨l',r',x'⟩ h
  have hl : (List.ofFn fun i => (l i).val) = List.ofFn fun i => (l' i).val := congrArg Prod.fst h
  have hr : (List.ofFn fun i => (r i).val) = List.ofFn fun i => (r' i).val := congrArg (fun p => p.2.1) h
  have hx : List.ofFn x = List.ofFn x' := congrArg (fun p => p.2.2) h
  have el : l = l' := funext fun i => Fin.ext (congrFun (List.ofFn_injective hl) i)
  have er : r = r' := funext fun i => Fin.ext (congrFun (List.ofFn_injective hr) i)
  have ex : x = x' := List.ofFn_injective hx
  cases el
  cases er
  cases ex
  rfl

/-- Proof terms for the low-core cases at their use sites. -/
macro "mostafaStartZero" : term =>
  `(show (cover 0).all fastCheckCode = true from by decide_cbv)
macro "mostafaStartOne" : term =>
  `(show (cover 1).all fastCheckCode = true from by decide_cbv)
macro "mostafaStartTwo" : term =>
  `(show (cover 2).all fastCheckCode = true from by decide_cbv)

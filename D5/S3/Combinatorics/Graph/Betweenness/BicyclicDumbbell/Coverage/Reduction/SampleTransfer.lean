/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Reduction/SampleTransfer
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify the low-core checks and a connected three-core representative. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.MostafaChunks
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.TrySingleCode

open MostafaLeaf MostafaSubdivision

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

theorem connected_sample : fastCheckCode representative = true := by
  rw [fastCheckCode_eq]
  exact tryMostafaSingleCode

private def serial {k m : ℕ} (c : Code k m) :=
  (List.ofFn (fun i => (c.left i).val), List.ofFn (fun i => (c.right i).val), List.ofFn c.extra)

private theorem serial_injective {k m : ℕ} : Function.Injective (@serial k m) := by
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

theorem repr_slice : coverSlice 3 45 1 = true := by
  have hm : (((cover 3).drop 45).take 1).map serial = [serial representative] := by
    decide +kernel
  have h : ((cover 3).drop 45).take 1 = [representative] :=
    (List.map_injective_iff.mpr serial_injective) hm
  unfold coverSlice
  rw [h]
  simpa only [List.all_cons, List.all_nil, Bool.and_true] using connected_sample

theorem start_zero : (cover 0).all fastCheckCode = true := by decide_cbv
theorem start_one : (cover 1).all fastCheckCode = true := by decide_cbv
theorem start_two : (cover 2).all fastCheckCode = true := by decide_cbv

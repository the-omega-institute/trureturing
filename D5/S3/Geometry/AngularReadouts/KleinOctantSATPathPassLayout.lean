/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathPassLayout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathPassLayout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Identify the initial counted path pass with the physical prefix of the serialized intermediate graph. Compute its exact running time, including endpoint sizes, for every ordered source list. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathSyncSweep
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMeshEmitter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathPassLayout
open Complexity
open KleinOctantSATPathNumberedRows (rows pathEnds banAxis)
open KleinOctantSATPathStreamWriter (legs bans cycle output)
open KleinOctantSATPathGraphFiles (pathCount)
open KleinOctantSATFormulaGraphWords (edgeBits serialize)
open KleinOctantSATPathSyncSweep (pathBits passTime)
set_option autoImplicit false

private theorem source (v k : ℕ) (es : List (ℕ × ℕ)) :
    KleinOctantSATPathInputSweep.payload v k es = (List.range es.length).flatMap (fun t =>
      let ab := es[t]?.getD (0,0); output .legs ab.1 (k+2*t) (v+ab.2)) := by
  induction es generalizing k with
  | nil => rfl
  | cons ab es ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [KleinOctantSATPathInputSweep.payload,List.getElem?_cons_zero,Option.getD_some,Nat.mul_zero,Nat.add_zero]
    rw [ih]
    apply congrArg (_++·)
    apply List.flatMap_congr
    intro t _
    simp only [List.getElem?_cons_succ]
    rw [show k+2*(t+1)=k+2+2*t by omega]

private theorem sync (i k j n : ℕ) : KleinOctantSATPathSyncSweep.payload i k j n =
    (List.range (2*n)).flatMap (fun t => output .legs (i+t/2) (k+2*t) (j+t/2)) := by
  induction n generalizing i k j with
  | zero => simp [KleinOctantSATPathSyncSweep.payload]
  | succ n ih =>
    rw [show 2*(n+1)=2+2*n by omega,List.range_add,List.flatMap_append,List.flatMap_map]
    simp only [show List.range 2=[0,1] by decide,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      KleinOctantSATPathSyncSweep.payload,KleinOctantSATPathSyncSweep.pairBits,ih,List.append_assoc]
    change output .legs i k j++(output .legs i (k+2) j++_)=_
    simp only [show 0/2=0 by decide,Nat.mul_zero,Nat.mul_one,Nat.add_zero]
    apply congrArg (_++·); apply congrArg (_++·)
    apply List.flatMap_congr
    intro t _
    rw [show (2+t)/2=1+t/2 by omega,show k+2*(2+t)=k+4+2*t by omega]
    simp [Nat.add_assoc]

def suffixRows (v m : ℕ) :=
  let p := pathCount v m
  let pal := 2*v+2*p
  (List.range p).flatMap (fun t => bans (2*v+2*t) (pal+banAxis m t 0) (pal+banAxis m t 1)) ++ cycle pal

theorem ordered (v : ℕ) (es : List (ℕ × ℕ)) :
    (rows v es.length (fun i => es[i]?.getD (0,0))).flatMap edgeBits =
      pathBits v es++(suffixRows v es.length).flatMap edgeBits := by
  rw [KleinOctantSATPathStreamWriter.layout,List.flatMap_append]
  apply congrArg (·++_)
  rw [List.flatMap_assoc,KleinOctantSATPathSyncSweep.pathBits,source,sync]
  simp only [pathCount,List.range_add,List.flatMap_append,List.flatMap_map,Nat.mul_comm v 2]
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    intro t ht
    simp only [pathEnds,ite_eq_left (List.mem_range.mp ht),output]
  · apply List.flatMap_congr
    intro t _
    simp only [pathEnds,Nat.not_lt_of_ge (Nat.le_add_right ..),ite_false,
      Nat.add_sub_cancel_left,Nat.zero_add,output]
    rw [show 2*v+2*(es.length+t)=2*v+2*es.length+2*t by omega]

theorem intermediate_layout (f : SAT.CNF) :
    let v := KleinOctantSATFirstTrueNumberedGraph.vertexCount f
    let es := KleinOctantSATFirstTrueNumberedGraph.rows f
    KleinOctantSATFirstTrueMeshEmitter.intermediate f=
      SAT.writeNat (KleinOctantSATFirstTrueMeshEmitter.sites f)++
      SAT.writeNat (5*pathCount v es.length+3)++pathBits v es++(suffixRows v es.length).flatMap edgeBits := by
  simp only [KleinOctantSATFirstTrueMeshEmitter.intermediate,serialize,KleinOctantSATFirstTrueMeshEmitter.expandedRows]
  rw [ordered]
  simp only [rows,List.length_map,List.length_range,List.append_assoc]

private theorem originalTime (v k : ℕ) (es : List (ℕ × ℕ)) :
    KleinOctantSATPathInputSweep.time v k es =
      8*(es.map (fun e => e.1+e.2)).sum+es.length*(20*k+11*v+45)+20*es.length^2+2 := by
  induction es generalizing k with
  | nil => simp [KleinOctantSATPathInputSweep.time]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [KleinOctantSATPathInputSweep.time,KleinOctantSATPathInputSweep.edgeTime,ih,List.map_cons,List.sum_cons,List.length_cons]
    ring

theorem exact_time (v : ℕ) (es : List (ℕ × ℕ)) :
    passTime v es = 8*(es.map (fun e => e.1+e.2)).sum+20*es.length^2+131*v*es.length+
      180*v^2+45*es.length+61*v+16 := by
  rw [passTime,originalTime,KleinOctantSATPathSyncSweep.exact_time]
  ring

private theorem leg_length (a k b : ℕ) :
    (output .legs a k b).length=a+b+4*k+8 := by
  simp [output,legs,edgeBits]
  omega

private theorem original_length (v k : ℕ) (es : List (ℕ × ℕ)) :
    (KleinOctantSATPathInputSweep.payload v k es).length=
      (es.map (fun e => e.1+e.2)).sum+es.length*(4*k+v+4)+4*es.length^2 := by
  induction es generalizing k with
  | nil => simp [KleinOctantSATPathInputSweep.payload]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [KleinOctantSATPathInputSweep.payload,List.length_append,leg_length,ih,List.map_cons,List.sum_cons,List.length_cons]
    ring

private theorem sync_length (i k j n : ℕ) :
    (KleinOctantSATPathSyncSweep.payload i k j n).length=n*(2*i+8*k+2*j+6)+18*n^2 := by
  induction n generalizing i k j with
  | zero => simp [KleinOctantSATPathSyncSweep.payload]
  | succ n ih =>
    simp only [KleinOctantSATPathSyncSweep.payload,KleinOctantSATPathSyncSweep.pairBits,List.length_append,leg_length,ih]
    ring

theorem path_length (v : ℕ) (es : List (ℕ × ℕ)) :
    (pathBits v es).length=(es.map (fun e => e.1+e.2)).sum+25*v*es.length+4*es.length^2+
      4*es.length+36*v^2+6*v := by
  rw [pathBits,List.length_append,original_length,sync_length]
  ring

theorem output_time (v : ℕ) (es : List (ℕ × ℕ)) : let D := (pathBits v es).length
    5*D+16≤passTime v es ∧ passTime v es≤12*D+16 := by
  dsimp only
  rw [path_length,exact_time]
  constructor <;> nlinarith only [Nat.zero_le v,Nat.zero_le es.length,Nat.zero_le (es.length^2),
    Nat.zero_le (v^2),Nat.zero_le (v*es.length),Nat.zero_le (es.map (fun e => e.1+e.2)).sum]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathPassLayout

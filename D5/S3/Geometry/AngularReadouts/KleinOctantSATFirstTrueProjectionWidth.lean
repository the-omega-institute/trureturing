/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueProjectionWidth
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueProjectionWidth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Separate clause width from source length. The row contribution is at most the squared clause length, giving a linear directory length at every fixed clause width, including sparse variable names. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionLength

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionWidth
open Complexity.SAT
open KleinOctantSATFirstTrueRowCounter (scan probe probe_spec countRow count_edges)
open KleinOctantSATFirstTrueVertexNumbers (nameList sorted_names flatten_count)
open KleinOctantSATFirstTrueProjectionBlocks (assembleBlocks directory_eq blocks)
open KleinOctantSATFirstTrueProjectionDirectory (directory)
open KleinOctantSATFirstTrueProjectionLength (bits block_length)
set_option autoImplicit false

private theorem scan_bound (c seen : Clause) (j e t : ℕ) : (scan c seen j e t).1 ≤ e+c.length*(j+seen.length+c.length) := by
  induction c generalizing j e t seen with
  | nil => simp [scan]
  | cons l c ih =>
    let next := if l∈seen then seen else l::seen
    let flag := if KleinOctantSATFirstTrueColumnCount.flip l∈seen then 0 else 1
    have size : next.length ≤ seen.length+1 := by dsimp [next]; split_ifs <;> simp
    have cap : flag≤1 := by dsimp [flag]; split_ifs <;> decide
    have h := ih next (j+1) (e+j+(seen.length+flag)) (t+seen.length)
    have mul := Nat.mul_le_mul_left c.length (show j+1+next.length+c.length ≤ j+1+(seen.length+1)+c.length by omega)
    simp only [scan,probe_spec,decide_eq_true_eq,List.length_cons]
    change (scan c next (j+1) (e+j+(seen.length+flag)) (t+seen.length)).1≤_
    nlinarith only [h,mul,cap]

theorem row_bound (c : Clause) : (countRow c).1 ≤ c.length^2 := by
  simpa [countRow,pow_two] using scan_bound c [] 0 0 0

theorem edges_of_width (f : CNF) (w : ℕ) (h : ∀ c∈f, c.length≤w) :
    (f.map (fun c => (countRow c).1)).sum ≤ w*f.flatten.length := by
  induction f with
  | nil => simp
  | cons c f ih =>
    have hc : (countRow c).1 ≤ w*c.length := (row_bound c).trans (by rw [pow_two]; exact Nat.mul_le_mul_right c.length (h c (by simp)))
    have hf := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simpa only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,Nat.mul_add] using Nat.add_le_add hc hf

private theorem names_bits (f : CNF) : ((nameList f).map (fun x => 15+4*x)).sum≤15*(encode f).length := by
  have fields (xs : List ℕ) : (xs.map (fun x => 15+4*x)).sum ≤ 15*(KleinOctantSATFirstTrueNameDirectory.fields xs).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [KleinOctantSATFirstTrueNameDirectory.fields,List.flatMap_cons,List.length_append,Complexity.SATBounds.writeNat_length,
        List.map_cons,List.sum_cons] at ih ⊢
      omega
  have d := KleinOctantSATFirstTrueNameDirectoryMachine.directory_length f
  rw [KleinOctantSATFirstTrueNameDirectoryMachine.layout,List.length_append] at d
  exact (fields _).trans (Nat.mul_le_mul_left 15 (by omega))

theorem directory_of_width (f : CNF) (w : ℕ) (h : ∀ c∈f, c.length≤w) :
    (directory f).length ≤ 192*w*f.flatten.length+2350*(encode f).length+120 := by
  let ns := nameList f
  let m := f.flatten.length
  let q := ns.length+f.length
  let v := 2*ns.length+m+q
  let edges := (f.map fun c => (countRow c).1).sum
  let L := (encode f).length
  have hv := (KleinOctantSATFirstTrueSignedTable.bounds f).1
  have hq := (KleinOctantSATFirstTrueTable.graph_bounds f).2.2
  have equiv : ns.length=(KleinOctantSATClauseFreeVariables.names f).card := by simp [ns,sorted_names]
  have size : (KleinOctantSATFirstTrueSignedTable.table f).vertices=v := by
    simp [KleinOctantSATFirstTrueSignedTable.table,KleinOctantSATFirstTrueTable.width,KleinOctantSATFirstTrueTable.quota,
      v,m,q,equiv,flatten_count,Nat.mul_comm]
  rw [size] at hv
  change (KleinOctantSATClauseFreeVariables.names f).card+f.length≤L at hq
  rw [←equiv] at hq
  change q≤L at hq
  have mBound := KleinOctantSATClauseQuotaReduction.counts f
  rw [flatten_count] at mBound
  have hm : m≤L := by dsimp [m,L]; omega
  have hn : ns.length≤L := by change ns.length+f.length≤L at hq; omega
  have hw := edges_of_width f w h
  have names := names_bits f
  change edges≤w*m at hw
  change v≤4*L at hv
  change (ns.map (fun x => 15+4*x)).sum ≤ 15*L at names
  rw [←directory_eq]
  change (bits (blocks ns m q (ns.length+edges+(2*ns.length+m)))).length≤_
  rw [block_length]
  change _+5*m+6*q+5*v+192*(ns.length+edges+(2*ns.length+m)+2*v)+120≤192*w*m+2350*L+120
  rw [Nat.mul_assoc 192 w m]
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionWidth

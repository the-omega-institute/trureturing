/- GID: D5/S3/Geometry/AngularReadouts/UnitSlabGraphFile
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitSlabGraphFile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The unit-slab three-colouring reduction produces a binary rectangular input of explicitly bounded length and has short coordinate certificates exactly for colourable graphs. -/
import D5.S3.Geometry.AngularReadouts.RectangularQueryFile
import D5.S3.Geometry.AngularReadouts.UnitSlabRecords

namespace D5.S3.Geometry.AngularReadouts.UnitSlabGraphFile
open RectangularQueryFile IntervalGraphCompiler IntervalTape UnitSlabRecords SparseSlotGraphReduction
set_option autoImplicit false
variable {v : ℕ}

def query (es : List (Edge v)) : Query :=
  let n := IntervalGraphCompiler.length es
  ⟨n,box n,1,(compile es).map SlotCompletion.shift,full n pin⟩

theorem reduction (es : List (Edge v)) :
    (∃ c : Coloring v, Proper c es) ↔
      ∃ proof : List Bool, proof.length≤(file (query es)).length ∧ verifyFile (file (query es)) proof=true :=
  (UnitSlabRecords.graph es).symm.trans (short_certificate (query es))

private theorem many {I : Type*} (xs : List I) (f : I → List ℕ) (b : ℕ)
    (h : ∀ i∈xs, fieldCost (f i)≤b) : fieldCost (xs.flatMap f)≤b*xs.length := by
  induction xs with
  | nil => simp [fieldCost]
  | cons i xs ih =>
    have a := h i (by simp)
    have t := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    rw [List.flatMap_cons,append_cost,List.length_cons,Nat.mul_succ]
    omega

theorem output_bits (es : List (Edge v)) :
    let n := 6*v+7*es.length
    (file (query es)).length≤(8*n.size+40)*(n+1) := by
  let n := IntervalGraphCompiler.length es
  let ws := (compile es).map SlotCompletion.shift
  obtain ⟨fiber⟩ := compiled_fiber (fun _ => 0) es
  have winCount : ws.length≤n := by simp [ws,n,window_count,IntervalGraphCompiler.length]; omega
  have win (w : Window) (hw : w∈ws) : fieldCost (windowFields w)≤4*n.size+7 := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    obtain ⟨ord,le⟩ := fiber.windows_fit _ hu
    have a : u.first.size≤n.size := Nat.size_le_size (ord.trans le)
    have b : u.last.size≤n.size := Nat.size_le_size le
    have c : (SlotCompletion.shift u).color.val.size≤2 := Nat.size_le.mpr (by have := (SlotCompletion.shift u).color.isLt; omega)
    change 2*u.first.size+1+(2*u.last.size+1+(2*(SlotCompletion.shift u).color.val.size+1+0))≤_
    omega
  have pinLen : (full n pin).entries.length=n := by simp [full]
  have ps := many (full n pin).entries pinFields (2*n.size+15) (by
    intro x _
    have i := Nat.size_le_size x.1.isLt.le
    have l : x.2.val.1.val.size≤3 := Nat.size_le.mpr x.2.val.1.isLt
    have r : x.2.val.2.val.size≤3 := Nat.size_le.mpr x.2.val.2.isLt
    simp only [fieldCost,pinFields,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rw [pinLen] at ps
  have winTotal := (many ws windowFields _ win).trans (Nat.mul_le_mul_left _ winCount)
  have coord := coordinate_bits n
  have wcBits := Nat.size_le_size winCount
  rw [RectangularQueryFile.length]
  change fieldCost (([n,(box n).1,(box n).1,1,1,ws.length]++ws.flatMap windowFields)++
    (full n pin).entries.flatMap pinFields)≤(8*n.size+40)*(n+1)
  rw [append_cost,append_cost]
  simp only [fieldCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,show (1:ℕ).size=1 by decide] at *
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
  omega

end D5.S3.Geometry.AngularReadouts.UnitSlabGraphFile

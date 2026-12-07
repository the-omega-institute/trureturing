/- GID: D5/S3/Geometry/AngularReadouts/GridPortPartition
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/GridPortPartition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The grid's single conditional sum over all raw port interiors and data leaves contracts to the product on shared sites. -/
import D5.S3.Geometry.AngularReadouts.LatticePortPartition
import D5.S3.Geometry.AngularReadouts.GridIncidence

namespace D5.S3.Geometry.AngularReadouts.GridPortPartition
open D5.S3.Geometry.AngularReadouts
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open GridIncidence LatticePortExport RawBilinearPort RawIncidenceGluing
open scoped Classical
set_option autoImplicit false

variable {n : ℕ}
abbrev Part (n : ℕ) := PortId n ⊕ Cell n
private abbrev lengthOf (p : PortId n) := (parameters (GridIncidence.port p).matrix).1.length

def Inner : Part n → Type
  | .inl p => LatticePortSites.Interior (lengthOf p)
  | .inr _ => Unit

def Edges : Part n → Type
  | .inl p => Slot (lengthOf p)
  | .inr _ => Unit

instance (k : Part n) : Fintype (Inner k) := by cases k <;> unfold Inner <;> infer_instance
instance (k : Part n) : DecidableEq (Inner k) := by cases k <;> unfold Inner <;> infer_instance
instance (k : Part n) : Fintype (Edges k) := by cases k <;> unfold Edges <;> infer_instance

private def terminal (p : PortId n) (b : Bool) : GridIncidence.Site n :=
  if b then (GridIncidence.port p).second else (GridIncidence.port p).first

private def attach (c : Cell n) : GridIncidence.Site n := .inl (.reader c)

def part (X : Cell n → ℚ) : (k : Part n) → Gadget (GridIncidence.Site n) (Inner k) (Edges k)
  | .inl p => {
    left := fun k => ((LatticePortSites.endpoints _ k).1).map (terminal p) id
    right := fun k => ((LatticePortSites.endpoints _ k).2).map (terminal p) id
    parameter := fun k => atSlot (parameters (GridIncidence.port p).matrix).1
      (parameters (GridIncidence.port p).matrix).2 k }
  | .inr c => { left := fun _ => .inr (), right := fun _ => .inl (attach c), parameter := fun _ => X c }

private theorem port_conditional (X : Cell n → ℚ) (p : PortId n) (a : GridIncidence.Site n → Address) :
    conditional (part X (.inl p)) a =
      value (GridIncidence.port p).matrix (a (terminal p false)) (a (terminal p true)) := by
  let A := (GridIncidence.port p).matrix
  rw [← LatticePortPartition.conditional_export A]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.prod_congr rfl
  intro e _
  have read (s : LatticePortSites.Site (lengthOf p)) :
      Sum.elim a h (s.map (terminal p) id) =
        Sum.elim (LatticePortSites.pins (a (terminal p false)) (a (terminal p true))) h s := by
    rcases s with b|v
    · cases b <;> rfl
    · rfl
  exact congrArg₂ (coupling _) (read _) (read _)

private theorem leaf_conditional (X : Cell n → ℚ) (c : Cell n) (a : GridIncidence.Site n → Address) :
    conditional (part X (.inr c)) a = CenterLeafFilter.leaf (a (attach c)) (X c) := by
  change (∑ h : Unit → Address, ∏ _ : Unit, coupling (X c) (h ()) (a (attach c))) = _
  simp only [Fintype.prod_unique]
  unfold CenterLeafFilter.leaf
  refine Fintype.sum_equiv (Equiv.funUnique Unit Address) _ _ (fun h => ?_)
  unfold coupling
  simp only [Equiv.funUnique_apply,D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame.Vertex.dot]
  ac_rfl

/-- Shared sites can be assigned arbitrarily, including sites that are terminals
of many different ports. Data leaf endpoints and port interiors are all summed together. -/
theorem conditional_grid (X : Cell n → ℚ) (a : GridIncidence.Site n → Address) :
    conditional (glue (part X)) a =
      (∏ p : PortId n, value (GridIncidence.port p).matrix (a (terminal p false)) (a (terminal p true))) *
      ∏ c : Cell n, CenterLeafFilter.leaf (a (attach c)) (X c) := by
  rw [conditional_glue,Fintype.prod_sum_type]
  simp only [port_conditional,leaf_conditional]

end D5.S3.Geometry.AngularReadouts.GridPortPartition

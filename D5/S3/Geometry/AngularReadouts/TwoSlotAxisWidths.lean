/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotAxisWidths
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotAxisWidths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Of the 147 directed palettes, 98 give a unique valid gate per unordered axis orbit and 49 allow two; every orbit also contains a rejected orientation. -/
import D5.S3.Geometry.AngularReadouts.BlueprintAxisAction
import D5.S3.Geometry.AngularReadouts.TwoSlotDifferenceClasses

namespace D5.S3.Geometry.AngularReadouts.TwoSlotAxisWidths
open BlueprintAxisAction BlueprintRayAddress IntervalBlueprintSlots IntervalSlotReader
open FreeSlotPolynomial TwoSlotDifferenceClasses
set_option autoImplicit false

private def members : Fin 15 → List Gate :=
  ![[0,21,42],[1,2,20,22,40,41],[3,23,43],[4,8,17,25,34,38],[5,10,16,26,32,37],
    [6,9,18,24,33,36],[7,11,19,27,35,39],[12,14,28,29,45,46],[13,30,44],[15,31,47],
    [48,53,58],[49,50,52,54,56,57],[51,55,59],[60,61,62],[63]]

private def index : Gate → Fin 15 :=
  ![0,1,1,2,3,4,5,6,3,5,4,6,7,8,7,9,4,3,5,6,1,0,1,2,5,3,4,6,7,7,8,9,
    4,5,3,6,5,4,3,6,1,1,0,2,8,7,7,9,10,11,11,12,11,10,11,12,11,11,10,12,13,13,13,14]
private def classOf (k : Block) := index (frameRead 0 k).1

theorem partition : ∀ k, orbit k = (members (classOf k)).toFinset := by decide +kernel
private theorem covered : ∀ j, ∃ k, classOf k=j := by decide +kernel

/-- Slot and residue together determine an ordered gate. -/
theorem observation_injective :
    Function.Injective (fun g : Gate => (name (slot g),modNine g)) := by decide +kernel

def accepted (a b : Name) (g : Gate) := decide (name (slot g)=a ∨ name (slot g)=b)
private def hits (a b : Name) (j : Fin 15) := ((members j).filter (accepted a b)).length
def width (a b : Name) := Finset.univ.sup (hits a b)

theorem fiber (a b : Name) (k : Block) :
    ((orbit k).filter (fun g => accepted a b g)).card=hits a b (classOf k) := by
  rw [partition]
  have nodup : ∀ i, (members i).Nodup := by decide
  simpa [hits,List.toFinset_filter] using
    (List.toFinset_card_of_nodup ((nodup (classOf k)).filter (accepted a b)))

theorem maximum (a b : Name) :
    (∀ k, ((orbit k).filter (fun g => accepted a b g)).card ≤ width a b) ∧
    ∃ k, ((orbit k).filter (fun g => accepted a b g)).card = width a b := by
  simp only [fiber]
  refine ⟨fun k => Finset.le_sup (s:=Finset.univ) (f:=hits a b) (Finset.mem_univ (classOf k)),?_⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (hits a b)
  obtain ⟨k,hk⟩ := covered j
  exact ⟨k,by rw [hk]; exact hj.symm⟩

def isDirected (a b : Name) : Bool :=
  [Kind.sevenEight,.oneFive,.twoFour].contains (kind a b)

private theorem outside : ∀ a b, isDirected a b=true → ∀ j,
    (members j).any (fun g => !(accepted a b g))=true := by decide +kernel

theorem has_rejection (a b : Name) (h : isDirected a b=true) (k : Block) :
    ∃ g ∈ orbit k, accepted a b g=false := by
  simpa [partition] using List.any_eq_true.mp (outside a b h (classOf k))

private def sorted (a b : Name) := (8*a.val.1.val+a.val.2.val) < (8*b.val.1.val+b.val.2.val)
private instance (a b : Name) : Decidable (sorted a b) := inferInstanceAs (Decidable (_ < _))
def tally (k : Kind) (w : ℕ) := (Finset.univ.filter (fun p : Name × Name =>
  sorted p.1 p.2 ∧ kind p.1 p.2=k ∧ width p.1 p.2=w)).card

theorem tallies : tally .sevenEight 1=32 ∧ tally .sevenEight 2=17 ∧
    tally .oneFive 1=34 ∧ tally .oneFive 2=15 ∧ tally .twoFour 1=32 ∧ tally .twoFour 2=17 := by
  decide +kernel

end D5.S3.Geometry.AngularReadouts.TwoSlotAxisWidths

/- GID: D5/S3/Geometry/AngularReadouts/BlueprintAxisAction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BlueprintAxisAction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A six-state axis permutation propagates through native ray peeling at every depth, including invalid boundary directions. -/
import D5.S3.Geometry.AngularReadouts.BlueprintAxisInformation

namespace D5.S3.Geometry.AngularReadouts.BlueprintAxisAction
open BlueprintAxisInformation BlueprintRayAddress IntervalBlueprintSlots IntervalSlotReader
set_option autoImplicit false

/-- Output child and residual axis order in the child's coordinates. -/
def child : Fin 6 → Fin 4 → Fin 4 × Fin 6 :=
  ![![(0,0),(1,0),(2,0),(3,0)], ![(0,1),(2,0),(3,0),(1,0)],
    ![(0,2),(3,0),(1,0),(2,0)], ![(0,5),(1,3),(3,3),(2,3)],
    ![(0,3),(2,3),(1,3),(3,3)], ![(0,4),(3,3),(2,3),(1,3)]]

def turn : Fin 6 → Word → Word
  | _, [] => []
  | i, d::ds => (child i d).1 :: turn (child i d).2 ds

theorem peel_axes (p : Ray) (i : Fin 6) :
    peel (axes p i) = (peel p).map (fun (d,q) => ((child i d).1,axes q (child i d).2)) := by
  obtain ⟨x,y,z⟩ := p
  fin_cases i <;> simp [axes,peel,add_comm,or_comm,or_left_comm,and_comm,and_left_comm]
  all_goals split_ifs <;> first | (exfalso; omega) | simp [child]

theorem read_axes (n : ℕ) (p : Ray) (i : Fin 6) :
    read n (axes p i) = (read n p).map (turn i) := by
  induction n generalizing p i with
  | zero => rfl
  | succ n ih =>
    simp only [BlueprintRayAddress.read,peel_axes]
    cases hp : peel p with
    | none => rfl
    | some dq =>
      obtain ⟨d,q⟩ := dq
      change ((read n (axes q (child i d).2)).bind (fun tail => some ((child i d).1 :: tail))) =
        ((read n q).bind (fun tail => some (d::tail))).map (turn i)
      rw [ih]
      cases read n q <;> rfl

def turnBlock (i : Fin 6) (k : Block) : Block :=
  let (a,j) := child i k.1
  let (b,l) := child j k.2.1
  (a,b,(child l k.2.2).1)

theorem turn_digits (i : Fin 6) (k : Block) : turn i (digits k)=digits (turnBlock i k) := rfl

def gateOf (p : Ray) : Option Gate := do
  let [a,b,c] ← read 3 p | none
  return (frameRead 0 (a,b,c)).1

def orbit (k : Block) : Finset Gate :=
  Finset.univ.image (fun i => (frameRead 0 (turnBlock i k)).1)

/-- Every successful three-digit read has precisely this collection of gates
    under coordinate permutations, independently of its continuation. -/
theorem orbit_exact (p : Ray) (k : Block) (h : read 3 p=some (digits k)) :
    ∀ g, g ∈ orbit k ↔ ∃ i, gateOf (axes p i)=some g := by
  intro g
  simp only [orbit,Finset.mem_image,Finset.mem_univ,true_and]
  apply exists_congr
  intro i
  simp only [gateOf,read_axes,h,Option.map_some,turn_digits]
  exact Option.some_inj.symm

theorem orbit_witness (k : Block) : read 3 (encode (digits k))=some (digits k) := by
  simpa [scale,digits] using read_scaled (digits k) 1 (by decide)

end D5.S3.Geometry.AngularReadouts.BlueprintAxisAction

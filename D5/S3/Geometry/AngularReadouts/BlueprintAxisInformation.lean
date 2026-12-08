/- GID: D5/S3/Geometry/AngularReadouts/BlueprintAxisInformation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BlueprintAxisInformation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A native three-digit ray frame distinguishes all six permutations of a single axis triple modulo nine, and one six-state ordering tag suffices for every frame. -/
import D5.S3.Geometry.AngularReadouts.IntervalBlueprintSlots

namespace D5.S3.Geometry.AngularReadouts.BlueprintAxisInformation
open BlueprintRayAddress IntervalBlueprintSlots IntervalSlotReader
set_option autoImplicit false

/-- The ordered reader starts with the chapter's offset zero. Boundary
    directions rejected by the native three-digit reader retain that status. -/
def firstFrame (p : Ray) : Option (Fin 9) := do
  let [a,b,c] ← read 3 p | none
  return modNine (frameRead 0 (a,b,c)).1

def axes (p : Ray) : Fin 6 → Ray :=
  let (x,y,z) := p
  ![(x,y,z),(z,x,y),(y,z,x),(x,z,y),(y,x,z),(z,y,x)]

def key (p : Ray) : Ray :=
  let (x,y,z) := p
  let lo := min x (min y z)
  let hi := max x (max y z)
  (lo,x+y+z-lo-hi,hi)

theorem key_invariant (p : Ray) (i : Fin 6) : key (axes p i)=key p := by
  obtain ⟨x,y,z⟩ := p
  fin_cases i <;> simp [axes,key,add_comm,add_left_comm,min_comm,min_left_comm,max_comm,max_left_comm]

/-- Resolving equal entries by these weak comparisons gives a total encoder. -/
def tag (p : Ray) : Fin 6 :=
  let (x,y,z) := p
  if x≤y then
    if y≤z then 0 else if x≤z then 3 else 2
  else if x≤z then 4 else if y≤z then 1 else 5

theorem restore (p : Ray) : axes (key p) (tag p)=p := by
  obtain ⟨x,y,z⟩ := p
  simp only [tag]
  split_ifs <;> simp [key,axes,Prod.ext_iff] <;> omega

/-- A successful native frame is already enough to force six distinguishable
    states of information in addition to any permutation-invariant observation. -/
theorem six_residues : ∀ i : Fin 6, firstFrame (axes (6,8,4) i) =
    some (![4,0,2,3,5,7] i) := by decide +kernel

theorem tags_needed {S T : Type*} [Fintype T] (obs : Ray → S)
    (invariant : ∀ p i, obs (axes p i)=obs p) (label : Ray → T)
    (decode : S → T → Option (Fin 9))
    (correct : ∀ p, firstFrame p ≠ none → decode (obs p) (label p)=firstFrame p) :
    6 ≤ Fintype.card T := by
  let p : Ray := (6,8,4)
  have valid (i : Fin 6) : firstFrame (axes p i) ≠ none := by rw [six_residues]; simp
  have inj : Function.Injective (fun i : Fin 6 => label (axes p i)) := by
    intro i j eq
    change label (axes p i)=label (axes p j) at eq
    have hi := correct _ (valid i)
    have hj := correct _ (valid j)
    rw [invariant,eq] at hi
    rw [invariant] at hj
    have values := hi.symm.trans hj
    rw [six_residues,six_residues] at values
    exact (show Function.Injective (![4,0,2,3,5,7] : Fin 6 → Fin 9) by decide)
      (Option.some.inj values)
  simpa using Fintype.card_le_of_injective _ inj

theorem six_suffice (p : Ray) : firstFrame (axes (key p) (tag p))=firstFrame p :=
  congrArg firstFrame (restore p)

end D5.S3.Geometry.AngularReadouts.BlueprintAxisInformation

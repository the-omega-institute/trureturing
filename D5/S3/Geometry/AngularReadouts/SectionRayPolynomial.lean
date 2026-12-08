/- GID: D5/S3/Geometry/AngularReadouts/SectionRayPolynomial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SectionRayPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rectangular shared-slot polynomial specializes to the accepted-ray count at one and is homogeneous of the frame degree. Feasibility characterizes its nonvanishing. -/
import D5.S3.Geometry.AngularReadouts.SectionRayBoxSum
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace D5.S3.Geometry.AngularReadouts.SectionRayPolynomial
open MvPolynomial SectionRayBoxSum SectionRayWeights IntervalBlueprintSlots
open FreeSlotPolynomial (Name name)
open BlueprintRayAddress ProjectiveRayTerminal IntervalSlotReader IntervalTape SparsePinnedRay SparseSlotOrientations
set_option autoImplicit false
variable {n : ℕ}

noncomputable def polynomial (ps : Pins n) (ws : List Window) (c : Fin 3) (X Y Z : ℕ) :=
  compute (fun s => MvPolynomial.X (R:=ℚ) (name s)) ps ws c X Y Z

def witnesses (ps : Pins n) (ws : List Window) (c : Fin 3) (X Y Z : ℕ) :=
  (Finset.Iic ((X,Y,Z) : Ray)).filter fun p => verify ps ws c p=true

private theorem accepted (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray)
    (yes : verify ps ws c p=true) : ∃ gs : List Gate, gs.length=n ∧
      ∀ {R : Type} [CommSemiring R] (row : Slot → R), native row ps ws c p=product row gs := by
  obtain ⟨bs,read,_,_⟩ := (verify_iff ..).mp yes
  have len := ((primitive_iff ..).mp read).1
  rw [SortedRayRecords.word_size] at len
  have size : (gates c bs).length=n := by rw [gates_length]; omega
  refine ⟨_,size,?_⟩
  intro R _ row
  simp only [native,yes,ite_true,read,Option.bind_some,SortedRayRecords.parse_word,
    Option.map_some,Option.getD_some]
  simpa only [size] using term_eq row (gates c bs)

theorem unit_count (R : Type) [CommSemiring R] (ps : Pins n) (ws : List Window) (c : Fin 3) (X Y Z : ℕ) :
    compute (fun _ => (1:R)) ps ws c X Y Z=((witnesses ps ws c X Y Z).card : R) := by
  rw [exact_box,witnesses,←Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro p _
  by_cases yes : verify ps ws c p=true
  · obtain ⟨gs,_,weight⟩ := accepted ps ws c p yes
    simp [weight,yes,product]
  · simp [native,yes]

theorem specialize {R : Type} [CommRing R] [Algebra ℚ R] (v : Name → R) (ps : Pins n)
    (ws : List Window) (c : Fin 3) (X Y Z : ℕ) :
    aeval v (polynomial ps ws c X Y Z)=compute (fun s => v (name s)) ps ws c X Y Z := by
  rw [polynomial,exact_box,exact_box,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases yes : verify ps ws c p=true
  · obtain ⟨gs,_,same⟩ := accepted ps ws c p yes
    simp [same,product,map_list_prod,List.map_map,Function.comp_def]
  · simp [native,yes]

theorem at_one (ps : Pins n) (ws : List Window) (c : Fin 3) (X Y Z : ℕ) :
    aeval (fun _ : Name => (1:ℚ)) (polynomial ps ws c X Y Z)=(witnesses ps ws c X Y Z).card := by
  rw [specialize,unit_count]

theorem nonzero (ps : Pins n) (ws : List Window) (c : Fin 3) (X Y Z : ℕ) :
    polynomial ps ws c X Y Z≠0 ↔ BoxWitnessSearch.rectangular ps ws c (X,Y,Z)=true := by
  rw [BoxWitnessSearch.accepts]
  constructor
  · intro nz
    by_contra! no
    apply nz
    rw [polynomial,exact_box]
    apply Finset.sum_eq_zero
    intro p hp
    have bad := no p (Finset.mem_Iic.mp hp)
    simp [native,bad]
  · rintro ⟨p,box,ok⟩ zero
    have eval := at_one ps ws c X Y Z
    rw [zero,map_zero] at eval
    have card := Finset.card_pos.mpr (show (witnesses ps ws c X Y Z).Nonempty from
      ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr box,ok⟩⟩)
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt card)) eval.symm

theorem homogeneous (ps : Pins n) (ws : List Window) (c : Fin 3) (X Y Z : ℕ) :
    (polynomial ps ws c X Y Z).IsHomogeneous n := by
  rw [polynomial,exact_box]
  apply IsHomogeneous.sum
  intro p _
  by_cases yes : verify ps ws c p=true
  · obtain ⟨gs,len,wt⟩ := accepted ps ws c p yes
    rw [wt,←len]
    clear len wt
    induction gs with
    | nil => exact isHomogeneous_one ..
    | cons g gs ih =>
      simpa only [product,List.map_cons,List.prod_cons,List.length_cons,Nat.add_comm 1] using
        (isHomogeneous_X ℚ (name (slot g))).mul ih
  · simp only [native,ite_eq_right yes]
    exact isHomogeneous_zero ..

theorem degree (ps : Pins n) (ws : List Window) (c : Fin 3) (X Y Z : ℕ)
    (yes : BoxWitnessSearch.rectangular ps ws c (X,Y,Z)=true) :
    (polynomial ps ws c X Y Z).totalDegree=n :=
  (homogeneous ..).totalDegree ((nonzero ..).mpr yes)

end D5.S3.Geometry.AngularReadouts.SectionRayPolynomial

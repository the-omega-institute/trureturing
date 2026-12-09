/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantUnrestrictedSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantUnrestrictedSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The original simultaneous carry transfer with independent bit weights equals a sum over all grid arrays. Its degree-zero auxiliary words contribute exactly once. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantGridReadback
import D5.S3.Geometry.AngularReadouts.KleinOctantGridClauseSelection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantUnrestrictedSum
set_option autoImplicit false

open KleinOctantEndpointLifts KleinOctantSynchronousRows KleinOctantSynchronousWeights KleinOctantGridReadback
open KleinOctantClauseLayout KleinOctantClauseReduction KleinOctantGridClauseSelection TernarySupportTransfer
variable {m n : ℕ} {R : Type*} [CommSemiring R]
noncomputable def denominator (m n : ℕ) : Fin (width m n) → Digit :=
  ((unique_word _ _ (@capacity m n)).exists).choose

theorem denom_value : readWord (denominator m n)=3*scale m n :=
  ((unique_word _ _ (@capacity m n)).exists).choose_spec

theorem denom_pos : 0<readWord (denominator m n) := by rw [denom_value]; unfold scale; positivity

abbrev Weight (m n : ℕ) (R : Type*) := Fin (m+1) → Fin 107 → Fin (width m n) → Bool → R

noncomputable def eval (W : Weight m n R) : R := by
  classical
  exact wires lines (denominator m n) (columnWeight (fun h i j t => W i j h (decide (t.val=1))))
    (fun S => if accepted S then 1 else 0) (fun _ => 0,Finset.univ)

def term (W : Weight m n R) (a : KleinOctantGridReadback.Array m) :=
  ∏ i, ∏ j, ∏ h : Fin (width m n), W i j h ((num n a i j).testBit h.val)

noncomputable def grids : {w : Word m (width m n) // admissible (denominator m n) w} ≃
    Grids m (3*scale m n) :=
  (correspondence denom_pos).trans (Equiv.subtypeEquivRight (fun _ => by rw [denom_value]))

theorem physical (w : {w : Word m (width m n) // admissible (denominator m n) w}) :
    (grids w).val=phys (denominator m n) w.val := rfl

private theorem read_bit (w : Word m (width m n)) (i j h) :
    (num n (phys (denominator m n) w) i j).testBit h.val=decide ((w h (KleinOctantSynchronousRows.physical i j)).val=1) := by
  let s := fun h => w h (KleinOctantSynchronousRows.physical i j)
  have eq : phys (denominator m n) w i j=(readWord s:ℚ)/(3*(scale m n:ℚ)) := by
    simp [phys,value,s,denom_value]
  have nz : (3*(scale m n:ℚ))≠0 := by unfold scale; positivity
  simp only [num,eq,mul_div_cancel₀ _ nz,Nat.floor_natCast]
  have bit := KleinOctantPhysicalCube.middle 0 0 s h
  simpa [KleinOctantPhysicalCube.padded,s] using bit

open scoped Classical in
theorem expansion (W : Weight m n R) :
    letI : Fintype (Grids m (3*scale m n)) := Fintype.ofEquiv _ grids
    eval W=∑ a : Grids m (3*scale m n), term W a.val := by
  classical
  let : Fintype (Grids m (3*scale m n)) := Fintype.ofEquiv _ grids
  let weight := fun (h : Fin (width m n)) (i : Fin (m+1)) (j : Fin 107) (v : Digit) => W i j h (decide (v.val=1))
  let F (w : Word m (width m n)) := ∏ h, columnWeight weight h (w h)
  have e : eval W=∑ w : Word m (width m n), if admissible (denominator m n) w then F w else 0 := by
    refine (unrestricted (@denom_pos m n) weight).trans ?_
    apply Finset.sum_congr rfl
    intro w _
    unfold admissible
    split <;> simp_all [F]
  rw [e,←Finset.sum_filter]
  refine (Finset.sum_subtype _ (p:=admissible (denominator m n)) (F:=inferInstanceAs (Fintype {w : Word m (width m n) // admissible (denominator m n) w})) (fun w => by simp) F).trans ?_
  apply Fintype.sum_equiv grids
  intro w
  simp only [physical,term,read_bit,F,columnWeight,weight]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_comm]


end D5.S3.Geometry.AngularReadouts.KleinOctantUnrestrictedSum

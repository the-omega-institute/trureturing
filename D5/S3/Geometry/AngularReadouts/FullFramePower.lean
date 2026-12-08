/- GID: D5/S3/Geometry/AngularReadouts/FullFramePower
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FullFramePower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: If the coordinate bound and windows accept all fixed-length gate records, the shared-table polynomial is a pure power. Its rational polynomial substitutions cannot yield a positive-order permanent at any frame count above one. -/
import D5.S3.Geometry.AngularReadouts.FrameMatchingBudget

namespace D5.S3.Geometry.AngularReadouts.FullFramePower
open BoundedSlotPermanent SharedSlotPermanentBarrier PrimitiveGateReduction BlueprintRayAddress
open RunCoefficientWitness MvPolynomial SaturatedSlotMultiplicity IntervalSlotReader IntervalTape
set_option autoImplicit false
variable {v n : ℕ}

theorem power (B T : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (all : ∀ a : Fin T → Gate, address c (List.ofFn a)≤((B,B,B) : Ray) ∧ SlotCompletion.tests (List.ofFn a) ws) :
    BoxCoefficientTickets.polynomial B (3*T) c ws row =
      (∑ g : Gate, monomial (index (row (slot g)).2) ((row (slot g)).1 : ℚ))^T := by
  classical
  rw [frame_sum]
  simp only [all,and_self,ite_true]
  rw [← Fintype.prod_sum (fun (_ : Fin T) (g : Gate) =>
    monomial (index (row (slot g)).2) ((row (slot g)).1 : ℚ))]
  simp

private theorem linear (x : Fin n) : degreeOf (x,x) (Statement.perm ℚ n)=1 := by
  classical
  have hi : degreeOf (x,x) (Statement.perm ℚ n)≤1 := by
    apply degreeOf_le_iff.mpr
    intro m hm
    rw [permanent_support] at hm
    obtain ⟨π,_,rfl⟩ := Finset.mem_image.mp hm
    rw [entry]; split <;> decide
  let idPerm : Equiv.Perm (Fin n) := 1
  have member : matching idPerm∈(Statement.perm ℚ n).support := mem_support_iff.mpr (ne_zero_of_eq_one (matching_coeff _))
  have lo := monomial_le_degreeOf (x,x) member
  exact hi.antisymm (by simpa [entry,idPerm] using lo)

theorem excludes (x : Fin n) (B T : ℕ) (many : 2≤T) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (all : ∀ a : Fin T → Gate, address c (List.ofFn a)≤((B,B,B) : Ray) ∧ SlotCompletion.tests (List.ofFn a) ws)
    (f : Fin v → MvPolynomial (Cell n) ℚ) :
    aeval f (BoxCoefficientTickets.polynomial B (3*T) c ws row)≠Statement.perm ℚ n := by
  intro eq
  rw [power B T c ws row all,map_pow] at eq
  let p := aeval f (∑ g : Gate, monomial (index (row (slot g)).2) ((row (slot g)).1 : ℚ))
  change p^T=Statement.perm ℚ n at eq
  have nonzero : p≠0 := by
    intro hz
    have pos : T≠0 := by omega
    rw [hz,zero_pow pos] at eq
    have coef := matching_coeff (1 : Equiv.Perm (Fin n))
    rw [←eq] at coef
    simp at coef
  have deg := congrArg (degreeOf (x,x)) eq
  rw [degreeOf_pow_eq _ _ _ nonzero,linear] at deg
  have divides : T∣1 := ⟨_,deg.symm⟩
  exact (by omega : T≠1) (Nat.dvd_one.mp divides)

/-- With no windows the complete native box accepts all gate words. -/
theorem complete_cube (x : Fin n) (B T : ℕ) (size : 3*2^(3*T)≤B) (many : 2≤T)
    (c : Fin 3) (row : Slot → Entry v) (f : Fin v → MvPolynomial (Cell n) ℚ) :
    aeval f (BoxCoefficientTickets.polynomial B (3*T) c [] row)≠Statement.perm ℚ n := by
  apply excludes x B T many c [] row _ f
  intro a
  have fit := address_bound c (List.ofFn a)
  simp only [List.length_ofFn] at fit
  exact ⟨fit.trans ⟨size,size,size⟩,by simp [SlotCompletion.tests]⟩

end D5.S3.Geometry.AngularReadouts.FullFramePower

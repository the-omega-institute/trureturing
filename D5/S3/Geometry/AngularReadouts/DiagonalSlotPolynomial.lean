/- GID: D5/S3/Geometry/AngularReadouts/DiagonalSlotPolynomial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DiagonalSlotPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual visible-history polynomial with only the diagonal zero slot variable equals its guarded nine-state path contraction. -/
import D5.S3.Geometry.AngularReadouts.DiagonalSlotWiring

namespace D5.S3.Geometry.AngularReadouts.DiagonalSlotPolynomial
open IntervalTape IntervalSlotReader FreeSlotPolynomial FreeSlotPrefixSum DiagonalSlotWiring DiagonalSlotTransfer
open MvPolynomial
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

private def assign (z : Fin n → R) (c : Fin n × Name) : R :=
  if c.2=name (0,0) then z c.1 else 1

noncomputable def marked (n : ℕ) (ws : List Window) : MvPolynomial (Fin n) ℚ :=
  aeval (assign X) (unrestricted n ws)

private theorem zero_name : ∀ g : Gate, name (slot g)=name (0,0) ↔ slot g=(0,0) := by decide

theorem evaluate (m : ℕ) (ws : List Window) (z : Fin (3*m) → R) :
    aeval z (marked (3*m) (SlotVisibleFrame.compile m ws)) =
    ∑ p : Path (3*m), if allowed p (SlotVisibleFrame.compile m ws) then pathWeight z p else 0 := by
  classical
  have subst_eq (c : Fin (3*m) × Name) : aeval z (assign X c : MvPolynomial (Fin (3*m)) ℚ)=assign z c := by
    unfold assign; split <;> simp
  rw [marked,comp_aeval_apply]
  simp_rw [subst_eq]
  rw [FreeSlotPrefixSum.polynomial,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  have step (i : Fin (3*m)) :
      aeval (assign z) (stepWeight (fun j g => (X (j,name (slot g)) : MvPolynomial _ ℚ)) p i)=
        kernel (z i) (p i.castSucc) (p i.succ) := by
    rw [stepWeight,map_sum,← diagonal_step]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : accumulate (p i.castSucc) g=p i.succ <;> simp [h,assign,zero_name]
  unfold score allowed pathWeight
  split_ifs <;> simp [map_prod,step]

end D5.S3.Geometry.AngularReadouts.DiagonalSlotPolynomial

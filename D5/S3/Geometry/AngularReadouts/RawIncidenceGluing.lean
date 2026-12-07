/- GID: D5/S3/Geometry/AngularReadouts/RawIncidenceGluing
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RawIncidenceGluing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Identifying boundary vertices of finitely many angular edge lists preserves their conditional sums when all interior vertices are made private. -/
import D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace D5.S3.Geometry.AngularReadouts.RawIncidenceGluing
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
set_option autoImplicit false

/-- The two endpoints of each edge can name either a visible vertex or an interior vertex. -/
structure Gadget (V H E : Type*) where
  left : E → V ⊕ H
  right : E → V ⊕ H
  parameter : E → ℚ

variable {V I : Type*} {H E : I → Type*} [Fintype I] [DecidableEq I]
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] [∀ i, Fintype (E i)]

def weight {V H E : Type*} [Fintype E] (G : Gadget V H E)
    (v : V → Address) (h : H → Address) : ℚ :=
  ∏ e, coupling (G.parameter e) (Sum.elim v h (G.left e)) (Sum.elim v h (G.right e))

def conditional {V H E : Type*} [Fintype E] [Fintype H] [DecidableEq H]
    (G : Gadget V H E) (v : V → Address) : ℚ := ∑ h, weight G v h

private def includeSite (i : I) : V ⊕ H i → V ⊕ Sigma H
  | .inl v => .inl v
  | .inr h => .inr ⟨i,h⟩

/-- Only the visible labels are shared. The component tag is part of every
interior vertex and every edge in the flattened incidence list. -/
def glue (G : (i : I) → Gadget V (H i) (E i)) : Gadget V (Sigma H) (Sigma E) where
  left e := includeSite e.1 ((G e.1).left e.2)
  right e := includeSite e.1 ((G e.1).right e.2)
  parameter e := (G e.1).parameter e.2

theorem conditional_glue (G : (i : I) → Gadget V (H i) (E i)) (v : V → Address) :
    conditional (glue G) v = ∏ i, conditional (G i) v := by
  classical
  have point (h : Sigma H → Address) :
      weight (glue G) v h = ∏ i, weight (G i) v (fun j => h ⟨i,j⟩) := by
    simp only [weight,Fintype.prod_sigma,glue]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro e _
    cases (G i).left e <;> cases (G i).right e <;> rfl
  unfold conditional
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => Address) _ _ point

/-- Pinning or summing any shared vertex is valid after local substitution. -/
theorem partition_glue [Fintype V] [DecidableEq V]
    (G : (i : I) → Gadget V (H i) (E i)) (visibleWeight : (V → Address) → ℚ) :
    (∑ v, visibleWeight v * conditional (glue G) v) =
    ∑ v, visibleWeight v * ∏ i, conditional (G i) v := by
  simp only [conditional_glue]

end D5.S3.Geometry.AngularReadouts.RawIncidenceGluing

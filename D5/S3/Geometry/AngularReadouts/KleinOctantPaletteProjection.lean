/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPaletteProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPaletteProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four-vertex color chart networks with separate half-integral and signed integer support for every single winner still preserve positive exact-one witnesses and their root weights. Their rational coordinate family projects to the generic permanent and belongs to VNP outside VP. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPaletteSupport
import D5.S3.Geometry.AngularReadouts.KleinOctantOccurrenceWeights
import D5.S3.Geometry.AngularReadouts.KleinOctantPrefixPermanent

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPaletteProjection
open KleinOctantOccurrenceCopy KleinOctantPaletteSupport KleinOctantMaskedAssignments
open KleinOctantPaletteLink (copier)
open KleinOctantUniformFormula KleinOctantOccurrenceWeights ExactOneRookBlocks MvPolynomial
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m)

def configurations := (solutions F copier).trans (assignments (expanded F))

theorem decision : Nonempty (Config (expanded F)) ↔ ∃ a, Satisfies F a := by
  rw [←(configurations F).nonempty_congr]
  exact nonempty_subtype

theorem weighted {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) :
    traceValue (expanded F) (emptyTrace (expanded F)) (liftWeight W)=value F W :=
  trace_preserved F copier W

theorem permanent {n : ℕ} {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R) :
    let G := ExactOnePermutationFormula.formula n
    traceValue (expanded G) (emptyTrace (expanded G)) (liftWeight (KleinOctantPrefixPermanent.weight A))=A.permanent := by
  dsimp only; rw [weighted,KleinOctantPrefixPermanent.projection]

theorem chart_count : 14*(m+3*m*21)+4*(v+3*m*28)=4*v+1232*m := by ring

noncomputable def family : Statement.Family ℚ where
  vars n := Fin (ExactOnePermutationFormula.varCount n)
  poly n :=
    let G := ExactOnePermutationFormula.formula n
    traceValue (expanded G) (emptyTrace (expanded G)) (liftWeight (fun x b => if b then X x else 1))

theorem family_eq : family=KleinOctantPrefixPermanent.rootFamily := by
  let mk (p : ∀ n, MvPolynomial (Fin (ExactOnePermutationFormula.varCount n)) ℚ) :
      Statement.Family ℚ := {vars := fun n => Fin (ExactOnePermutationFormula.varCount n),poly := p}
  apply congrArg mk
  funext n
  exact weighted _ _

theorem classification : family ∈ Statement.VNP ℚ ∧ family ∉ Statement.VP ℚ := by
  rw [family_eq]; exact KleinOctantPrefixPermanent.classification

end D5.S3.Geometry.AngularReadouts.KleinOctantPaletteProjection

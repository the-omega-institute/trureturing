/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantThirdsObserved
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantThirdsObserved
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exactly twenty-nine internal row-winner observations in every link hold for both Boolean terminal states. Imposing all of them preserves every source weight, the permanent projection and the rational arithmetic classification. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantOccurrencePins
import D5.S3.Geometry.AngularReadouts.KleinOctantThirdsProjection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantThirdsObserved
open KleinOctantThirdsLink KleinOctantThirdsSupport KleinOctantOccurrencePins KleinOctantUniformFormula
open ExactOneRookBlocks MvPolynomial
set_option autoImplicit false
abbrev Pin := Fin 83 × Fin 3
def reads (p : Pin) (b : Bool) := bits b (rows p.1 p.2)
def common (p : Pin) := reads p false && reads p true

/-- Number of candidates compatible with two, exactly one, or neither Boolean terminal state. -/
theorem profile :
    (Finset.univ.filter (fun p : Pin => common p)).card=29 ∧
    (Finset.univ.filter (fun p : Pin => reads p false ≠ reads p true)).card=108 ∧
    (Finset.univ.filter (fun p : Pin => reads p false=false ∧ reads p true=false)).card=112 := by decide +kernel

def observations (m : ℕ) : Query m 83 := fun _ e j => common (e,j)=true

variable {v m : ℕ} (F : Formula v m)
theorem preserved {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) :
    value (expanded F) (observed F copier (observations m) W)=value F W := by
  rw [show expanded F=KleinOctantOccurrenceCopy.formula F copier by rfl,KleinOctantOccurrencePins.weighted]
  congr 1
  funext x b
  have ok : allowed F copier (observations m) x b := by
    intro o i j _ h
    have both := Bool.and_eq_true_iff.mp h
    cases b
    · exact both.1
    · exact both.2
  simp [reduced,ok]

theorem permanent {n : ℕ} {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R) :
    let G := ExactOnePermutationFormula.formula n
    value (expanded G) (observed G copier (observations _) (KleinOctantPrefixPermanent.weight A))=A.permanent := by
  dsimp only; rw [preserved,KleinOctantPrefixPermanent.projection]

noncomputable def family : Statement.Family ℚ where
  vars n := Fin (ExactOnePermutationFormula.varCount n)
  poly n :=
    let G := ExactOnePermutationFormula.formula n
    value (expanded G) (observed G copier (observations _) (fun x b => if b then X x else 1))

theorem classification : family ∈ Statement.VNP ℚ ∧ family ∉ Statement.VP ℚ := by
  have eq : family=KleinOctantPrefixPermanent.rootFamily := by
    let mk (p : ∀ n, MvPolynomial (Fin (ExactOnePermutationFormula.varCount n)) ℚ) : Statement.Family ℚ :=
      {vars := fun n => Fin (ExactOnePermutationFormula.varCount n),poly := p}
    apply congrArg mk; funext n; exact preserved _ _
  rw [eq]; exact KleinOctantPrefixPermanent.classification

end D5.S3.Geometry.AngularReadouts.KleinOctantThirdsObserved

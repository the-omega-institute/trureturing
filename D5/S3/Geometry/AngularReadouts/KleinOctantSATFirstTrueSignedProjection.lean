/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSignedProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSignedProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single variable-or-constant projection of the augmented paired face polynomial computes the symbolic weighted CNF model sum over the rationals without increasing the division-free circuit size. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSignedTable
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueCircuit

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSignedProjection
open Complexity.SAT Finset MvPolynomial KleinOctantSATFirstTrueSignedTable
open KleinOctantSATFirstTrueSignedBlocks
open KleinOctantSATFirstTrueGraph KleinOctantSATClauseFreeVariables
open KleinOctantSATFirstTrueCircuit (Label modelSum)
open KleinOctantSATPathGraphFiles (endpoints)
open scoped Classical
set_option autoImplicit false
variable (f : CNF)

theorem table_sum {R : Type} [CommRing R] (w : Var f → Bool → R) :
    (∑ z : FileSet f, ∏ i, if z.val i then activity f w ((label f).symm i) else 1) =
      ∑ a : KleinOctantSATFirstTrueBijection.Sat f, ∏ v,w v (a.val v) := by
  rw [←weighted_models,partition,←(KleinOctantSATFirstTrueSignedTable.split f).symm.sum_comp]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro s _
  rw [sum_subtype (free f s.val).powerset (p:=fun m => m∈(free f s.val).powerset) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro m _
  let g (i : Fin (KleinOctantSATFirstTrueTable.width f+KleinOctantSATFirstTrueTable.quota f)) :=
    if join f s.val m.val i then activity f w ((label f).symm i) else 1
  change (∏ i,g i) = _
  rw [←(label f).prod_comp g]
  change (∏ x, if join f s.val m.val (label f x) then activity f w ((label f).symm (label f x)) else 1) = _
  simp only [join,Function.comp_apply,Equiv.symm_apply_apply]

def leaf (i : Fin (table f).vertices) : Label f ⊕ ℚ := match (label f).symm i with
  | .inl (.inl x) => .inl x
  | .inl (.inr _) => .inr 1
  | .inr _ => .inr (-1)

private theorem entry (i : Fin (table f).vertices) :
    OmegaMatching.leaf (leaf f i) = activity f (fun v b => (X (v,b) : MvPolynomial (Label f) ℚ)) ((label f).symm i) := by
  unfold leaf
  rcases (label f).symm i with (x|i)|b <;> simp [OmegaMatching.leaf,activity,KleinOctantSATFirstTrueWeights.weight]

private theorem sum_with_instance (F : Fintype (FileSet f)) (w : Var f → Bool → MvPolynomial (Label f) ℚ) :
    (∑ z ∈ @univ _ F, ∏ i, if z.val i then activity f w ((label f).symm i) else 1) =
      ∑ a : KleinOctantSATFirstTrueBijection.Sat f, ∏ v,w v (a.val v) := by
  rw [Subsingleton.elim F (Subtype.fintype (KleinOctantSATPathIndependentEncoding.Independent (endpoints (table f))))]
  exact table_sum f w

theorem projection : bind₁ (OmegaMatching.leaf ∘ KleinOctantSATPathGraphCircuit.leaf (leaf f))
    (KleinOctantSATPathGraphCircuit.P (endpoints (table f))) = modelSum f := by
  rw [KleinOctantSATPathGraphCircuit.project]
  simp_rw [entry]
  exact sum_with_instance f _ (fun v b => X (v,b))

theorem same_budget {s : ℕ} (h : Statement.Computes (KleinOctantSATPathGraphCircuit.P (endpoints (table f))) s) :
    Statement.Computes (modelSum f) s := by
  rw [←projection]
  exact OmegaMatching.computes_project _ h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSignedProjection

/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMajorityFileGap
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMajorityFileGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unit evaluation of the rewritten physical signed face file is twice the number of satisfying assignments minus the full Boolean cube size. Prove strict-majority correctness and its zero boundary. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityDirectory
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityModels

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityFileGap
open Complexity MvPolynomial Finset
open SAT (CNF encode)
open KleinOctantSATClauseFreeVariables (Var)
open KleinOctantSATFirstTrueBijection (Sat)
open KleinOctantSATFirstTrueCircuit (modelSum Label)
open KleinOctantSATFirstTruePairReadout (interpret positive)
open KleinOctantSATMajorityDirectory (target signWeight weighted)
open KleinOctantSATMajoritySelector
open KleinOctantSATMajorityModels
set_option autoImplicit false

private theorem single_weight (f : CNF) (a : Var (formula f) → Bool) :
    (∏ v, signWeight v.val (a v))=if a (selector f) then -1 else 1 := by
  classical
  rw [Finset.prod_eq_single (selector f)]
  · change signWeight 0 (a (selector f))= _
    cases a (selector f) <;> decide
  · intro i _ ne
    have hn : i.val≠0 := fun eq => ne (Subtype.ext eq)
    simp [signWeight,hn]
  · simp

theorem model_gap (f : CNF) :
    MvPolynomial.eval (fun v : Label (formula f) => signWeight v.1.val v.2) (modelSum (formula f))=
      2*(Fintype.card (Sat f) : ℚ)-2^Fintype.card (Var f) := by
  classical
  simp only [modelSum,map_sum,map_prod,eval_X,single_weight]
  rw [←(equivalence f).sum_comp]
  change (∑ i : (Sat f × Bool) ⊕ (Var f → Bool),
    if (fill f i).val (selector f) then (-1:ℚ) else 1)=_
  rw [Fintype.sum_sum_type]
  have left (p : Sat f × Bool) : (fill f (.inl p)).val (selector f)=false := rfl
  have right (a : Var f → Bool) : (fill f (.inr a)).val (selector f)=true := rfl
  simp [left,right]
  ring

theorem file_gap (f : CNF) : interpret (fun _ _ => 1) (target (encode (formula f)))=
    some (2*(Fintype.card (Sat f) : ℚ)-2^Fintype.card (Var f)) := by
  rw [weighted,model_gap]

theorem strictly_positive (f : CNF) : positive (target (encode (formula f))) ↔
    2^Fintype.card (Var f)<2*Fintype.card (Sat f) := by
  simp only [positive,file_gap,Option.some.injEq,exists_eq_left',sub_pos]
  norm_cast

theorem tied (f : CNF) : interpret (fun _ _ => 1) (target (encode (formula f)))=some 0 ↔
    2*Fintype.card (Sat f)=2^Fintype.card (Var f) := by
  simp only [file_gap,Option.some.injEq,sub_eq_zero]
  norm_cast

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityFileGap

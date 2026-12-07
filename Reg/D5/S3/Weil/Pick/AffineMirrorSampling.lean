import D5.S3.Weil.Pick.AffineMirrorSampling
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source-bound families for affine masking and three-height detection. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Weil.Pick.AffineMirrorSampling

open _root_.D5.S3.Weil.Pick.AffineMirrorSampling
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix
open scoped ComplexOrder

private theorem sensitive (S : Signature) (law : Realization S → Prop)
    (good bad : Realization S) (hrole : Subsingleton S.Role)
    (hanchor : IsEmpty S.Anchor) (hbad : ¬ law bad) :
    Sensitivity ⟨S, law⟩ good := by
  letI := hrole
  letI := hanchor
  constructor
  · intro i
    refine ⟨bad, ?_, ?_⟩
    · intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · constructor
      · funext e
        exact isEmptyElim e
      · exact hbad
  · intro e
    exact isEmptyElim e

namespace Pair

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Matrix (Fin 2) (Fin 2) ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ beta => affineMirrorGram beta ![2, 3])
    (fun e => nomatch e)

def zeroed : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ beta : ℝ, (R.readout () () beta).PosSemidef ↔ 1 / 12 ≤ beta

private theorem rejected_law : ¬ arena.Law zeroed := by
  intro h
  have hb := (h 0).mp Matrix.PosSemidef.zero
  norm_num at hb

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hzero : ¬ (affineMirrorGram 0 ![2, 3]).PosSemidef := by
    rw [two_sample_posSemidef_iff]
    norm_num
  have hone : (affineMirrorGram 1 ![2, 3]).PosSemidef :=
    (two_sample_posSemidef_iff 1).mpr (by norm_num)
  have he : affineMirrorGram 0 ![2, 3] = affineMirrorGram 1 ![2, 3] := h
  exact hzero (he.symm ▸ hone)

def family : Registration arena (type_of% two_sample_posSemidef_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨two_sample_posSemidef_iff, zeroed, rejected_law⟩
  sensitivity := sensitive signature arena.Law actual zeroed
    inferInstance inferInstance rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    two_sample_posSemidef_iff (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Pick.AffineMirrorSampling.two_sample_posSemidef_iff.__information_unit
  realizationName := `Reg.D5.S3.Weil.Pick.AffineMirrorSampling.Pair.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ beta => affineMirrorGram beta ![2, 3])
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Pick.AffineMirrorSampling
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Pair

namespace Triple

abbrev signature : Signature where
  Params := ℝ
  State _ := Fin 3 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Matrix (Fin 3) (Fin 3) ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ beta height => affineMirrorGram beta height)
    (fun e => nomatch e)

def zeroed : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (beta : ℝ) (height : Fin 3 → ℝ),
    (∀ i, 1 < height i) → Function.Injective height →
      ¬ (R.readout () beta height).PosSemidef

private theorem heights_injective : Function.Injective (![2, 3, 4] : Fin 3 → ℝ) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h

private theorem rejected_law : ¬ arena.Law zeroed := by
  intro h
  exact h 0 ![2, 3, 4] (by intro i; fin_cases i <;> norm_num)
    heights_injective Matrix.PosSemidef.zero

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, ![2, 3, 4], ![2, 3, 5], ?_⟩
  intro h
  have he := congrArg (fun G : Matrix (Fin 3) (Fin 3) ℂ => (G 2 2).re) h
  norm_num [actual, realize, affineMirrorGram,
    _root_.D5.S3.Weil.Pick.TwoPointMirrorPortCriterion.mirrorNevanlinnaBlock,
    _root_.D5.S3.Weil.Pick.TwoPointMirrorPortCriterion.mirrorResolvent,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.inv_re,
    Complex.inv_im, Complex.normSq_apply] at he

def family : Registration arena (type_of% three_sample_not_posSemidef) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨three_sample_not_posSemidef, zeroed, rejected_law⟩
  sensitivity := sensitive signature arena.Law actual zeroed
    inferInstance inferInstance rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    three_sample_not_posSemidef (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Pick.AffineMirrorSampling.three_sample_not_posSemidef.__information_unit
  realizationName := `Reg.D5.S3.Weil.Pick.AffineMirrorSampling.Triple.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ beta height => affineMirrorGram beta height)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Pick.AffineMirrorSampling
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Triple
end Reg.D5.S3.Weil.Pick.AffineMirrorSampling

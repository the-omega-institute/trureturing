import Reg.D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
import D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary
open _root_.D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
open _root_.D5.S3.Weil.CayleyLaguerre.CayleyFixedAnchorWeights (fixedPositiveLaw)
open _root_.D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary
open _root_.Reg.D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open Finset Complex
open scoped ComplexConjugate

abbrev coalescedArena : Arena where
  signature := comparisonSignature
  Law observer := coalescedLaw (observer.readout () ())

private theorem erased_coalesced_fails : ¬coalescedArena.Law erased := by
  intro law
  let p : Fin 1 → ℝ := fun _ => 1
  let z : Fin 1 → ℂ := fun _ => -1
  let q : Fin 3 → ℝ := ![1,0,0]
  have model : ∑ i,q i=1 := by simp [q,Fin.sum_univ_three]
  have b := (law q model).1 p z (by simp [z]) (by norm_num [p]) (by simp [p])
  have bound := b.1
  change |(∑ i,p i*normSq (vanish 1 1 (z i)))-(-2*(conj (1*1:ℂ)*(0-0)).re)|≤_ at bound
  norm_num [p,z,q,discrepancy,vanish,moment,anchor,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Fin.sum_univ_three] at bound

def coalescedEvidence : Registration coalescedArena (type_of% (@coalesced_positive_budget)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@coalesced_positive_budget, erased, erased_coalesced_fails⟩
  sensitivity := SingleDependentReadout.sensitivity coalescedArena.Law measured erased erased_coalesced_fails
  dependence := registrationEvidence.dependence

def coalescedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coalesced_positive_budget) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary.coalesced_positive_budget.audit
  realizationName := `Reg.D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary.coalescedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨coalescedArena⟩
  objectArena := .source ⟨coalescedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coalescedArena ⟨coalescedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature (fun _ _ p => reading p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the third complex Fourier moment of a weighted phase observation.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev twoSupportArena : Arena where
  signature := comparisonSignature
  Law observer := twoSupportLaw (observer.readout () ())

private theorem erased_two_support_fails : ¬twoSupportArena.Law erased := by
  intro law
  let u : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
  have root : u^2+u+1=0 := by
    have sq := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
    apply Complex.ext <;> simp [u,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith only [sq]
  have U : u*conj u=1 := by
    have sq := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
    apply Complex.ext <;> simp [u,Complex.mul_re,Complex.mul_im] <;> nlinarith only [sq]
  have V : u^2*conj (u^2)=1 := by rw [map_pow,←mul_pow,U,one_pow]
  have un : u≠1 := by intro h; have e := congrArg Complex.re h; norm_num [u] at e
  let q : Fin 3 → ℝ := fun _ => 1/3
  let z : Fin 3 → ℂ := ![1,-1,I]
  have inj : Function.Injective z := by
    intro i j h
    have e := congrArg Complex.re h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [z] at e
  have unit (i : Fin 3) : z i*conj (z i)=1 := by fin_cases i <;> norm_num [z]
  have mass : ∑ i,q i=1 := by norm_num [q,Fin.sum_univ_three]
  have zero_sum : 1+u+u^2=0 := by linear_combination root
  have bd : fixedPositiveLaw (erased.readout () ()) q u (u^2) 0 0 :=
    ((law.2 q u (u^2) U V mass (by intro i;norm_num [q]) (Or.inl un) 0 0)).mpr
      (by simp [lowerOne,lowerTwo,zero_sum])
  have h := bd q z rfl inj unit (by intro i;norm_num [q]) mass
  change |(∑ i,q i*normSq (vanish u (u^2) (z i)))-(-2*(conj (u*u^2)*(0-0)).re)|≤_ at h
  have ve : vanish u (u^2) (-1)= -2 := by unfold vanish;linear_combination (-2*u)*root
  have positive := normSq_nonneg (vanish u (u^2) I)
  simp only [Fin.sum_univ_three,q,z,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail,ve,sub_self,mul_zero,Complex.zero_re,sub_zero] at h
  have zero : vanish u (u^2) 1=0 := by simp [vanish]
  norm_num [zero,Complex.normSq_apply] at h
  simp only [Complex.normSq_apply] at positive
  linarith only [h,positive]

def twoSupportEvidence : Registration twoSupportArena (type_of% (@two_support_sensitivity)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@two_support_sensitivity, erased, erased_two_support_fails⟩
  sensitivity := SingleDependentReadout.sensitivity twoSupportArena.Law measured erased erased_two_support_fails
  dependence := registrationEvidence.dependence

def twoSupportAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_support_sensitivity) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary.two_support_sensitivity.audit
  realizationName := `Reg.D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary.twoSupportEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨twoSupportArena⟩
  objectArena := .source ⟨twoSupportArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source twoSupportArena ⟨twoSupportEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature (fun _ _ p => reading p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the third complex Fourier moment of a weighted phase observation.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary

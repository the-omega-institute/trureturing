import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.PhaseChordReconstruction
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.PhaseChordReconstruction
open _root_.D5.S3.Observer.Conditioning.PhaseChordReconstruction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev reportedOffset := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization reportedOffset := realize reportedOffset (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization reportedOffset := realize reportedOffset (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence reportedOffset measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

abbrev chordArena : Arena where
  signature := reportedOffset
  Law observer := ∀ (x y c s : ℝ) (_inside : x ^ 2 + y ^ 2 < 1) (_unit : c ^ 2 + s ^ 2 = 1)
    (a b p : ℝ),
    ((a < 0 ∧ 0 < b ∧ 0 < p ∧ p < 1 ∧ onCircle x y c s (observer.readout () () a) ∧
      onCircle x y c s b ∧ p * a + (1 - p) * b = 0) ↔ prescribed x y c s a b p) ∧
    (prescribed x y c s a b p → p * a ^ 2 + (1 - p) * b ^ 2 = 1 - (x ^ 2 + y ^ 2))

private theorem erased_fails : ¬ chordArena.Law erased := by
  intro law
  have choice : prescribed 0 0 1 0 (-1) 1 (1/2) := by
    norm_num [prescribed, halfSpan]
  have test := (law 0 0 1 0 (by norm_num) (by norm_num) (-1) 1 (1/2)).1.mpr choice
  have bad := test.2.2.2.2.1
  change onCircle 0 0 1 0 0 at bad
  norm_num [onCircle] at bad

def registrationEvidence : Registration chordArena (type_of% (@chord_law_iff)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@chord_law_iff,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity chordArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chord_law_iff) (Realization reportedOffset) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.PhaseChordReconstruction.chord_law_iff.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.PhaseChordReconstruction.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨chordArena⟩
  objectArena := .source ⟨chordArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chordArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reportedOffset (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the negative endpoint displacement.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.PhaseChordReconstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


universe u

abbrev boundaryArena : Arena where
  signature := reportedOffset
  Law observer := ∀ {ι : Type u} [Fintype ι] (w d n : ι → ℝ) (x y a b p : ℝ)
    (_inside : x^2+y^2<1) (_hw : ∀ i,0≤w i) (_total : ∑ i,w i=1)
    (_longMean : ∑ i,w i*d i=0) (_transMean : ∑ i,w i*n i=0)
    (_unit : ∀ i,0<w i → (x+d i)^2+(y+n i)^2=1) (_params : prescribed x y 1 0 a b p),
    (∑ i,w i*((d i)^2-(n i)^2))=1-(x^2+y^2) ↔
      (∀ i,0<w i → n i=0 ∧ (d i=a ∨ d i=b)) ∧
      (∑ i,if d i=a then w i else 0)=observer.readout () () p

private theorem boundary_erased_fails : ¬ boundaryArena.{u}.Law erased := by
  intro law
  let d (i : ULift.{u} Bool) : ℝ := if i.down then 1 else -1
  let w (_ : ULift.{u} Bool) : ℝ := 1/2
  let n (_ : ULift.{u} Bool) : ℝ := 0
  have two (f : ULift.{u} Bool → ℝ) : ∑ i,f i=f ⟨false⟩+f ⟨true⟩ := by
    calc
      _ = ∑ b : Bool, f ⟨b⟩ := Fintype.sum_equiv Equiv.ulift f _ (fun _ => rfl)
      _ = _ := by rw [Fintype.sum_bool]; ring
  have circ (i : ULift.{u} Bool) (_ : 0<w i) : (0+d i)^2+(0+n i)^2=1 := by
    rcases i with ⟨i⟩
    cases i <;> norm_num [d,n]
  have test := law w d n 0 0 (-1) 1 (1/2) (by norm_num) (fun _ => by norm_num [w])
    (by rw [two]; norm_num [w]) (by rw [two]; norm_num [d,w]) (by rw [two]; norm_num [w,n])
    circ (by norm_num [prescribed,halfSpan])
  have left : (∑ i,w i*((d i)^2-(n i)^2))=1-((0:ℝ)^2+0^2) := by
    rw [two]; norm_num [d,w,n]
  have bad := (test.mp left).2
  change (∑ i,if d i=(-1) then w i else 0)=0 at bad
  rw [two] at bad
  norm_num [d,w] at bad

def boundaryEvidence : Registration boundaryArena (type_of% (@boundary_support)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@boundary_support,erased,boundary_erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity boundaryArena.Law measured erased boundary_erased_fails
  dependence := depends

def boundaryAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@boundary_support) (Realization reportedOffset) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.PhaseChordReconstruction.boundary_support.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.PhaseChordReconstruction.boundaryEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryArena⟩
  objectArena := .source ⟨boundaryArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryArena ⟨boundaryEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reportedOffset (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the reconstructed endpoint mass.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.PhaseChordReconstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev nontangentArena : Arena where
  signature := reportedOffset
  Law observer := ∀ {ι : Type u} [Fintype ι] (w d n : ι → ℝ) (x y a b p : ℝ)
    (_nontangent : y^2<1) (_hw : ∀ i,0≤w i) (_total : ∑ i,w i=1)
    (_longMean : ∑ i,w i*d i=0) (_transMean : ∑ i,w i*n i=0)
    (_unit : ∀ i,0<w i → (x+d i)^2+(y+n i)^2=1) (_params : prescribed x y 1 0 a b p),
    (∑ i,w i*((d i)^2-(n i)^2))≤1-(x^2+y^2) ∧
    ((∑ i,w i*((d i)^2-(n i)^2))=1-(x^2+y^2) ↔
      (∀ i,0<w i → n i=0 ∧ (d i=a ∨ d i=b)) ∧
      (∑ i,if d i=a then w i else 0)=observer.readout () () p)

private theorem nontangent_erased_fails : ¬ nontangentArena.{u}.Law erased := by
  intro law
  let d (i : ULift.{u} Bool) : ℝ := if i.down then 1 else -1
  let w (_ : ULift.{u} Bool) : ℝ := 1/2
  let n (_ : ULift.{u} Bool) : ℝ := 0
  have two (f : ULift.{u} Bool → ℝ) : ∑ i,f i=f ⟨false⟩+f ⟨true⟩ := by
    calc
      _ = ∑ b : Bool, f ⟨b⟩ := Fintype.sum_equiv Equiv.ulift f _ (fun _ => rfl)
      _ = _ := by rw [Fintype.sum_bool]; ring
  have circ (i : ULift.{u} Bool) (_ : 0<w i) : (0+d i)^2+(0+n i)^2=1 := by
    rcases i with ⟨i⟩
    cases i <;> norm_num [d,n]
  have test := law w d n 0 0 (-1) 1 (1/2) (by norm_num) (fun _ => by norm_num [w])
    (by rw [two]; norm_num [w]) (by rw [two]; norm_num [d,w]) (by rw [two]; norm_num [w,n])
    circ (by norm_num [prescribed,halfSpan])
  have left : (∑ i,w i*((d i)^2-(n i)^2))=1-((0:ℝ)^2+0^2) := by
    rw [two]; norm_num [d,w,n]
  have bad := (test.2.mp left).2
  change (∑ i,if d i=(-1) then w i else 0)=0 at bad
  rw [two] at bad
  norm_num [d,w] at bad

def nontangentEvidence : Registration nontangentArena (type_of% (@nontangent_boundary_support)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@nontangent_boundary_support,erased,nontangent_erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity nontangentArena.Law measured erased nontangent_erased_fails
  dependence := depends

def nontangentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nontangent_boundary_support) (Realization reportedOffset) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.PhaseChordReconstruction.nontangent_boundary_support.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.PhaseChordReconstruction.nontangentEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨nontangentArena⟩
  objectArena := .source ⟨nontangentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source nontangentArena ⟨nontangentEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reportedOffset (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the reconstructed endpoint mass.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.PhaseChordReconstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Reg.D5.S3.Observer.Conditioning.PhaseChordReconstruction

import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale
open _root_.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale
open _root_.PositiveScaleRoots
open scoped Classical
noncomputable section

private abbrev chartUnequalSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Unit) (fun _ => ℝ) (fun _ => ℝ)
private def chartUnequalActual : Realization chartUnequalSignature :=
  realize chartUnequalSignature (fun _ _p j => offset j) (fun e => nomatch e)
private def chartUnequalBad : Realization chartUnequalSignature :=
  realize chartUnequalSignature (fun _ _p _j => 0) (fun e => nomatch e)
private abbrev chartUnequalArena : Arena where
  signature := chartUnequalSignature
  Law F := ∀ (U V P Q g k : ℝ) (_hU : 0<U) (_hU1 : U<1)
    (_hV : 0<V) (_hV1 : V<1) (_hUV : U ≠ V) (_hg : g ≠ 0) (_hk : 0<k),
    let a := F.readout () () U
    let c := offset V
    let d := a-c
    let S := pairSum P Q g k
    let H := pairProduct P Q k
    let N := numerator a (slope U) c (slope V) k S H
    (∃ u v, ChartPair U V P Q g k u v) ↔
      N^2-d*S*N+d^2*H=0 ∧ 0 < d*(N-d*a) ∧ 0 < d*(d*S-N-d*c)
private theorem chartUnequalBadFails : ¬ chartUnequalArena.Law chartUnequalBad := by
  intro h
  have actual := (chart_unequal (3/4) (1/2) (1/2) (1/2) (20/71) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).mpr (by norm_num [offset,slope,pairSum,pairProduct,numerator,physicalDeficit])
  have bad := (h (3/4) (1/2) (1/2) (1/2) (20/71) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).mp actual
  norm_num [chartUnequalBad,realize,offset,slope,pairSum,pairProduct,numerator,physicalDeficit] at bad
def chartUnequalFamily : Registration chartUnequalArena (type_of% @chart_unequal) where
  actual := chartUnequalActual
  bridge := Iff.rfl
  variation := ⟨@chart_unequal, chartUnequalBad, chartUnequalBadFails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ chartUnequalBadFails
  dependence := by
    intro _
    refine ⟨(),0,1,?_⟩
    norm_num [chartUnequalActual,realize,offset]
def chartUnequalRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@chart_unequal) (Realization chartUnequalSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale.chart_unequal.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale.chartUnequalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨chartUnequalArena⟩
  objectArena := .source ⟨chartUnequalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chartUnequalArena ⟨chartUnequalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize chartUnequalSignature chartUnequalActual.readout chartUnequalActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms chartUnequalFamily

private abbrev chartEqualSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Unit) (fun _ => ℝ) (fun _ => ℝ)
private def chartEqualActual : Realization chartEqualSignature :=
  realize chartEqualSignature (fun _ _p j => offset j) (fun e => nomatch e)
private def chartEqualBad : Realization chartEqualSignature :=
  realize chartEqualSignature (fun _ _p _j => 0) (fun e => nomatch e)
private abbrev chartEqualArena : Arena where
  signature := chartEqualSignature
  Law F := ∀ (U P Q g k : ℝ) (_hU : 0<U) (_hU1 : U<1) (_hg : g ≠ 0) (_hk : 0<k),
    let a := F.readout () () U
    let b := slope U
    let S := pairSum P Q g k
    let H := pairProduct P Q k
    (∃ u v, ChartPair U U P Q g k u v) ↔
      numerator a b a b k S H=0 ∧ 2*b*k ≤ S-2*a
private theorem chartEqualBadFails : ¬ chartEqualArena.Law chartEqualBad := by
  intro h
  have actual := (chart_equal (3/4) (1/2) (1/2) (160/959) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
      (by norm_num [offset,slope,pairSum,pairProduct,numerator,physicalDeficit])
  have bad := (h (3/4) (1/2) (1/2) (160/959) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp actual
  norm_num [chartEqualBad,realize,offset,slope,pairSum,pairProduct,numerator,physicalDeficit] at bad
def chartEqualFamily : Registration chartEqualArena (type_of% @chart_equal) where
  actual := chartEqualActual
  bridge := Iff.rfl
  variation := ⟨@chart_equal, chartEqualBad, chartEqualBadFails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ chartEqualBadFails
  dependence := by
    intro _
    refine ⟨(),0,1,?_⟩
    norm_num [chartEqualActual,realize,offset]
def chartEqualRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@chart_equal) (Realization chartEqualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale.chart_equal.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale.chartEqualFamily
  realizationSource := none
  generated := false
  arena := .source ⟨chartEqualArena⟩
  objectArena := .source ⟨chartEqualArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chartEqualArena ⟨chartEqualFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize chartEqualSignature chartEqualActual.readout chartEqualActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms chartEqualFamily

private abbrev coalescesSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (ℝ) (fun _ => ℝ) (fun _ => ℝ)
private def coalescesActual : Realization coalescesSignature :=
  realize coalescesSignature (fun _ p j => 2*p*j) (fun e => nomatch e)
private def coalescesBad : Realization coalescesSignature :=
  realize coalescesSignature (fun _ _p _j => 0) (fun e => nomatch e)
private abbrev coalescesArena : Arena where
  signature := coalescesSignature
  Law F := ∀ (a b k S H u v : ℝ) (_hb : 0 < b)
    (_h : scalarPair a b a b k S H u v),
    S-2*a=F.readout () b k ↔ u=v
private theorem coalescesBadFails : ¬ coalescesArena.Law coalescesBad := by
  intro h
  have bad := (h 0 1 1 2 1 1 1 (by norm_num) (by norm_num [scalarPair])).mpr rfl
  norm_num [coalescesBad,realize] at bad
def coalescesFamily : Registration coalescesArena (type_of% @equal_coalesces) where
  actual := coalescesActual
  bridge := Iff.rfl
  variation := ⟨@equal_coalesces, coalescesBad, coalescesBadFails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ coalescesBadFails
  dependence := by
    intro _
    refine ⟨1,0,1,?_⟩
    norm_num [coalescesActual,realize]
def coalescesRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@equal_coalesces) (Realization coalescesSignature) Unit Unit where
  unitName := `PositiveScaleRoots.equal_coalesces.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale.coalescesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coalescesArena⟩
  objectArena := .source ⟨coalescesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coalescesArena ⟨coalescesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coalescesSignature coalescesActual.readout coalescesActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","fn","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms coalescesFamily

private abbrev swapSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => (ℝ → ℝ → Prop))
private def swapActual : Realization swapSignature :=
  realize swapSignature (fun _ p j => scalarPair p.1 p.2.1 p.1 p.2.1 p.2.2.1 p.2.2.2 j) (fun e => nomatch e)
private def swapBad : Realization swapSignature :=
  realize swapSignature (fun _ _p _j => fun _ _ => True) (fun e => nomatch e)
private abbrev swapArena : Arena where
  signature := swapSignature
  Law F := ∀ (a b k S H u v x y : ℝ) (_hb : 0 < b)
    (_h : scalarPair a b a b k S H u v)
    (_h' : F.readout () ⟨a,b,k,S⟩ H x y),
    (x=u ∧ y=v) ∨ (x=v ∧ y=u)
private theorem swapBadFails : ¬ swapArena.Law swapBad := by
  intro h
  have bad := h 0 1 1 2 1 1 1 2 2 (by norm_num) (by norm_num [scalarPair]) trivial
  norm_num at bad
def swapFamily : Registration swapArena (type_of% @equal_solutions_swap) where
  actual := swapActual
  bridge := Iff.rfl
  variation := ⟨@equal_solutions_swap, swapBad, swapBadFails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ swapBadFails
  dependence := by
    intro _
    refine ⟨⟨0,1,1,2⟩,1,2,?_⟩
    intro h
    have eq := congrArg (fun f : ℝ → ℝ → Prop => f 1 1) h
    have ht : scalarPair 0 1 0 1 1 2 1 1 1 := by norm_num [scalarPair]
    have hn : ¬ scalarPair 0 1 0 1 1 2 2 1 1 := by norm_num [scalarPair]
    apply hn
    exact Eq.mp eq ht
def swapRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@equal_solutions_swap) (Realization swapSignature) Unit Unit where
  unitName := `PositiveScaleRoots.equal_solutions_swap.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale.swapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨swapArena⟩
  objectArena := .source ⟨swapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source swapArena ⟨swapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize swapSignature swapActual.readout swapActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale
    definition := none
    coordinates := #[0,1,2,3]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","domain","fn","fn"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms swapFamily

private abbrev unequalRootSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)
private def unequalRootActual : Realization unequalRootSignature :=
  realize unequalRootSignature (fun _ p j => numerator p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 j) (fun e => nomatch e)
private def unequalRootBad : Realization unequalRootSignature :=
  realize unequalRootSignature (fun _ _p _j => 0) (fun e => nomatch e)
private abbrev unequalRootArena : Arena where
  signature := unequalRootSignature
  Law F := ∀ (a b c e k S H : ℝ) (_hb : 0 < b) (_he : 0 < e) (_hk : 0 < k) (_hne : a ≠ c),
    let d := a-c
    let N := F.readout () ⟨a,b,c,e,k,S⟩ H
    (∃ u v, scalarPair a b c e k S H u v) ↔
    N^2-d*S*N+d^2*H=0 ∧ 0 < d*(N-d*a) ∧ 0 < d*(d*S-N-d*c)
private theorem unequalRootBadFails : ¬ unequalRootArena.Law unequalRootBad := by
  intro h
  have bad := (h 0 1 1 1 1 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp
    ⟨1,1,by norm_num [scalarPair]⟩
  norm_num [unequalRootBad,realize] at bad
def unequalRootFamily : Registration unequalRootArena (type_of% @unequal_positive_root) where
  actual := unequalRootActual
  bridge := Iff.rfl
  variation := ⟨@unequal_positive_root, unequalRootBad, unequalRootBadFails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ unequalRootBadFails
  dependence := by
    intro _
    refine ⟨⟨0,1,1,1,1,3⟩,0,1,?_⟩
    norm_num [unequalRootActual,realize,numerator]
def unequalRootRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@unequal_positive_root) (Realization unequalRootSignature) Unit Unit where
  unitName := `PositiveScaleRoots.unequal_positive_root.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale.unequalRootFamily
  realizationSource := none
  generated := false
  arena := .source ⟨unequalRootArena⟩
  objectArena := .source ⟨unequalRootArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source unequalRootArena ⟨unequalRootFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize unequalRootSignature unequalRootActual.readout unequalRootActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale
    definition := none
    coordinates := #[0,1,2,3,4,5]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","value"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms unequalRootFamily

private abbrev equalRootSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)
private def equalRootActual : Realization equalRootSignature :=
  realize equalRootSignature (fun _ p j => numerator p.1 p.2.1 p.1 p.2.1 p.2.2.1 p.2.2.2 j) (fun e => nomatch e)
private def equalRootBad : Realization equalRootSignature :=
  realize equalRootSignature (fun _ _p _j => 1) (fun e => nomatch e)
private abbrev equalRootArena : Arena where
  signature := equalRootSignature
  Law F := ∀ (a b k S H : ℝ) (_hb : 0 < b) (_hk : 0 < k),
    (∃ u v, scalarPair a b a b k S H u v) ↔
    F.readout () ⟨a,b,k,S⟩ H=0 ∧ 2*b*k ≤ S-2*a
private theorem equalRootBadFails : ¬ equalRootArena.Law equalRootBad := by
  intro h
  have bad := (h 0 1 1 2 1 (by norm_num) (by norm_num)).mp
    ⟨1,1,by norm_num [scalarPair]⟩
  norm_num [equalRootBad,realize] at bad
def equalRootFamily : Registration equalRootArena (type_of% @equal_positive_root) where
  actual := equalRootActual
  bridge := Iff.rfl
  variation := ⟨@equal_positive_root, equalRootBad, equalRootBadFails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ equalRootBadFails
  dependence := by
    intro _
    refine ⟨⟨0,1,1,2⟩,0,1,?_⟩
    norm_num [equalRootActual,realize,numerator]
def equalRootRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@equal_positive_root) (Realization equalRootSignature) Unit Unit where
  unitName := `PositiveScaleRoots.equal_positive_root.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale.equalRootFamily
  realizationSource := none
  generated := false
  arena := .source ⟨equalRootArena⟩
  objectArena := .source ⟨equalRootArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source equalRootArena ⟨equalRootFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize equalRootSignature equalRootActual.readout equalRootActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale
    definition := none
    coordinates := #[0,1,2,3]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","arg","fn","arg","fn","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms equalRootFamily

private abbrev affineSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Unit) (fun _ => ℝ) (fun _ => ℝ)
private def affineActual : Realization affineSignature :=
  realize affineSignature (fun _ _p j => slope j) (fun e => nomatch e)
private def affineBad : Realization affineSignature :=
  realize affineSignature (fun _ _p _j => 0) (fun e => nomatch e)
private abbrev affineArena : Arena where
  signature := affineSignature
  Law F := ∀ (s k : ℝ), physicalDeficit s k = offset s + F.readout () () s*k
private theorem affineBadFails : ¬ affineArena.Law affineBad := by
  intro h
  have bad := h (1/2) 1
  norm_num [affineBad,realize,physicalDeficit,offset] at bad
def affineFamily : Registration affineArena (type_of% @deficit_affine) where
  actual := affineActual
  bridge := Iff.rfl
  variation := ⟨@deficit_affine, affineBad, affineBadFails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ affineBadFails
  dependence := by
    intro _
    refine ⟨(),0,1/2,?_⟩
    norm_num [affineActual,realize,slope]
def affineRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@deficit_affine) (Realization affineSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale.deficit_affine.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale.affineFamily
  realizationSource := none
  generated := false
  arena := .source ⟨affineArena⟩
  objectArena := .source ⟨affineArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source affineArena ⟨affineFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize affineSignature affineActual.readout affineActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","arg","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms affineFamily

private abbrev chartIffSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)
private def chartIffActual : Realization chartIffSignature :=
  realize chartIffSignature (fun _ p j => pairSum p.1 p.2.1 p.2.2 j) (fun e => nomatch e)
private def chartIffBad : Realization chartIffSignature :=
  realize chartIffSignature (fun _ _p _j => 0) (fun e => nomatch e)
private abbrev chartIffArena : Arena where
  signature := chartIffSignature
  Law F := ∀ (U V P Q g k u v : ℝ) (_hg : g ≠ 0),
    ChartPair U V P Q g k u v ↔
    scalarPair (offset U) (slope U) (offset V) (slope V) k
      (F.readout () ⟨P,Q,g⟩ k) (pairProduct P Q k) u v
private theorem chartIffBadFails : ¬ chartIffArena.Law chartIffBad := by
  intro h
  have actual := (chart_unequal (3/4) (1/2) (1/2) (1/2) (20/71) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).mpr (by norm_num [offset,slope,pairSum,pairProduct,numerator,physicalDeficit])
  obtain ⟨u,v,huv⟩ := actual
  have bad := (h (3/4) (1/2) (1/2) (1/2) (20/71) 1 u v (by norm_num)).mp huv
  have trueVal := (chartPair_iff (3/4) (1/2) (1/2) (1/2) (20/71) 1 u v (by norm_num)).mp huv
  have he := bad.2.2.2.1.symm.trans trueVal.2.2.2.1
  norm_num [chartIffBad,realize,pairSum,physicalDeficit] at he
def chartIffFamily : Registration chartIffArena (type_of% @chartPair_iff) where
  actual := chartIffActual
  bridge := Iff.rfl
  variation := ⟨@chartPair_iff, chartIffBad, chartIffBadFails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ chartIffBadFails
  dependence := by
    intro _
    refine ⟨⟨1/2,1/2,1⟩,0,1,?_⟩
    norm_num [chartIffActual,realize,pairSum,physicalDeficit]
def chartIffRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@chartPair_iff) (Realization chartIffSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale.chartPair_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale.chartIffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨chartIffArena⟩
  objectArena := .source ⟨chartIffArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chartIffArena ⟨chartIffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize chartIffSignature chartIffActual.readout chartIffActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale
    definition := none
    coordinates := #[2,3,4]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","arg","fn","fn","fn","arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms chartIffFamily

end
end Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale

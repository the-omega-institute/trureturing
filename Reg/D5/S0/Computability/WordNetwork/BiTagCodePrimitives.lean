import D5.S0.Computability.WordNetwork.BiTagCodePrimitives
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagCodePrimitives

open Turing.ToPartrec
open _root_.D5.S0.Computability.WordNetwork.BiTagConcreteEvaln
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev Codes := Σ _ : Code, Code
private abbrev Branches := Σ _ : Code, Σ _ : Code, Code

-- The interventions below replace just the selected evaluation; all other
-- code evaluations in the original hypotheses and conclusion are retained.
private abbrev evalSignature (P : Type) : Signature :=
  signature P (fun _ => List Nat) (fun _ => Part (List Nat))

private def erased (P : Type) : Realization (evalSignature P) :=
  realize (evalSignature P) (fun _ _ _ => Part.none) (fun e => nomatch e)

private theorem distinct {a b : List Nat} (h : a ≠ b) :
    Part.some a ≠ Part.some b :=
  fun same => h (Part.some_injective same)

namespace Comp

private abbrev readoutSignature := evalSignature Codes

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p v => (Code.comp p.1 p.2).eval v) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ f g v, R.readout () ⟨f, g⟩ v = (g.eval v).bind (fun x : List Nat => f.eval x)

private theorem rejected : ¬ arena.Law (erased Codes) := by
  intro law
  have bad := law Code.id Code.id []
  change Part.none = (Code.id.eval []).bind (fun x : List Nat => Code.id.eval x) at bad
  simp only [Code.id_eval, Part.pure_eq_some, Part.bind_some] at bad
  exact Part.none_ne_some _ bad

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨Code.id, Code.id⟩, [], [0], ?_⟩
  change (Code.comp Code.id Code.id).eval [] ≠ (Code.comp Code.id Code.id).eval [0]
  simp only [eval_comp, Code.id_eval, Part.pure_eq_some, Part.bind_some]
  exact distinct (by decide)

def family : Registration arena (type_of% @eval_comp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eval_comp, erased Codes, rejected⟩
  sensitivity := sensitivity arena.Law actual (erased Codes) rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eval_comp) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagConcreteEvaln.eval_comp.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagCodePrimitives.Comp.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p v => (Code.comp p.1 p.2).eval v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagCodePrimitives
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Comp

namespace Cons

private abbrev readoutSignature := evalSignature Codes

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p v => (Code.cons p.1 p.2).eval v) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ f g v, R.readout () ⟨f, g⟩ v =
    (f.eval v).bind (fun x : List Nat =>
      (g.eval v).bind (fun xs : List Nat => Part.some (x.headI :: xs)))

private theorem rejected : ¬ arena.Law (erased Codes) := by
  intro law
  have bad := law Code.zero Code.id []
  change Part.none = (Code.zero.eval []).bind (fun x : List Nat =>
    (Code.id.eval []).bind (fun xs : List Nat => Part.some (x.headI :: xs))) at bad
  simp only [Code.zero_eval, Code.id_eval, Part.pure_eq_some, Part.bind_some,
    List.headI_cons] at bad
  exact Part.none_ne_some _ bad

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨Code.zero, Code.id⟩, [], [0], ?_⟩
  change (Code.cons Code.zero Code.id).eval [] ≠ (Code.cons Code.zero Code.id).eval [0]
  simp only [eval_cons, Code.zero_eval, Code.id_eval, Part.pure_eq_some, Part.bind_some,
    List.headI_cons]
  exact distinct (by decide)

def family : Registration arena (type_of% @eval_cons) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eval_cons, erased Codes, rejected⟩
  sensitivity := sensitivity arena.Law actual (erased Codes) rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eval_cons) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagConcreteEvaln.eval_cons.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagCodePrimitives.Cons.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p v => (Code.cons p.1 p.2).eval v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagCodePrimitives
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cons

namespace Drop

private abbrev readoutSignature := evalSignature Nat

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ i v => (dropCode i).eval v) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ i v, R.readout () i v = Part.some (v.drop i)

private theorem rejected : ¬ arena.Law (erased Nat) := by
  intro law
  exact Part.none_ne_some _ (law 0 [])

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨0, [], [0], ?_⟩
  change (dropCode 0).eval [] ≠ (dropCode 0).eval [0]
  simp only [evaluate_drop, List.drop_zero]
  exact distinct (by decide)

def family : Registration arena (type_of% @evaluate_drop) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@evaluate_drop, erased Nat, rejected⟩
  sensitivity := sensitivity arena.Law actual (erased Nat) rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@evaluate_drop) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagConcreteEvaln.evaluate_drop.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagCodePrimitives.Drop.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ i v => (dropCode i).eval v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagCodePrimitives
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Drop

namespace Get

private abbrev readoutSignature := evalSignature Nat

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ i v => (get i).eval v) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ i v, R.readout () i v = Part.some [(v.drop i).headI]

private theorem rejected : ¬ arena.Law (erased Nat) := by
  intro law
  exact Part.none_ne_some _ (law 0 [0])

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨0, [0], [1], ?_⟩
  change (get 0).eval [0] ≠ (get 0).eval [1]
  simp only [evaluate_get, List.drop_zero, List.headI_cons]
  exact distinct (by decide)

def family : Registration arena (type_of% @evaluate_get) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@evaluate_get, erased Nat, rejected⟩
  sensitivity := sensitivity arena.Law actual (erased Nat) rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@evaluate_get) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagConcreteEvaln.evaluate_get.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagCodePrimitives.Get.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ i v => (get i).eval v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagCodePrimitives
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Get

namespace Literal

-- Literals ignore the input list. Vary the number carried by the code
-- and retain arbitrary input lists in the original evaluation law.
private abbrev readoutSignature := signature Unit (fun _ => Nat) (fun _ => Code)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ n => literal n) (fun e => nomatch e)

private def badCode : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => Code.zero) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ n v, (R.readout () () n).eval v = Part.some [n]

private theorem rejected : ¬ arena.Law badCode := by
  intro law
  have bad := law 1 []
  change Code.zero.eval [] = Part.some [1] at bad
  simp only [Code.zero_eval, Part.pure_eq_some] at bad
  exact distinct (by decide) bad

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  intro same
  have evaluated := congrArg (fun c : Code => c.eval []) same
  change (literal 0).eval [] = (literal 1).eval [] at evaluated
  rw [evaluate_literal, evaluate_literal] at evaluated
  exact distinct (by decide) evaluated

def family : Registration arena (type_of% @evaluate_literal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@evaluate_literal, badCode, rejected⟩
  sensitivity := sensitivity arena.Law actual badCode rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@evaluate_literal) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagConcreteEvaln.evaluate_literal.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagCodePrimitives.Literal.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ n => literal n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagCodePrimitives
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Literal

private abbrev FieldParameters := Σ _ : List Code, Code

namespace Fields

private abbrev readoutSignature := evalSignature FieldParameters

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p v => (fields p.1 p.2).eval v) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {items : List Code} {values : List Nat} {suffix : Code} {v rest : List Nat},
    List.Forall₂ (fun code value => code.eval v = Part.some [value]) items values →
    suffix.eval v = Part.some rest →
    R.readout () ⟨items, suffix⟩ v = Part.some (values ++ rest)

private theorem rejected : ¬ arena.Law (erased FieldParameters) := by
  intro law
  have suffix : Code.nil.eval [] = Part.some [] := by
    simp only [Code.nil_eval, Part.pure_eq_some]
  have bad := law (items := []) (values := []) List.Forall₂.nil suffix
  exact Part.none_ne_some _ bad

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨[], Code.id⟩, [], [0], ?_⟩
  change Code.id.eval [] ≠ Code.id.eval [0]
  simp only [Code.id_eval, Part.pure_eq_some]
  exact distinct (by decide)

def family : Registration arena (type_of% @evaluate_fields) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@evaluate_fields, erased FieldParameters, rejected⟩
  sensitivity := sensitivity arena.Law actual (erased FieldParameters) rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@evaluate_fields) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagConcreteEvaln.evaluate_fields.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagCodePrimitives.Fields.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p v => (fields p.1 p.2).eval v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagCodePrimitives
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fields

namespace ChooseZero

private abbrev readoutSignature := evalSignature Branches

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p v => (chooseZero p.1 p.2.1 p.2.2).eval v) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {test yes no : Code} {v : List Nat},
    test.eval v = Part.some [0] →
    R.readout () ⟨test, yes, no⟩ v = yes.eval v

private theorem rejected : ¬ arena.Law (erased Branches) := by
  intro law
  have bad := law (yes := Code.id) (no := Code.nil) (evaluate_literal 0 [])
  change Part.none = Code.id.eval [] at bad
  simp only [Code.id_eval, Part.pure_eq_some] at bad
  exact Part.none_ne_some _ bad

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨literal 0, Code.id, Code.nil⟩, [], [0], ?_⟩
  change (chooseZero (literal 0) Code.id Code.nil).eval [] ≠
    (chooseZero (literal 0) Code.id Code.nil).eval [0]
  rw [choose_zero_result (evaluate_literal 0 []), choose_zero_result (evaluate_literal 0 [0])]
  simp only [Code.id_eval, Part.pure_eq_some]
  exact distinct (by decide)

def family : Registration arena (type_of% @choose_zero_result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@choose_zero_result, erased Branches, rejected⟩
  sensitivity := sensitivity arena.Law actual (erased Branches) rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@choose_zero_result) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagConcreteEvaln.choose_zero_result.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagCodePrimitives.ChooseZero.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p v => (chooseZero p.1 p.2.1 p.2.2).eval v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagCodePrimitives
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ChooseZero

namespace ChooseSucc

private abbrev readoutSignature := evalSignature Branches

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p v => (chooseZero p.1 p.2.1 p.2.2).eval v) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {test yes no : Code} {v : List Nat} {n : Nat},
    test.eval v = Part.some [n + 1] →
    R.readout () ⟨test, yes, no⟩ v = no.eval v

private theorem rejected : ¬ arena.Law (erased Branches) := by
  intro law
  have bad := law (yes := Code.nil) (no := Code.id) (n := 0) (evaluate_literal 1 [])
  change Part.none = Code.id.eval [] at bad
  simp only [Code.id_eval, Part.pure_eq_some] at bad
  exact Part.none_ne_some _ bad

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨literal 1, Code.nil, Code.id⟩, [], [0], ?_⟩
  change (chooseZero (literal 1) Code.nil Code.id).eval [] ≠
    (chooseZero (literal 1) Code.nil Code.id).eval [0]
  rw [choose_succ_result (n := 0) (evaluate_literal 1 []),
    choose_succ_result (n := 0) (evaluate_literal 1 [0])]
  simp only [Code.id_eval, Part.pure_eq_some]
  exact distinct (by decide)

def family : Registration arena (type_of% @choose_succ_result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@choose_succ_result, erased Branches, rejected⟩
  sensitivity := sensitivity arena.Law actual (erased Branches) rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@choose_succ_result) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagConcreteEvaln.choose_succ_result.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagCodePrimitives.ChooseSucc.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p v => (chooseZero p.1 p.2.1 p.2.2).eval v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagCodePrimitives
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ChooseSucc

namespace PrecZero

private abbrev readoutSignature := evalSignature Codes

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p v => (Code.prec p.1 p.2).eval v) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ f g v value, f.eval v = Part.some [value] →
    R.readout () ⟨f, g⟩ (0 :: v) = Part.some [value]

private theorem rejected : ¬ arena.Law (erased Codes) := by
  intro law
  have base : Code.id.eval [0] = Part.some [0] := by
    simp only [Code.id_eval, Part.pure_eq_some]
  exact Part.none_ne_some _ (law Code.id Code.nil [0] 0 base)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨Code.id, Code.nil⟩, [0, 0], [0, 1], ?_⟩
  change (Code.prec Code.id Code.nil).eval (0 :: [0]) ≠
    (Code.prec Code.id Code.nil).eval (0 :: [1])
  have zero : Code.id.eval [0] = Part.some [0] := by
    simp only [Code.id_eval, Part.pure_eq_some]
  have one : Code.id.eval [1] = Part.some [1] := by
    simp only [Code.id_eval, Part.pure_eq_some]
  rw [evaluate_prec_zero Code.id Code.nil [0] 0 zero,
    evaluate_prec_zero Code.id Code.nil [1] 1 one]
  exact distinct (by decide)

def family : Registration arena (type_of% @evaluate_prec_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@evaluate_prec_zero, erased Codes, rejected⟩
  sensitivity := sensitivity arena.Law actual (erased Codes) rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@evaluate_prec_zero) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagConcreteEvaln.evaluate_prec_zero.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagCodePrimitives.PrecZero.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p v => (Code.prec p.1 p.2).eval v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagCodePrimitives
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrecZero

end

end Reg.D5.S0.Computability.WordNetwork.BiTagCodePrimitives

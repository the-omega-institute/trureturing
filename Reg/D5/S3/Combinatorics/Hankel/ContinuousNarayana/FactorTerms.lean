import D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound evidence for monomial contributions to bordered factors. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana
open scoped BigOperators Matrix Polynomial

noncomputable section

universe u

private def continuantTerms (b : ℕ → ℝ) (s n : ℕ) : List Contribution :=
  let p := jacobiContinuant b s n
  sumTerms p.support (fun j => [(j, p.coeff j)])

private theorem eval_continuantTerms (b : ℕ → ℝ) (s n : ℕ) :
    evalTerms (continuantTerms b s n) = jacobiContinuant b s n := by
  rw [continuantTerms, evalTerms_sum]
  simpa [evalTerms, Polynomial.sum] using
    (Polynomial.sum_monomial_eq (jacobiContinuant b s n))

namespace evalTerms_append

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (as bs : List Contribution),
    R.readout () () (evalTerms (as ++ bs))
      (evalTerms as + evalTerms bs)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h [] []

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.evalTerms_append)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.evalTerms_append, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.evalTerms_append) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.evalTerms_append.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms.evalTerms_append.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end evalTerms_append

namespace evalTerms_mul

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (as bs : List Contribution),
    R.readout () () (evalTerms (mulTerms as bs))
      (evalTerms as * evalTerms bs)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h [] []

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.evalTerms_mul)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.evalTerms_mul, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.evalTerms_mul) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.evalTerms_mul.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms.evalTerms_mul.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end evalTerms_mul

namespace mem_mulTerms

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => List Contribution) (fun _ => Contribution → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ xs a => a ∈ xs) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {as bs : List Contribution} {t : Contribution},
    R.readout () () (mulTerms as bs) t ↔
      ∃ a ∈ as, ∃ b ∈ bs, t = (a.1 + b.1, a.2 * b.2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h [(0, 1)] [(0, 1)] (0, 1)
  exact bad.mpr ⟨(0, 1), by simp, (0, 1), by simp, by norm_num⟩

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), [], [(0, 1)], ?_⟩
  intro h
  have hm : (0, (1 : ℝ)) ∈ ([] : List Contribution) :=
    Eq.mpr (congrFun h (0, 1)) (by
      change (0, (1 : ℝ)) ∈ ([(0, 1)] : List Contribution)
      simp)
  simp at hm

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.mem_mulTerms)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.mem_mulTerms, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.mem_mulTerms) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.mem_mulTerms.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms.mem_mulTerms.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ xs a => a ∈ xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end mem_mulTerms

namespace evalTerms_sum

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type u} (s : Finset ι) (f : ι → List Contribution),
    R.readout () () (evalTerms (sumTerms s f))
      (∑ i ∈ s, evalTerms (f i))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact @h (PUnit.{u+1}) ∅ (fun _ => [])

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena.{u} (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.evalTerms_sum.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.evalTerms_sum.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.evalTerms_sum.{u}) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.evalTerms_sum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms.evalTerms_sum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end evalTerms_sum

namespace mem_sumTerms

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => List Contribution) (fun _ => Contribution → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ xs a => a ∈ xs) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type u} {s : Finset ι} {f : ι → List Contribution}
    {t : Contribution},
    R.readout () () (sumTerms s f) t ↔ ∃ i ∈ s, t ∈ f i

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  classical
  have bad := @h (PUnit.{u+1}) {PUnit.unit} (fun _ => [(0, 1)]) (0, 1)
  exact bad.mpr ⟨PUnit.unit, by simp, by simp⟩

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), [], [(0, 1)], ?_⟩
  intro h
  have hm : (0, (1 : ℝ)) ∈ ([] : List Contribution) :=
    Eq.mpr (congrFun h (0, 1)) (by
      change (0, (1 : ℝ)) ∈ ([(0, 1)] : List Contribution)
      simp)
  simp at hm

def family : Registration arena.{u} (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.mem_sumTerms.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.mem_sumTerms.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.mem_sumTerms.{u}) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.mem_sumTerms.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms.mem_sumTerms.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ xs a => a ∈ xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end mem_sumTerms

namespace eval_peelFactorTerms

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) (interval : ℕ → ℕ → List Contribution)
    (_hinterval : ∀ s n, evalTerms (interval s n) = jacobiContinuant b s n)
    {k : ℕ} (I J : Fin k ↪o ℕ),
    R.readout () () (evalTerms (peelFactorTerms b interval I J))
      (jacobiMinor b I J)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) (continuantTerms (fun _ => 0)) (eval_continuantTerms _) 0 OrderEmbedding.ofIsEmpty OrderEmbedding.ofIsEmpty

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.eval_peelFactorTerms)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.eval_peelFactorTerms, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.eval_peelFactorTerms) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.eval_peelFactorTerms.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms.eval_peelFactorTerms.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end eval_peelFactorTerms

namespace eval_borderedFactorTerms

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) (interval : ℕ → ℕ → List Contribution)
    (_hinterval : ∀ s n, evalTerms (interval s n) = jacobiContinuant b s n)
    {M k : ℕ} (p : Fin M) (I J : Fin k ↪o Fin (M + 1)),
    R.readout () () (evalTerms (borderedFactorTerms b interval p I J))
      (matrixMinor (shiftedBordered b M p) I J)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) (continuantTerms (fun _ => 0)) (eval_continuantTerms _) 1 0 0 OrderEmbedding.ofIsEmpty OrderEmbedding.ofIsEmpty

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.eval_borderedFactorTerms)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.eval_borderedFactorTerms, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.eval_borderedFactorTerms) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.eval_borderedFactorTerms.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms.eval_borderedFactorTerms.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end eval_borderedFactorTerms

namespace borderedFactorTerms_nonneg

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) (interval : ℕ → ℕ → List Contribution)
    (_hb : ∀ h > 0, 0 ≤ b h)
    (_hinterval : ∀ s n, ∀ t ∈ interval s n, 0 ≤ t.2)
    {M k : ℕ} (p : Fin M) (I J : Fin k ↪o Fin (M + 1)),
    ∀ t ∈ borderedFactorTerms b interval p I J, R.readout () () 0 t.2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) (fun _ _ => []) (fun _ _ => le_rfl) (by simp) 1 0 0 OrderEmbedding.ofIsEmpty OrderEmbedding.ofIsEmpty (0, 1) (by simp [borderedFactorTerms])

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hle : (1 : ℝ) ≤ 0 := Eq.mp (congrFun h 0) le_rfl
  norm_num at hle

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.borderedFactorTerms_nonneg)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.borderedFactorTerms_nonneg, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.borderedFactorTerms_nonneg) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.borderedFactorTerms_nonneg.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms.borderedFactorTerms_nonneg.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end borderedFactorTerms_nonneg

end

end Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms

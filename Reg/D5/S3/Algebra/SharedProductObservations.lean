import D5.S3.Algebra.SharedProductObservations
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Basic

/-! Source-exact readouts for the shared-product bounds and recovery law. -/

namespace Reg.D5.S3.Algebra.SharedProductObservations

open _root_.D5.S3.Algebra.SharedProductObservations
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open scoped NNReal

set_option autoImplicit false
universe u v
noncomputable section

private abbrev R := Multiplicative (ULift.{u} ℝ)

private def point (x : ℝ) : R.{u} := Multiplicative.ofAdd (ULift.up x)

private theorem points_ne : point.{u} 0 ≠ point 1 := by
  intro h
  exact zero_ne_one (congrArg (fun x : R.{u} => x.toAdd.down) h)

private theorem dist_points (x y : ℝ) : dist (point.{u} x) (point y) = |x-y| :=
  Real.dist_eq x y

private def reset {G : Type u} (x : G) : Extension G :=
  let t := Trace.atom x
  ⟨t,t,t,t,t⟩

private def extend (x : R.{u}) (t : Trace R.{u}) : Extension R.{u} :=
  let s := Trace.atom x
  let e := Trace.fork s (Trace.atom t.value) (x * t.value) 0
  ⟨s,e,s,e,t⟩

private theorem extend_valid (x : R.{u}) (t : Trace R.{u}) (ht : t.Valid) :
    (extend x t).Valid := by
  refine ⟨.keepLeaf _ _ _, .keepFork _ _ (.keepLeaf _ _ _) (.keepLeaf _ _ _), rfl, ?_, ?_, ht⟩
  · simp [extend, Trace.atom, Trace.Valid]
  · simp [extend, Trace.atom, Trace.Valid, Trace.value]

private abbrev extSig := signature (Type u) Extension Extension
private def extActual : Realization extSig.{u} := realize extSig (fun _ _ x => x) (fun e => nomatch e)
private theorem extDepends (_ : Unit) :
    ∃ G : Type u, ∃ a b : Extension G, extActual.readout () G a ≠ extActual.readout () G b := by
  refine ⟨R.{u}, reset (point 0), reset (point 1), ?_⟩
  intro h
  exact points_ne (congrArg (fun x : Extension R.{u} => x.before.value) h)

namespace Append

private def erased : Realization extSig.{u} :=
  realize extSig (fun _ _ h => reset h.before.value) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := extSig.{u}
  Law R := ∀ {G : Type u} [Monoid G] [PseudoMetricSpace G]
    [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]
    (h : Extension G), h.Valid →
    dist (h.before.value * h.suffix.inputs.prod) h.after.value ≤
      ((R.readout () G h).budget : ℝ)

private theorem bad : ¬ arena.{u}.Law erased.{u} := by
  intro h
  let t : Trace R.{u} := .leaf (point 0) (point 1) 1
  have ht : t.Valid := by norm_num [t, Trace.Valid, dist_points]
  have hh := h (extend (point 0) t) (extend_valid _ _ ht)
  have hr : erased.{u}.readout () R.{u} (extend (point 0) t) = reset (point 0) := rfl
  rw [hr] at hh
  simp only [extend, t, reset, Trace.atom, Trace.inputs, Trace.value, List.prod_singleton,
    Extension.budget, Trace.budget, add_zero, NNReal.coe_zero] at hh
  change dist (point.{u} (0+0)) (point (0+1)) ≤ 0 at hh
  norm_num [dist_points] at hh

def source : Registration arena.{u} (type_of% @append_bound.{u}) where
  actual := extActual
  bridge := Iff.rfl
  variation := ⟨@append_bound.{u}, erased, bad⟩
  sensitivity := sensitivity arena.Law extActual erased bad
  dependence := extDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@append_bound.{u}) (Realization extSig.{u}) Unit Unit where
  unitName := .str ``append_bound "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize extSig (fun _ _ h => h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.SharedProductObservations
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Append

namespace Tail

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig := realize sig (fun _ _ n => n) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {G : Type u} [Group G] [PseudoMetricSpace G]
    [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]
    (a b : Trace G) (n : ℕ), a.SharesPrefix b n →
    (a.cutPrefix n).Valid → (b.cutPrefix n).Valid →
    dist (a.value * (a.inputs.drop n).prod⁻¹ * (b.inputs.drop n).prod) b.value ≤
      ((a.cutPrefix (R.readout () () n)).budget : ℝ) + ((b.cutPrefix n).budget : ℝ)

private theorem bad : ¬ arena.{u}.Law erased := by
  intro h
  let a : Trace R.{u} := .leaf (point 0) (point 1) 1
  let b : Trace R.{u} := .leaf (point 0) (point 0) 0
  have hshare : a.SharesPrefix b 0 := by simp [a, b, Trace.SharesPrefix, Trace.size, Trace.inputs]
  have ha : (a.cutPrefix 0).Valid := by
    norm_num [a, Trace.cutPrefix, Trace.size, Trace.inputs, Trace.Valid, dist_points]
  have hb : (b.cutPrefix 0).Valid := by
    norm_num [b, Trace.cutPrefix, Trace.size, Trace.inputs, Trace.Valid, dist_points]
  have hh := h a b 0 hshare ha hb
  have hr : erased.readout () () 0 = 1 := rfl
  rw [hr] at hh
  norm_num [a, b, Trace.cutPrefix, Trace.size, Trace.inputs, Trace.atom, Trace.value,
    Trace.budget, inv_mul_cancel_right, dist_points] at hh

def source : Registration arena.{u} (type_of% @compare_tails.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@compare_tails.{u}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@compare_tails.{u}) (Realization sig) Unit Unit where
  unitName := .str ``compare_tails "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.SharedProductObservations
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Tail

namespace Recovery

private def erased : Realization extSig.{u} :=
  realize extSig (fun _ _ h => reset h.after.value) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := extSig.{u}
  Law R := ∀ {G : Type u} [Monoid G] [PseudoMetricSpace G]
    [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] {I : Type v}
    (z : Sign G) (word : I → List G) (i j : I)
    (a b : Extension G), a.Valid → b.Valid →
    a.suffix.inputs.prod = (word i).prod → b.suffix.inputs.prod = (word j).prod →
    (R.readout () G a).before.value = b.before.value →
    (z.readout).r a.after.value b.after.value →
    ((((a.budget : ℝ) + b.budget < dist (word i).prod (z.elem * (word j).prod)) →
        a.after.value = b.after.value) ∧
      ((i ≠ j → z.separates (word i).prod (word j).prod ((a.budget : ℝ) + b.budget)) → i=j))

private theorem bad : ¬ arena.{u,v}.Law erased.{u} := by
  intro h
  let z : Sign R.{u} := ⟨1, one_mul _, fun _ => Commute.one_left _⟩
  let w (i : ULift.{v} Bool) : List R.{u} := [point (if i.down then 0 else 1)]
  let a : Extension R.{u} := extend (point 0) (Trace.atom (point 1))
  let b : Extension R.{u} := extend (point 1) (Trace.atom (point 0))
  have ha : a.Valid := extend_valid _ _ (by simp [Trace.atom, Trace.Valid])
  have hb : b.Valid := extend_valid _ _ (by simp [Trace.atom, Trace.Valid])
  have he : a.after.value = b.after.value := by
    change point.{u} (0+1) = point (1+0)
    norm_num
  have hstart : (erased.{u}.readout () R.{u} a).before.value = b.before.value := by
    change a.after.value = point.{u} 1
    change point.{u} (0+1) = point 1
    norm_num
  have hc := h z w ⟨false⟩ ⟨true⟩ a b ha hb rfl rfl hstart (Or.inl he)
  have hn (_ : (⟨false⟩ : ULift.{v} Bool) ≠ ⟨true⟩) :
      z.separates (w ⟨false⟩).prod (w ⟨true⟩).prod ((a.budget : ℝ) + b.budget) := by
    simp [Sign.separates, w, z, a, b, Extension.budget, extend, Trace.atom, Trace.budget, dist_points]
  have hh := congrArg ULift.down (hc.2 hn)
  exact Bool.noConfusion hh

def source : Registration arena.{u,v} (type_of% @recover.{u,v}) where
  actual := extActual
  bridge := Iff.rfl
  variation := ⟨@recover.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law extActual erased bad
  dependence := extDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@recover.{u,v}) (Realization extSig.{u}) Unit Unit where
  unitName := .str ``recover "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize extSig (fun _ _ h => h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.SharedProductObservations
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Recovery

end

end Reg.D5.S3.Algebra.SharedProductObservations

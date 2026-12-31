import D5.S3.Observer.Budget.EggFirstQuery
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source readouts for the two child capacities and the large-box obstruction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S3.Observer.Budget.EggFirstQuery.LeafBound

open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation.FirstQuery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit
open scoped BigOperators

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    ℕ (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature
    (fun _ eggs drops => capacity eggs drops)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun _ _ _ => 0)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {d : ℕ} {N : Fin d → ℕ} {eggs drops : ℕ}
      (strategy : EggStrategy N eggs drops) (S : Finset (Point N)),
      (∀ (x : Point N), x ∈ S → prediction strategy x = x) →
        S.card ≤ R.readout () eggs drops

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let sides : Fin 1 → ℕ := fun _ => 1
  let x : Point sides := fun _ => ⟨0, by decide⟩
  let strategy : EggStrategy sides 0 0 := .stop x
  have bad : ({x} : Finset (Point sides)).card ≤ 0 := h strategy {x} (by
    intro y hy
    have hyx : y = x := Finset.mem_singleton.mp hy
    subst y
    rfl)
  simp at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, 1, ?_⟩
  change capacity 1 0 ≠ capacity 1 1
  decide

def sourceRegistration :
    Registration arena (type_of% @leaf_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@leaf_bound, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@leaf_bound) (Realization signature) Unit Unit where
  unitName := .str ``leaf_bound "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ eggs drops => capacity eggs drops)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Budget.EggFirstQuery
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Budget.EggFirstQuery.LeafBound

namespace Reg.D5.S3.Observer.Budget.EggFirstQuery.UpperBoxCard

open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation.FirstQuery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit
open scoped BigOperators

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    ℕ (fun d => Fin d → ℕ) (fun d => Fin d → ℕ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ N => N)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun _ _ _ _ => 0)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {d : ℕ} {N : Fin d → ℕ} (q : Query N),
      (upperBox q).card = ∏ i : Fin d, (R.readout () d N i - (q i).val)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let q : Query (fun (_ : Fin 1) => 1) := fun _ => ⟨0, by exact Nat.zero_lt_succ 1⟩
  have bad := h q
  change (upperBox q).card = ∏ i : Fin 1, (0 - (q i).val) at bad
  rw [upperBox_card] at bad
  simp [q] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, (fun _ => 0), (fun _ => 1), ?_⟩
  intro same
  exact (by decide : (0 : ℕ) ≠ 1) (congrFun same (0 : Fin 1))

def sourceRegistration :
    Registration arena (type_of% @upperBox_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@upperBox_card, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@upperBox_card) (Realization signature) Unit Unit where
  unitName := .str ``upperBox_card "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ N => N)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Budget.EggFirstQuery
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "fn", "arg", "fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Budget.EggFirstQuery.UpperBoxCard

namespace Reg.D5.S3.Observer.Budget.EggFirstQuery.FirstSplit

open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation.FirstQuery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit
open scoped BigOperators

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    ℕ (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature
    (fun _ eggs drops => capacity eggs drops)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun _ _ _ => 0)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {d : ℕ} {N : Fin d → ℕ} {eggs drops : ℕ}
      (q : Query N) (broken : EggStrategy N eggs drops)
      (intact : EggStrategy N (eggs + 1) drops)
      (_correct : Correct (EggStrategy.drop q broken intact)),
      (∏ i : Fin d, N i) - R.readout () eggs drops ≤
        (∏ i : Fin d, (N i - (q i).val)) ∧
        (∏ i : Fin d, (N i - (q i).val)) ≤ capacity (eggs + 1) drops

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let sides : Fin 1 → ℕ := fun _ => 1
  let q : Query sides := fun _ => ⟨1, by decide⟩
  let x : Point sides := fun _ => ⟨0, by decide⟩
  let broken : EggStrategy sides 0 0 := .stop x
  let intact : EggStrategy sides 1 0 := .stop x
  have correct : Correct (EggStrategy.drop q broken intact) := by
    intro hidden
    funext i
    exact @Subsingleton.elim (Fin 1) inferInstance
      (prediction (EggStrategy.drop q broken intact) hidden i) (hidden i)
  have bad := (h q broken intact correct).1
  change (∏ i : Fin 1, sides i) - 0 ≤ (∏ i : Fin 1, (sides i - (q i).val)) at bad
  simp [sides, q] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, 1, ?_⟩
  change capacity 1 0 ≠ capacity 1 1
  decide

def sourceRegistration :
    Registration arena (type_of% @first_query) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@first_query, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@first_query) (Realization signature) Unit Unit where
  unitName := .str ``first_query "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ eggs drops => capacity eggs drops)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Budget.EggFirstQuery
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg",
        "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Budget.EggFirstQuery.FirstSplit

namespace Reg.D5.S3.Observer.Budget.EggFirstQuery.LargeBox

open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation.FirstQuery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit
open scoped BigOperators

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ n => n)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun _ _ _ => 0)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {d n : ℕ} (_hd : 0 < d) (f : Fin d → ℕ)
      (_bound : ∀ i : Fin d, f i ≤ n)
      (_large : n * (n - 1) ^ (d - 1) < ∏ i : Fin d, f i),
      (R.readout () () n) ^ 2 ∣ (∏ i : Fin d, f i) ∧
        ∀ p : ℕ, p.Prime → n < p → ¬ p ∣ (∏ i : Fin d, f i)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (h (d := 2) (n := 2) (by decide) (fun _ => 2)
    (fun _ => Nat.le_refl 2) (by decide)).1
  change (0 : ℕ) ^ 2 ∣ (∏ _i : Fin 2, (2 : ℕ)) at bad
  have vol : (∏ _i : Fin 2, (2 : ℕ)) = 4 := by decide
  rw [vol] at bad
  exact (by decide : ¬ (0 : ℕ) ^ 2 ∣ 4) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  change (1 : ℕ) ≠ 2
  decide

def sourceRegistration :
    Registration arena (type_of% @large_box) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@large_box, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@large_box) (Realization signature) Unit Unit where
  unitName := .str ``large_box "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Budget.EggFirstQuery
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Budget.EggFirstQuery.LargeBox

namespace Reg.D5.S3.Observer.Budget.EggFirstQuery.CubeSixDepth

open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation.FirstQuery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit
open scoped BigOperators

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => Point (fun _ : Fin 5 => 6)) (fun _ => Point (fun _ : Fin 5 => 6))

private def actual : Realization signature :=
  realize signature
    (fun _ _ x => x)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun _ _ _ _ => 0)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ (drops : ℕ) (strategy : EggStrategy (fun (_ : Fin 5) => 6) 9 drops),
      (∀ hidden, prediction strategy hidden = R.readout () () hidden) → 14 ≤ drops

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let x : Point (fun _ : Fin 5 => 6) := fun _ => 0
  have bad := h 0 (.stop x) (fun _ => rfl)
  exact (by decide : ¬ 14 ≤ (0 : ℕ)) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (fun _ => 0), (fun _ => 1), ?_⟩
  intro same
  exact (by decide : (0 : Fin 6) ≠ 1) (congrFun same (0 : Fin 5))

def sourceRegistration :
    Registration arena (type_of% @cube_six_depth) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cube_six_depth, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cube_six_depth) (Realization signature) Unit Unit where
  unitName := .str ``cube_six_depth "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ x => x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Budget.EggFirstQuery
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Budget.EggFirstQuery.CubeSixDepth

import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery

open scoped BigOperators
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery
open _root_.D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.FinsetAdapter

namespace Reg.D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery
noncomputable section

private abbrev singleSignature (P : Type 1) (X : P → Type) : Signature where
  Params := P
  State := X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private theorem singleSensitivity {P : Type 1} {X : P → Type}
    {law : Realization (singleSignature P X) → Prop}
    (actual bad : Realization (singleSignature P X)) (hbad : ¬ law bad) :
    Sensitivity ⟨singleSignature P X, law⟩ actual := by
  constructor
  · intro i
    refine ⟨bad, ?_, ?_, hbad⟩
    · intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

namespace MassAdapter

private abbrev Params := Σ α : Type, Finset α
abbrev signature : Signature := singleSignature Params (fun p => p.1 → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p f => mass p.2.toList f) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {α : Type} (S : Finset α) (f : α → ℝ),
    R.readout () ⟨α,S⟩ f = ∑ i ∈ S, f i

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h ({()} : Finset Unit) (fun _ => (1 : ℝ))
  norm_num [rejected, realize] at hc

private theorem dep : ObservationalDependence signature actual := by
  intro i
  cases i
  let S : Finset Unit := {()}
  let p : Params := ⟨Unit, S⟩
  refine ⟨p, (fun _ => (0 : ℝ)), (fun _ => (1 : ℝ)), ?_⟩
  change mass S.toList (fun _ => (0 : ℝ)) ≠ mass S.toList (fun _ => (1 : ℝ))
  rw [mass_toList, mass_toList]
  norm_num [S]

def source : Registration arena (type_of% (@mass_toList)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mass_toList, rejected, rejected_law⟩
  sensitivity := singleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dep

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@mass_toList) (Realization signature) Type Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.FinsetAdapter.mass_toList.__information_unit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.MassAdapter.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p f => mass p.2.toList f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MassAdapter

namespace FilterAdapter

private abbrev Params := Σ α : Type, Σ _ : Finset α, α → Bool
abbrev signature : Signature := singleSignature Params (fun p => p.1 → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p f => mass (p.2.1.toList.filter p.2.2) f) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {α : Type} (S : Finset α) (b : α → Bool) (f : α → ℝ),
    R.readout () ⟨α,S,b⟩ f = ∑ i ∈ S.filter (fun i => b i = true), f i

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h ({()} : Finset Unit) (fun _ => true) (fun _ => (1 : ℝ))
  norm_num [rejected, realize] at hc

private theorem dep : ObservationalDependence signature actual := by
  intro i
  cases i
  let S : Finset Unit := {()}
  let p : Params := ⟨Unit, S, fun _ => true⟩
  refine ⟨p, (fun _ => (0 : ℝ)), (fun _ => (1 : ℝ)), ?_⟩
  change mass (S.toList.filter (fun _ => true)) (fun _ => (0 : ℝ)) ≠
    mass (S.toList.filter (fun _ => true)) (fun _ => (1 : ℝ))
  rw [mass_filter_toList, mass_filter_toList]
  norm_num [S]

def source : Registration arena (type_of% (@mass_filter_toList)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mass_filter_toList, rejected, rejected_law⟩
  sensitivity := singleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dep

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@mass_filter_toList) (Realization signature) Type Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.FinsetAdapter.mass_filter_toList.__information_unit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.FilterAdapter.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p f => mass (p.2.1.toList.filter p.2.2) f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery
    definition := none
    coordinates := #[0,1,2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FilterAdapter

namespace TVAdapter

private abbrev Params := Σ α : Type, Σ _ : Finset α, α → ℝ
abbrev signature : Signature := singleSignature Params (fun p => p.1 → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p q => halfL1 p.2.1.toList p.2.2 q) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {α : Type} (S : Finset α) (p q : α → ℝ),
    R.readout () ⟨α,S,p⟩ q = (1/2 : ℝ) * ∑ i ∈ S, |p i-q i|

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h ({()} : Finset Unit) (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ))
  norm_num [rejected, realize] at hc

private theorem dep : ObservationalDependence signature actual := by
  intro i
  cases i
  let S : Finset Unit := {()}
  let p : Params := ⟨Unit, S, fun _ => (0 : ℝ)⟩
  refine ⟨p, (fun _ => (0 : ℝ)), (fun _ => (1 : ℝ)), ?_⟩
  change halfL1 S.toList (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) ≠
    halfL1 S.toList (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
  rw [tv_toList, tv_toList]
  norm_num [S]

def source : Registration arena (type_of% (@tv_toList)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tv_toList, rejected, rejected_law⟩
  sensitivity := singleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dep

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@tv_toList) (Realization signature) Type Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.FinsetAdapter.tv_toList.__information_unit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.TVAdapter.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p q => halfL1 p.2.1.toList p.2.2 q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery
    definition := none
    coordinates := #[0,1,2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TVAdapter

namespace AffineEnvelope

private abbrev Params := Σ α : Type, Σ _ : List α, Σ _ : α → ℝ, Σ _ : α → ℝ, Σ _ : α → ℝ, α → ℝ
abbrev signature : Signature := singleSignature Params (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ ⟨_, xs,p,q,pp,qq⟩ a =>
      halfL1 xs (affine a p q) (affine a pp qq)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {α : Type} (xs : List α) (p q pp qq : α → ℝ) (err : ℝ),
      (∀ a : ℝ, 0 ≤ a → a ≤ 1 → R.readout () ⟨α,xs,p,q,pp,qq⟩ a ≤ err) ↔
      (halfL1 xs p pp ≤ err ∧ halfL1 xs q qq ≤ err)

private theorem witness_large :
    ¬ halfL1 ({()} : Finset Unit).toList (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) ≤ 0 := by
  rw [tv_toList]
  norm_num

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let xs := ({()} : Finset Unit).toList
  have h' := h xs (fun _ => (1 : ℝ)) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0
  have hl : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      rejected.readout () ⟨Unit,xs,fun _ => (1:ℝ),fun _ => 0,fun _ => 0,fun _ => 0⟩ a ≤ 0 := by
    intro _ _ _
    change (0 : ℝ) ≤ 0
    exact le_rfl
  exact witness_large ((h'.mp hl).1)

private theorem dep : ObservationalDependence signature actual := by
  intro i
  cases i
  let S : Finset Unit := {()}
  let p : Params := ⟨Unit,S.toList, fun _ => (1:ℝ), fun _ => 0, fun _ => 0, fun _ => 0⟩
  refine ⟨p, 0, 1, ?_⟩
  change halfL1 S.toList (affine 0 (fun _ => 1) (fun _ => 0)) (affine 0 (fun _ => 0) (fun _ => 0)) ≠
    halfL1 S.toList (affine 1 (fun _ => 1) (fun _ => 0)) (affine 1 (fun _ => 0) (fun _ => 0))
  have a₀ (f g : Unit → ℝ) : affine 0 f g = g := by funext i; simp [affine]
  have a₁ (f g : Unit → ℝ) : affine 1 f g = f := by funext i; simp [affine]
  rw [a₀, a₀, a₁, a₁, tv_toList, tv_toList]
  norm_num [S]

def source : Registration arena (type_of% (@affine_budget_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affine_budget_iff, rejected, rejected_law⟩
  sensitivity := singleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dep

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@affine_budget_iff) (Realization signature) Type Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.affine_budget_iff.__information_unit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.AffineEnvelope.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ⟨_, xs,p,q,pp,qq⟩ a =>
      halfL1 xs (affine a p q) (affine a pp qq)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery
    definition := none
    coordinates := #[0,1,2,3,4,5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AffineEnvelope

namespace FiniteEnvelope

private abbrev Params := Σ α : Type, Σ _ : List α, Σ _ : α → Bool, Σ _ : α → ℝ, Σ _ : α → ℝ, ℝ
abbrev signature : Signature := singleSignature Params (fun _ => ℝ)

private def readout (p : Params) (k : ℝ) : ℝ :=
  let ⟨_, xs,tag,base,uniform,r⟩ := p
  if k = 0 then 0 else
    max (k * mass (xs.filter tag) (fun i => _root_.D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.posPart (uniform i-base i/r)))
      (k * mass (xs.filter (fun i => !(tag i)))
        (fun i => _root_.D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.posPart (uniform i-base i/(1-r))))

private def actual : Realization signature :=
  realize signature (fun _ p k => readout p k) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {α : Type} (xs : List α) (tag : α → Bool)
    (base uniform p q : α → ℝ) (r k err : ℝ)
    (_hk : 0 ≤ k) (_hl : 0 ≤ r-k) (_hh : r+k ≤ 1)
    (_hb : ∀ i, 0 ≤ base i) (_hu : ∀ i, 0 ≤ uniform i)
    (_hb₀ : mass xs base = 1)
    (_hpos : ∀ i, tag i = true → p i = base i+k*uniform i ∧ q i = base i-k*uniform i)
    (_hneg : ∀ i, tag i = false → q i = base i+k*uniform i ∧ p i = base i-k*uniform i)
    (_hbp : mass (xs.filter tag) base = r)
    (_hup : mass (xs.filter tag) uniform = 1)
    (_hum : mass (xs.filter (fun i => !(tag i))) uniform = 1),
    (∃ a b : α → ℝ, mass xs a = 1 ∧ mass xs b = 1 ∧
      (∀ i, 0 ≤ a i ∧ 0 ≤ b i) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        halfL1 xs (affine t p q)
          (fun i => outHi (t*(r+k)+(1-t)*(r-k)) (a i) (b i)) ≤ err)) ↔
    R.readout () ⟨α,xs,tag,base,uniform,r⟩ k ≤ err

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let xs := [true, false]
  let tag : Bool → Bool := id
  let base : Bool → ℝ := fun _ => 1/2
  let u : Bool → ℝ := fun _ => 1
  have hh := h xs tag base u base base (1/2) 0 (-1)
    (by norm_num) (by norm_num) (by norm_num)
    (by intro; norm_num [base]) (by intro; norm_num [u])
    (by norm_num [xs,base,mass])
    (by intro; simp [base])
    (by intro; simp [base])
    (by norm_num [xs,tag,base,mass])
    (by norm_num [xs,tag,u,mass])
    (by norm_num [xs,tag,u,mass])
  have witness := hh.mpr (by change (-1 : ℝ) ≤ -1; exact le_rfl)
  have hc := (finite_all_contrasts_budget_iff xs tag base u base base (1/2) 0 (-1)
    (by norm_num) (by norm_num) (by norm_num)
    (by intro; norm_num [base]) (by intro; norm_num [u])
    (by norm_num [xs,base,mass])
    (by intro; simp [base])
    (by intro; simp [base])
    (by norm_num [xs,tag,base,mass])
    (by norm_num [xs,tag,u,mass])
    (by norm_num [xs,tag,u,mass])).mp witness
  norm_num at hc

private theorem dep : ObservationalDependence signature actual := by
  intro i
  cases i
  let p : Params :=
    ⟨Bool × Bool, [(true,true),(true,false),(false,true),(false,false)],
      Prod.fst, fun z => if z.2 then 3/8 else 1/8, fun _ => 1/2, 1/2⟩
  refine ⟨p, 0, 1/4, ?_⟩
  change readout p 0 ≠ readout p (1/4)
  norm_num [readout,p,mass,_root_.D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.posPart,max_def]

def source : Registration arena (type_of% (@finite_all_contrasts_budget_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_all_contrasts_budget_iff, rejected, rejected_law⟩
  sensitivity := singleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dep

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@finite_all_contrasts_budget_iff) (Realization signature) Type Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.finite_all_contrasts_budget_iff.__information_unit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.FiniteEnvelope.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p k => readout p k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery
    definition := none
    coordinates := #[0,1,2,3,4,7]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","arg","fn","arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiniteEnvelope
end
end Reg.D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery

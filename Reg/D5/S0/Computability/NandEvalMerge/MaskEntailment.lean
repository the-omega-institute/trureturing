import D5.S0.Computability.NandEvalMerge.MaskEntailment
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Information registrations for the conflict-mask entailment theorems. -/

set_option autoImplicit false

noncomputable section
namespace Reg.D5.S0.Computability.NandEvalMerge.MaskEntailment
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S0.Computability.NandEvalMerge.Kernel
open _root_.D5.S0.Computability.NandEvalMerge.MaskEntailment

/-! The conflict-mask cone evaluation from the seeded table, read at a fixed state and cut
as a function of the cone. -/

private abbrev maskSignature := Reg.Support.SingleDependentReadout.signature
  ((_ : State) × List Nat) (fun _ => List Nat) (fun _ => Option (Tree Word × Word))
private abbrev maskArena : Arena where
  signature := maskSignature
  Law r := ∀ {s : State} {cut cone : List Nat} {σ : Tree Word} {d : Word},
    cut.length ≤ 6 → s.find 0 ∉ cut.map s.find → s.find 1 ∉ cut.map s.find →
    s.find 0 ≠ s.find 1 → r.readout () ⟨s, cut⟩ cone = some (σ, d) →
    ∀ {x y : Nat} {wx wy : Word}, σ.get x = some wx → σ.get y = some wy →
      (((wx ^^^ wy) &&& ~~~d) = 0#64 ↔ ∀ β, Consistent s cone β → β x = β y)
private def maskActual : Realization maskSignature :=
  realize maskSignature (fun _ p cone => evalCone p.1 false cone (seed (p.2.map p.1.find) 0
    ((Tree.leaf.set (p.1.find 0) 0#64).set (p.1.find 1) (BitVec.allOnes 64))) 0#64)
    (fun e => nomatch e)
private def zeroTable : Tree Word := (Tree.leaf.set 0 0#64).set 1 0#64
private def maskErased : Realization maskSignature :=
  realize maskSignature (fun _ _ _ => some (zeroTable, 0#64)) (fun e => nomatch e)
private theorem mask_erased_fails : ¬ maskArena.Law maskErased := by
  intro h
  have hiff := @h (State.init 0) [] [] zeroTable 0#64 (by decide) (by simp) (by simp) (by decide)
    rfl 0 1 0#64 0#64 rfl rfl
  have := hiff.mp (by decide) (fun i => decide (i = 1)) ⟨by decide, by decide, by simp⟩
  revert this
  decide
private theorem mask_dependence : ObservationalDependence maskSignature maskActual := by
  intro role
  cases role
  refine ⟨⟨State.init 0, []⟩, [], [5], ?_⟩
  intro h
  exact absurd (congrArg Option.isSome h) (by decide)

def maskSource : Registration maskArena (type_of% (@mask_entailment)) where
  actual := maskActual
  bridge := Iff.rfl
  variation := ⟨@mask_entailment, maskErased, mask_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity maskArena.Law maskActual
    maskErased mask_erased_fails
  dependence := mask_dependence

def maskRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@mask_entailment) (Realization maskSignature) Unit Unit where
  unitName := `D5.S0.Computability.NandEvalMerge.MaskEntailment.mask_entailment.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.MaskEntailment.maskSource
  realizationSource := none
  generated := false
  arena := .source ⟨maskArena⟩
  objectArena := .source ⟨maskArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source maskArena ⟨maskSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize maskSignature (fun _ p cone => evalCone p.1 false cone
    (seed (p.2.map p.1.find) 0
      ((Tree.leaf.set (p.1.find 0) 0#64).set (p.1.find 1) (BitVec.allOnes 64))) 0#64)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.NandEvalMerge.MaskEntailment
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The single-write cone evaluation from the empty mask, read at a fixed state and start
table as a function of the cone. -/

private abbrev strictSignature := Reg.Support.SingleDependentReadout.signature
  ((_ : State) × Tree Word) (fun _ => List Nat) (fun _ => Option (Tree Word × Word))
private abbrev strictArena : Arena where
  signature := strictSignature
  Law r := ∀ (s : State) (σ : Tree Word) (gs : List Nat) (q : Tree Word × Word),
    r.readout () ⟨s, σ⟩ gs = some q ↔ evalCone s false gs σ 0#64 = some q ∧ q.2 = 0#64
private def strictActual : Realization strictSignature :=
  realize strictSignature (fun _ p gs => evalCone p.1 true gs p.2 0#64) (fun e => nomatch e)
private def strictErased : Realization strictSignature :=
  realize strictSignature (fun _ _ _ => none) (fun e => nomatch e)
private theorem strict_erased_fails : ¬ strictArena.Law strictErased := by
  intro h
  have := (h (State.init 0) Tree.leaf [] (Tree.leaf, 0#64)).mpr ⟨rfl, rfl⟩
  cases this
private theorem strict_dependence : ObservationalDependence strictSignature strictActual := by
  intro role
  cases role
  refine ⟨⟨State.init 0, Tree.leaf⟩, [], [5], ?_⟩
  intro h
  exact absurd (congrArg Option.isSome h) (by decide)

def strictSource : Registration strictArena (type_of% (@strict_iff_empty_mask)) where
  actual := strictActual
  bridge := Iff.rfl
  variation := ⟨@strict_iff_empty_mask, strictErased, strict_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity strictArena.Law strictActual
    strictErased strict_erased_fails
  dependence := strict_dependence

def strictRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@strict_iff_empty_mask) (Realization strictSignature) Unit Unit where
  unitName :=
    `D5.S0.Computability.NandEvalMerge.MaskEntailment.strict_iff_empty_mask.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.MaskEntailment.strictSource
  realizationSource := none
  generated := false
  arena := .source ⟨strictArena⟩
  objectArena := .source ⟨strictArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source strictArena ⟨strictSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize strictSignature (fun _ p gs => evalCone p.1 true gs p.2 0#64)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.NandEvalMerge.MaskEntailment
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The seeded cone evaluation, read at a fixed state, rule and cut as a function of the
cone. -/

private abbrev invSignature := Reg.Support.SingleDependentReadout.signature
  ((_ : State) × (_ : Bool) × List Nat) (fun _ => List Nat) (fun _ => Option (Tree Word × Word))
private abbrev invArena : Arena where
  signature := invSignature
  Law r := ∀ {s : State} {strict : Bool} {cut cone : List Nat} {σ : Tree Word} {d : Word}
    (Q : Nat → Word → Prop) (L : Nat → Prop),
    Q (s.find 0) 0#64 → Q (s.find 1) (BitVec.allOnes 64) →
    (∀ (k : Nat) (hk : k < cut.length), Q (s.find cut[k]) (basis k)) →
    (∀ g ∈ cone, ∀ a b wa wb, s.defs.get g = some (.nand a b) →
      Q (s.find a) wa → Q (s.find b) wb → Q (s.find g) (~~~(wa &&& wb))) →
    (∀ x w w', Q x w → Q x w' → ∀ m, L m → w.getLsbD m = w'.getLsbD m) →
    r.readout () ⟨s, strict, cut⟩ cone = some (σ, d) →
    (∀ x w, σ.get x = some w → Q x w) ∧ ∀ m, L m → d.getLsbD m = false
private def invActual : Realization invSignature :=
  realize invSignature (fun _ p cone => evalCone p.1 p.2.1 cone (seed (p.2.2.map p.1.find) 0
    ((Tree.leaf.set (p.1.find 0) 0#64).set (p.1.find 1) (BitVec.allOnes 64))) 0#64)
    (fun e => nomatch e)
private def onesTable : Tree Word := Tree.leaf.set 0 (BitVec.allOnes 64)
private def invErased : Realization invSignature :=
  realize invSignature (fun _ _ _ => some (onesTable, 0#64)) (fun e => nomatch e)
private theorem inv_erased_fails : ¬ invArena.Law invErased := by
  intro h
  have := (@h (State.init 0) true [] [] onesTable 0#64 (fun x w => x = 0 → w = 0#64)
    (fun _ => False) (fun _ => rfl) (fun e => absurd e (by decide)) (fun _ hk => by simp at hk)
    (fun _ hg => by simp at hg) (fun _ _ _ _ _ _ hm => hm.elim) rfl).1 0 _ rfl rfl
  revert this
  decide
private theorem inv_dependence : ObservationalDependence invSignature invActual := by
  intro role
  cases role
  refine ⟨⟨State.init 0, true, []⟩, [], [5], ?_⟩
  intro h
  exact absurd (congrArg Option.isSome h) (by decide)

def invSource : Registration invArena (type_of% (@seeded_cone_invariant)) where
  actual := invActual
  bridge := Iff.rfl
  variation := ⟨@seeded_cone_invariant, invErased, inv_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity invArena.Law invActual
    invErased inv_erased_fails
  dependence := inv_dependence

def invRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@seeded_cone_invariant) (Realization invSignature) Unit Unit where
  unitName :=
    `D5.S0.Computability.NandEvalMerge.MaskEntailment.seeded_cone_invariant.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.MaskEntailment.invSource
  realizationSource := none
  generated := false
  arena := .source ⟨invArena⟩
  objectArena := .source ⟨invArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source invArena ⟨invSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize invSignature (fun _ p cone => evalCone p.1 p.2.1 cone
    (seed (p.2.2.map p.1.find) 0
      ((Tree.leaf.set (p.1.find 0) 0#64).set (p.1.find 1) (BitVec.allOnes 64))) 0#64)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.NandEvalMerge.MaskEntailment
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Computability.NandEvalMerge.MaskEntailment

import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Cardinality

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev rankSignature : Signature :=
  signature Unit (fun _ => Affine) (fun _ => ℕ)

private def actual : Realization rankSignature :=
  realize rankSignature (fun _ _ f => rank f) (fun e => nomatch e)

private def erased : Realization rankSignature :=
  realize rankSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends_on_rank : ObservationalDependence rankSignature actual := by
  intro role
  cases role
  refine ⟨(), identity, constant (0, 0, 0), ?_⟩
  change rank identity ≠ rank (constant (0, 0, 0))
  decide +kernel

private abbrev fiberArena : Arena where
  signature := rankSignature
  Law O := ∀ (f : Affine) {y : Cell}, y ∈ Set.range (eval f) →
    Fintype.card {x : Cell // eval f x = y} = 4 ^ (3 - O.readout () () f)

private theorem fiber_erasure_rejected : ¬ fiberArena.Law erased := by
  intro bad
  let y : Cell := (0, 0, 0)
  have hy : y ∈ Set.range (eval identity) := ⟨y, eval_identity y⟩
  have hErased := bad identity hy
  have hActual := fiber_card identity hy
  change Fintype.card {x : Cell // eval identity x = y} = 64 at hErased
  change Fintype.card {x : Cell // eval identity x = y} = 1 at hActual
  exact (by decide : (1 : ℕ) ≠ 64) (hActual.symm.trans hErased)

def fiberFamily : Registration fiberArena (type_of% @fiber_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fiber_card, erased, fiber_erasure_rejected⟩
  sensitivity := sensitivity fiberArena.Law actual erased fiber_erasure_rejected
  dependence := depends_on_rank

def fiberAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fiber_card) (Realization rankSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.fiber_card.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Cardinality.fiberFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fiberArena⟩
  objectArena := .source ⟨fiberArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source fiberArena ⟨fiberFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature (fun _ _ f => rank f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev imageArena : Arena where
  signature := rankSignature
  Law O := ∀ f : Affine, (Finset.univ.image (eval f)).card = 4 ^ O.readout () () f

private theorem image_erasure_rejected : ¬ imageArena.Law erased := by
  intro bad
  have hErased := bad identity
  have hActual := image_card identity
  change (Finset.univ.image (eval identity)).card = 1 at hErased
  change (Finset.univ.image (eval identity)).card = 64 at hActual
  exact (by decide : (64 : ℕ) ≠ 1) (hActual.symm.trans hErased)

def imageFamily : Registration imageArena (type_of% @image_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@image_card, erased, image_erasure_rejected⟩
  sensitivity := sensitivity imageArena.Law actual erased image_erasure_rejected
  dependence := depends_on_rank

def imageAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@image_card) (Realization rankSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.image_card.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Cardinality.imageFamily
  realizationSource := none
  generated := false
  arena := .source ⟨imageArena⟩
  objectArena := .source ⟨imageArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source imageArena ⟨imageFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature (fun _ _ f => rank f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Cardinality

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.CompositionSupport

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev supportSignature : Signature :=
  signature Affine (fun _ => Affine) (fun _ => Finset (Fin 3))

private def actual : Realization supportSignature :=
  realize supportSignature (fun _ g f => support (comp g f)) (fun e => nomatch e)

private def erased : Realization supportSignature :=
  realize supportSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := supportSignature
  Law O := ∀ g f : Affine, O.readout () g f = support g ∩ support f

private theorem erasure_rejected : ¬ arena.Law erased := by
  intro bad
  have h := bad identity identity
  change ∅ = support identity ∩ support identity at h
  exact (by decide +kernel : (∅ : Finset (Fin 3)) ≠ support identity ∩ support identity) h

private theorem depends_on_support : ObservationalDependence supportSignature actual := by
  intro role
  cases role
  refine ⟨identity, identity, constant (0, 0, 0), ?_⟩
  change support (comp identity identity) ≠ support (comp identity (constant (0, 0, 0)))
  decide +kernel

def family : Registration arena (type_of% @support_comp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@support_comp, erased, erasure_rejected⟩
  sensitivity := sensitivity arena.Law actual erased erasure_rejected
  dependence := depends_on_support

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@support_comp) (Realization supportSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.support_comp.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.CompositionSupport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize supportSignature (fun _ g f => support (comp g f)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.CompositionSupport

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Constants

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev zeroCell : Cell := (0, 0, 0)
private abbrev otherCell : Cell := (1, 0, 0)

private abbrev outputSignature : Signature :=
  signature Affine (fun _ => Cell) (fun _ => Cell)

private def outputActual : Realization outputSignature :=
  realize outputSignature (fun _ f x => eval f x) (fun e => nomatch e)

private def outputErased : Realization outputSignature :=
  realize outputSignature (fun _ _ _ => zeroCell) (fun e => nomatch e)

private abbrev compConstantArena : Arena where
  signature := outputSignature
  Law O := ∀ (f : Affine) (x : Cell), comp f (constant x) = constant (O.readout () f x)

private theorem comp_constant_erasure_rejected : ¬ compConstantArena.Law outputErased := by
  intro bad
  have h := bad identity otherCell
  rw [comp_constant, eval_identity] at h
  exact (by decide +kernel : constant otherCell ≠ constant zeroCell) h

private theorem output_dependence : ObservationalDependence outputSignature outputActual := by
  intro role
  cases role
  refine ⟨identity, zeroCell, otherCell, ?_⟩
  change eval identity zeroCell ≠ eval identity otherCell
  simp only [eval_identity]
  decide

def compConstantFamily : Registration compConstantArena (type_of% @comp_constant) where
  actual := outputActual
  bridge := Iff.rfl
  variation := ⟨@comp_constant, outputErased, comp_constant_erasure_rejected⟩
  sensitivity := sensitivity compConstantArena.Law outputActual outputErased
    comp_constant_erasure_rejected
  dependence := output_dependence

def compConstantAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@comp_constant) (Realization outputSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.comp_constant.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Constants.compConstantFamily
  realizationSource := none
  generated := false
  arena := .source ⟨compConstantArena⟩
  objectArena := .source ⟨compConstantArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source compConstantArena ⟨compConstantFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize outputSignature (fun _ f x => eval f x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev leftZeroSignature : Signature :=
  signature Affine (fun _ => Affine) (fun _ => Affine)

private def leftZeroActual : Realization leftZeroSignature :=
  realize leftZeroSignature (fun _ f g => comp f g) (fun e => nomatch e)

private def leftZeroErased : Realization leftZeroSignature :=
  realize leftZeroSignature (fun _ _ _ => constant zeroCell) (fun e => nomatch e)

private abbrev leftZeroArena : Arena where
  signature := leftZeroSignature
  Law O := ∀ f : Affine, (∀ g : Affine, O.readout () f g = f) ↔ ∃ x, f = constant x

private theorem left_zero_erasure_rejected : ¬ leftZeroArena.Law leftZeroErased := by
  intro bad
  have h := ((bad (constant otherCell)).2 ⟨otherCell, rfl⟩) identity
  exact (by decide +kernel : constant zeroCell ≠ constant otherCell) h

private theorem left_zero_dependence : ObservationalDependence leftZeroSignature leftZeroActual := by
  intro role
  cases role
  refine ⟨identity, identity, constant zeroCell, ?_⟩
  change comp identity identity ≠ comp identity (constant zeroCell)
  decide +kernel

def leftZeroFamily : Registration leftZeroArena (type_of% @left_zero_iff) where
  actual := leftZeroActual
  bridge := Iff.rfl
  variation := ⟨@left_zero_iff, leftZeroErased, left_zero_erasure_rejected⟩
  sensitivity := sensitivity leftZeroArena.Law leftZeroActual leftZeroErased
    left_zero_erasure_rejected
  dependence := left_zero_dependence

def leftZeroAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@left_zero_iff) (Realization leftZeroSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.left_zero_iff.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Constants.leftZeroFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leftZeroArena⟩
  objectArena := .source ⟨leftZeroArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source leftZeroArena ⟨leftZeroFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize leftZeroSignature (fun _ f g => comp f g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev idealSignature : Signature :=
  signature Affine (fun _ => Cell) (fun _ => Affine)

private def idealActual : Realization idealSignature :=
  realize idealSignature (fun _ f x => comp f (constant x)) (fun e => nomatch e)

private def idealErased : Realization idealSignature :=
  realize idealSignature (fun _ _ _ => identity) (fun e => nomatch e)

private abbrev idealArena : Arena where
  signature := idealSignature
  Law O :=
    (∀ f x, O.readout () f x ∈ Set.range constant ∧
      comp (constant x) f ∈ Set.range constant) ∧
    ∀ I : Set Affine, I.Nonempty →
      (∀ f g, g ∈ I → comp f g ∈ I) →
      (∀ f g, f ∈ I → comp f g ∈ I) → Set.range constant ⊆ I

private theorem ideal_erasure_rejected : ¬ idealArena.Law idealErased := by
  intro bad
  have h := (bad.1 identity zeroCell).1
  change identity ∈ Set.range constant at h
  obtain ⟨x, hx⟩ := h
  have hScale := congrArg (fun f : Affine => f.scale.1) hx
  exact (by decide : (0 : Fin 4) ≠ 1) hScale

private theorem ideal_dependence : ObservationalDependence idealSignature idealActual := by
  intro role
  cases role
  refine ⟨identity, zeroCell, otherCell, ?_⟩
  change comp identity (constant zeroCell) ≠ comp identity (constant otherCell)
  simp only [comp_constant, eval_identity]
  decide +kernel

def idealFamily : Registration idealArena (type_of% @constant_ideal) where
  actual := idealActual
  bridge := Iff.rfl
  variation := ⟨@constant_ideal, idealErased, ideal_erasure_rejected⟩
  sensitivity := sensitivity idealArena.Law idealActual idealErased ideal_erasure_rejected
  dependence := ideal_dependence

def idealAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@constant_ideal) (Realization idealSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.constant_ideal.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Constants.idealFamily
  realizationSource := none
  generated := false
  arena := .source ⟨idealArena⟩
  objectArena := .source ⟨idealArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source idealArena ⟨idealFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize idealSignature (fun _ f x => comp f (constant x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Constants

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.RankLaws

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev compRankSignature : Signature :=
  signature Affine (fun _ => Affine) (fun _ => ℕ)

private def compRankActual : Realization compRankSignature :=
  realize compRankSignature (fun _ g f => rank (comp g f)) (fun e => nomatch e)

private def compRankErased : Realization compRankSignature :=
  realize compRankSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev compRankArena : Arena where
  signature := compRankSignature
  Law O := ∀ g f : Affine, O.readout () g f ≤ min (rank g) (rank f)

private theorem comp_rank_erasure_rejected : ¬ compRankArena.Law compRankErased := by
  intro bad
  have h := bad (constant (0, 0, 0)) identity
  change (1 : ℕ) ≤ 0 at h
  exact (by decide : ¬ (1 : ℕ) ≤ 0) h

private theorem comp_rank_dependence : ObservationalDependence compRankSignature compRankActual := by
  intro role
  cases role
  refine ⟨identity, identity, constant (0, 0, 0), ?_⟩
  change rank (comp identity identity) ≠ rank (comp identity (constant (0, 0, 0)))
  decide +kernel

def compRankFamily : Registration compRankArena (type_of% @rank_comp_le) where
  actual := compRankActual
  bridge := Iff.rfl
  variation := ⟨@rank_comp_le, compRankErased, comp_rank_erasure_rejected⟩
  sensitivity := sensitivity compRankArena.Law compRankActual compRankErased
    comp_rank_erasure_rejected
  dependence := comp_rank_dependence

def compRankAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_comp_le) (Realization compRankSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.rank_comp_le.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.RankLaws.compRankFamily
  realizationSource := none
  generated := false
  arena := .source ⟨compRankArena⟩
  objectArena := .source ⟨compRankArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source compRankArena ⟨compRankFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize compRankSignature (fun _ g f => rank (comp g f)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev compSignature : Signature :=
  signature Affine (fun _ => Affine) (fun _ => Affine)

private def compActual : Realization compSignature :=
  realize compSignature (fun _ g f => comp g f) (fun e => nomatch e)

private def compErased : Realization compSignature :=
  realize compSignature (fun _ _ _ => identity) (fun e => nomatch e)

private abbrev rankDropArena : Arena where
  signature := compSignature
  Law O := ∀ g f : Affine, rank (comp g f) < rank f →
    ¬ Function.Injective (eval (O.readout () g f))

private theorem rank_drop_erasure_rejected : ¬ rankDropArena.Law compErased := by
  intro bad
  have hRank : rank (comp (constant (0, 0, 0)) identity) < rank identity := by decide +kernel
  have h := bad (constant (0, 0, 0)) identity hRank
  change ¬ Function.Injective (eval identity) at h
  apply h
  intro x y hxy
  simpa only [eval_identity] using hxy

private theorem comp_dependence : ObservationalDependence compSignature compActual := by
  intro role
  cases role
  refine ⟨identity, identity, constant (0, 0, 0), ?_⟩
  change comp identity identity ≠ comp identity (constant (0, 0, 0))
  decide +kernel

def rankDropFamily : Registration rankDropArena (type_of% @rank_drop_noninjective) where
  actual := compActual
  bridge := Iff.rfl
  variation := ⟨@rank_drop_noninjective, compErased, rank_drop_erasure_rejected⟩
  sensitivity := sensitivity rankDropArena.Law compActual compErased rank_drop_erasure_rejected
  dependence := comp_dependence

def rankDropAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_drop_noninjective) (Realization compSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.rank_drop_noninjective.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.RankLaws.rankDropFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rankDropArena⟩
  objectArena := .source ⟨rankDropArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source rankDropArena ⟨rankDropFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize compSignature (fun _ g f => comp g f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev rankSignature : Signature :=
  signature Unit (fun _ => Affine) (fun _ => ℕ)

private def rankActual : Realization rankSignature :=
  realize rankSignature (fun _ _ f => rank f) (fun e => nomatch e)

private def rankErased : Realization rankSignature :=
  realize rankSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev bijectiveArena : Arena where
  signature := rankSignature
  Law O := ∀ f : Affine, Function.Bijective (eval f) ↔ O.readout () () f = 3

private theorem rank_erasure_rejected : ¬ bijectiveArena.Law rankErased := by
  intro bad
  have hActual := (eval_bijective_iff_rank_three identity).2 (by decide +kernel)
  have h := (bad identity).1 hActual
  exact (by decide : (0 : ℕ) ≠ 3) h

private theorem rank_dependence : ObservationalDependence rankSignature rankActual := by
  intro role
  cases role
  refine ⟨(), identity, constant (0, 0, 0), ?_⟩
  change rank identity ≠ rank (constant (0, 0, 0))
  decide +kernel

def bijectiveFamily : Registration bijectiveArena (type_of% @eval_bijective_iff_rank_three) where
  actual := rankActual
  bridge := Iff.rfl
  variation := ⟨@eval_bijective_iff_rank_three, rankErased, rank_erasure_rejected⟩
  sensitivity := sensitivity bijectiveArena.Law rankActual rankErased rank_erasure_rejected
  dependence := rank_dependence

def bijectiveAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eval_bijective_iff_rank_three) (Realization rankSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.eval_bijective_iff_rank_three.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.RankLaws.bijectiveFamily
  realizationSource := none
  generated := false
  arena := .source ⟨bijectiveArena⟩
  objectArena := .source ⟨bijectiveArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source bijectiveArena ⟨bijectiveFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature (fun _ _ f => rank f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.RankLaws

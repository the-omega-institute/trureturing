import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism
import Reg.Support.SingleDependentReadout

/-! The signed second-sector bracket is the selected readout. Replacing the
negative sign by the positive sign makes the identity equivalence preserve
the resulting identical brackets, so this intervention changes the law. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism
open Omega.PaisPoisson
open LeanInformationAudit

noncomputable section
namespace Reg.D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ s => -s) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ s => s) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n m : ℕ) (hn : Odd n) (hm : Odd m) (Ω : ℝ), Ω ≠ 0 →
    ¬ ∃ e : Paper n m ≃ₐ[ℝ] Paper n m,
      PreservesBracket e
        (paperPoisson n m hn.pos hm.pos Ω (R.readout () () 1)).bracket
        (paperPoisson n m hn.pos hm.pos Ω 1).bracket

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 : Odd (1 : ℕ) := by decide
  apply h 1 1 h1 h1 1 (by norm_num)
  refine ⟨AlgEquiv.refl, ?_⟩
  intro f g
  rfl

def family : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    change ObservationalDependence signature actual
    intro i
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize]

def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@result) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism.signed_second_sector
  realizationName := `Reg.D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => -s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "body",
        "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

namespace RotationKernel

private abbrev Parameters := Σ n : ℕ, Σ m : ℕ, SkewBiderivation (A n m)

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters
    (fun p => A p.1 p.2.1) (fun p => A p.1 p.2.1)

def actual : Realization signature :=
  realize signature (fun _ p a => p.2.2.ham u a) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} {b : SkewBiderivation (A n m)} {Ω : ℝ}
    (hΩ : Ω ≠ 0) (huv : b.ham u v = 0) (hux : b.ham u x = Ω • y)
    (huy : b.ham u y = -(Ω • x)) {a : A n m} (ha : R.readout () ⟨n, m, b⟩ a = 0),
    ∃ p : UV, a = inclV p

private def bracket : SkewBiderivation (A 1 1) :=
  conjugate (paperEquiv 1 1) (quotientBracket 1 1 (by decide) (by decide) 1 1)

private theorem table : GeneratorTable (n := 1) (m := 1) bracket u v x y 1 1 := by
  simpa only [bracket, paperEquiv_qu, paperEquiv_qv, paperEquiv_qx, paperEquiv_qy] using
    generatorTable_conjugate (S := Paper 1 1) (T := A 1 1)
      (quotientBracket_table 1 1 (by decide) (by decide) 1 1)
      (paperEquiv 1 1)

private theorem y_im : (y : A 1 1).im = 1 := rfl

private theorem y_ne_zero : (y : A 1 1) ≠ 0 := by
  intro h
  have him := congrArg (fun z : A 1 1 => z.im) h
  rw [y_im, QuadraticAlgebra.im_zero] at him
  exact one_ne_zero him

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨p, hp⟩ := h (n := 1) (m := 1) (b := bracket) (Ω := 1)
    one_ne_zero table.uv table.ux table.uy (a := y) rfl
  have him := congrArg (fun z : A 1 1 => z.im) hp
  change (y : A 1 1).im = 0 at him
  rw [y_im] at him
  exact one_ne_zero him

def family : Registration arena (type_of% (@rotation_kernel)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rotation_kernel, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    change ObservationalDependence signature actual
    intro i
    refine ⟨⟨1, 1, bracket⟩, x, (0 : A 1 1), ?_⟩
    change bracket.ham u x ≠ bracket.ham u 0
    rw [table.ux, one_smul, map_zero]
    exact y_ne_zero

def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@rotation_kernel) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism.RotationKernel.kernel_test
  realizationName := `Reg.D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism.RotationKernel.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p a => p.2.2.ham u a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end RotationKernel

namespace DerivationVanish

private abbrev Parameters := Σ n : ℕ, Σ m : ℕ, Derivation ℝ (A n m) (A n m)

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters
    (fun p => A p.1 p.2.1) (fun p => A p.1 p.2.1)

def actual : Realization signature :=
  realize signature (fun _ p a => p.2.2 a) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} (D : Derivation ℝ (A n m) (A n m))
    (hu : D u = 0) (hv : D v = 0) (hx : D x = 0) (hy : D y = 0) (a : A n m),
    R.readout () ⟨n, m, D⟩ a = 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact one_ne_zero (h (n := 1) (m := 1) 0 rfl rfl rfl rfl 0)

def family : Registration arena (type_of% (@deriv_vanish)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@deriv_vanish, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    change ObservationalDependence signature actual
    intro i
    refine ⟨⟨1, 1, RotationKernel.bracket.ham u⟩, x, (0 : A 1 1), ?_⟩
    change RotationKernel.bracket.ham u x ≠ RotationKernel.bracket.ham u 0
    rw [RotationKernel.table.ux, one_smul, map_zero]
    exact RotationKernel.y_ne_zero

def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@deriv_vanish) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism.DerivationVanish.derivation_value
  realizationName := `Reg.D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism.DerivationVanish.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p a => p.2.2 a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end DerivationVanish


universe u₁ u₂

private def zeroBracket (S : Type*) [CommRing S] [Algebra ℝ S] : SkewBiderivation S where
  ham _ := 0
  skew _ _ := by simp

private def liftEquiv : ULift.{u₁} ℝ ≃ₐ[ℝ] ULift.{u₂} ℝ :=
  (ULift.algEquiv (R := ℝ)).trans (ULift.algEquiv (R := ℝ)).symm

private def unitValue (S : Type*) [CommRing S] : S := 1

namespace ConjugateApply

private abbrev Parameters.{u_1, u_2} :=
  Σ S : Type u_1, Σ T : Type u_2, Σ cS : CommRing S, Σ cT : CommRing T,
    Σ aS : @Algebra ℝ S _ cS.toSemiring, Σ aT : @Algebra ℝ T _ cT.toSemiring,
      @AlgEquiv ℝ S T _ cS.toSemiring cT.toSemiring aS aT

abbrev signature.{u_1, u_2} : Signature :=
  { Params := Parameters.{u_1, u_2}
    State := fun p => p.1
    Role := Unit
    finiteRole := inferInstance
    nonemptyRole := inferInstance
    Output := fun _ p => p.2.1
    Anchor := Empty
    finiteAnchor := inferInstance }

private def applyEquiv {S T : Type*} [CommRing S] [CommRing T] [Algebra ℝ S] [Algebra ℝ T]
    (e : S ≃ₐ[ℝ] T) (a : S) : T := e a

private def observe (p : Parameters) (a : p.1) : p.2.1 :=
  @applyEquiv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 a

def actual.{u_1, u_2} : Realization signature.{u_1, u_2} :=
  realize signature (fun _ => observe) (fun e => nomatch e)

private def rejected.{u_1, u_2} : Realization signature.{u_1, u_2} :=
  realize signature (fun _ p _ => @unitValue p.2.1 p.2.2.2.1) (fun e => nomatch e)

def arena.{u_1, u_2} : Arena where
  signature := signature.{u_1, u_2}
  Law R := ∀ {S : Type u_1} {T : Type u_2} [cS : CommRing S] [cT : CommRing T]
    [aS : Algebra ℝ S] [aT : Algebra ℝ T] (e : S ≃ₐ[ℝ] T)
    (b : SkewBiderivation S) (f g : S),
    (conjugate e b).ham (e f) (e g) = R.readout () ⟨S, T, cS, cT, aS, aT, e⟩ (b.ham f g)

private theorem rejected_law : ¬ arena.{u₁, u₂}.Law rejected := by
  intro h
  have hh := h liftEquiv.{u₁, u₂} (zeroBracket _) 0 0
  change liftEquiv.{u₁, u₂} 0 = 1 at hh
  exact zero_ne_one (by simpa only [map_zero] using hh)

def family.{u_1, u_2} : Registration arena (type_of% (@conjugate_apply.{u_1, u_2})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@conjugate_apply, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim (α := Unit) j i)).elim,
        rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    change ObservationalDependence signature actual
    intro i
    refine ⟨⟨ULift.{u_1} ℝ, ULift.{u_2} ℝ, inferInstance, inferInstance, inferInstance,
      inferInstance, liftEquiv⟩, (0 : ULift.{u_1} ℝ), (1 : ULift.{u_1} ℝ), ?_⟩
    exact fun h => zero_ne_one (liftEquiv.{u_1, u_2}.injective h)

def registration.{u_1, u_2} :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@conjugate_apply.{u_1, u_2}) (Realization signature.{u_1, u_2}) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism.ConjugateApply.equivalence_value
  realizationName := `Reg.D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism.ConjugateApply.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u_1, u_2}⟩
  objectArena := .source ⟨arena.{u_1, u_2}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u_1, u_2} ⟨family.{u_1, u_2}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism
    definition := none
    coordinates := #[0, 1, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end ConjugateApply

namespace DerivationPolynomial

open Polynomial

private abbrev Parameters.{u_1, u_2} :=
  Σ R : Type u_1, Σ S : Type u_2, Σ cR : CommRing R, Σ cS : CommRing S,
    Σ aR : @Algebra ℝ R _ cR.toSemiring, Σ aS : @Algebra ℝ S _ cS.toSemiring,
      letI := cR
      letI := cS
      letI := aR
      letI := aS
      Σ _ : R[X] →ₐ[ℝ] S, R[X]

abbrev signature.{u_1, u_2} : Signature :=
  { Params := Parameters.{u_1, u_2}
    State := fun p => p.2.1
    Role := Unit
    finiteRole := inferInstance
    nonemptyRole := inferInstance
    Output := fun _ p => p.2.1
    Anchor := Empty
    finiteAnchor := inferInstance }

private def chainProduct {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (F : R[X] →ₐ[ℝ] S) (q : R[X]) (a : S) : S := F (derivative q) * a

private def observe (p : Parameters) (a : p.2.1) : p.2.1 :=
  @chainProduct p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
    p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 a

def actual.{u_1, u_2} : Realization signature.{u_1, u_2} :=
  realize signature (fun _ => observe) (fun e => nomatch e)

private def rejected.{u_1, u_2} : Realization signature.{u_1, u_2} :=
  realize signature (fun _ p _ => @unitValue p.2.1 p.2.2.2.1) (fun e => nomatch e)

def arena.{u_1, u_2} : Arena where
  signature := signature.{u_1, u_2}
  Law R' := ∀ {R : Type u_1} {S : Type u_2} [cR : CommRing R] [cS : CommRing S]
    [aR : Algebra ℝ R] [aS : Algebra ℝ S]
    (F : R[X] →ₐ[ℝ] S) (D : Derivation ℝ S S) (hC : ∀ r, D (F (C r)) = 0) (p : R[X]),
    D (F p) = R'.readout () ⟨R, S, cR, cS, aR, aS, F, p⟩ (D (F X))

private def evaluation : (ULift.{u₁} ℝ)[X] →ₐ[ℝ] (ULift.{u₂} ℝ) :=
  aevalTower liftEquiv.toAlgHom 0

private theorem rejected_law : ¬ arena.{u₁, u₂}.Law rejected := by
  intro h
  have hh := h evaluation 0 (fun _ => rfl) X
  exact zero_ne_one (show (0 : ULift.{u₂} ℝ) = 1 from hh)

def family.{u_1, u_2} : Registration arena (type_of% (@deriv_poly.{u_1, u_2})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@deriv_poly, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim (α := Unit) j i)).elim,
        rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    change ObservationalDependence signature actual
    intro i
    refine ⟨⟨ULift.{u_1} ℝ, ULift.{u_2} ℝ, inferInstance, inferInstance, inferInstance,
      inferInstance, evaluation, X⟩, (0 : ULift.{u_2} ℝ), (1 : ULift.{u_2} ℝ), ?_⟩
    change evaluation (derivative X) * 0 ≠ evaluation (derivative X) * 1
    rw [derivative_X, map_one, mul_zero, mul_one]
    exact zero_ne_one

def registration.{u_1, u_2} :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@deriv_poly.{u_1, u_2}) (Realization signature.{u_1, u_2}) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism.DerivationPolynomial.chain_rule_product
  realizationName := `Reg.D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism.DerivationPolynomial.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u_1, u_2}⟩
  objectArena := .source ⟨arena.{u_1, u_2}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u_1, u_2} ⟨family.{u_1, u_2}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism
    definition := none
    coordinates := #[0, 1, 6, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end DerivationPolynomial

end Reg.D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism

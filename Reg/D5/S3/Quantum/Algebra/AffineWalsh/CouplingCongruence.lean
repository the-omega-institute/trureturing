import D5.S3.Quantum.Algebra.AffineWalsh.CouplingCongruence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Submonoid.Membership

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.CouplingCongruence

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.checkUnivs false

universe u v

private abbrev space (I : Type u) (K : Type v) := Function.End (I → K)

private abbrev rawSignature : Signature where
  Params := Σ _ : Type u, Type v
  State p := Submonoid (space p.1 p.2)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := space p.1 p.2 → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization rawSignature.{u,v} :=
  realize rawSignature (fun _ _ M f => f ∈ M) (fun e => nomatch e)

private def erased : Realization rawSignature.{u,v} :=
  realize rawSignature (fun _ _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := rawSignature.{u,v}
  Law R := ∀ {ι : Type u} {K : Type v} [Field K] [Fintype K], Fintype.card K = 4 →
    ∀ (S : Submonoid (space ι K)) [Fintype S],
      (∀ a b : ι → K, R.readout () ⟨ι,K⟩ S (fun x i => a i * x i + b i)) →
      Fintype.card S ≡ 1 [MOD 3]

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private abbrev K := ULift.{v} (GaloisField 2 2)
private abbrev X := ULift.{u} Unit → K.{v}

private def translate : Function.End X.{u,v} := fun x i => x i + 1

private theorem translate_sq : (translate.{u,v} : Function.End X.{u,v}) * translate = 1 := by
  funext x i
  change x i + 1 + 1 = x i
  have h : (1 : K.{v}) + 1 = 0 := by
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using (CharP.cast_eq_zero (R := K.{v}) 2)
  rw [add_assoc, h, add_zero]

private theorem translate_ne : (translate.{u,v} : Function.End X.{u,v}) ≠ 1 := by
  intro h
  have bad := congrFun (congrFun h (fun _ => 0)) (ULift.up ())
  change (0 : K.{v}) + 1 = 0 at bad
  simp at bad

private def twoSubmonoid : Submonoid (Function.End X.{u,v}) where
  carrier := {f | f = 1 ∨ f = translate}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl translate_sq

private noncomputable def twoEquiv : Bool ≃ twoSubmonoid.{u,v} where
  toFun
    | false => ⟨1, Or.inl rfl⟩
    | true => ⟨translate, Or.inr rfl⟩
  invFun f := by
    classical
    exact if f.val = 1 then false else true
  left_inv b := by
    classical
    cases b <;> simp [translate_ne]
  right_inv f := by
    classical
    rcases f with ⟨f, hf⟩
    rcases hf with rfl | rfl
    · apply Subtype.ext
      simp
    · apply Subtype.ext
      simp [translate_ne]


private theorem erased_fails : ¬ arena.{u,v}.Law erased := by
  intro bad
  let _ : Fintype K.{v} := Fintype.ofFinite _
  have hField : Fintype.card K.{v} = 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr Equiv.ulift]
    exact GaloisField.card 2 2 (by decide)
  let _ : Fintype twoSubmonoid.{u,v} := Fintype.ofEquiv Bool twoEquiv
  have hCount : Fintype.card twoSubmonoid.{u,v} = 2 :=
    (Fintype.card_congr twoEquiv.symm).trans (by decide)
  have impossible := bad hField twoSubmonoid (fun _ _ => True.intro)
  rw [hCount] at impossible
  exact (by decide : ¬ ((2 : Nat) ≡ 1 [MOD 3])) impossible

private theorem actual_dependence :
    ObservationalDependence rawSignature.{u,v} actual := by
  intro role
  refine ⟨⟨ULift.{u} Unit, K.{v}⟩, ⊤, ⊥, ?_⟩
  intro h
  change (fun f : Function.End X.{u,v} => f ∈ (⊤ : Submonoid _)) =
    (fun f : Function.End X.{u,v} => f ∈ (⊥ : Submonoid _)) at h
  have hh : translate.{u,v} ∈ (⊥ : Submonoid (Function.End X.{u,v})) :=
    (congrFun h translate).mp (by trivial)
  exact translate_ne (Submonoid.mem_bot.mp hh)

def family : Registration arena.{u,v} (type_of% @card_mod_three_of_affine_supermonoid.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_mod_three_of_affine_supermonoid.{u,v}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro other hne
      exact (hne (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_mod_three_of_affine_supermonoid.{u,v}) (Realization rawSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.card_mod_three_of_affine_supermonoid.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.CouplingCongruence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨family.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rawSignature.{u,v} actual.{u,v}.readout actual.{u,v}.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.CouplingCongruence
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "domain", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.CouplingCongruence

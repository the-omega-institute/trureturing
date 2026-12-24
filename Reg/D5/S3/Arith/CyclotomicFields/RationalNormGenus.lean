import D5.S3.Arith.CyclotomicFields.RationalNormGenus
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.Rat.Defs
import Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.CubicReadouts
import Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.VariableFixtures

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.DiagonalProbe
open _root_.D5.S3.Arith.CyclotomicFields.RationalNormGenus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u

private abbrev Params := Σ F : Type u, CommRing F
private abbrev sig : Signature where
  Params := Params.{u}
  State F := F.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ F := F.1 → F.1
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ F x y => letI := F.2; x-y) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ F _ _ => letI := F.2; (0 : F.1)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {R : Type u} [CommRing R] (r c x y x' y' : R) (_hr : r+r=1),
    (∃ t, x-x'=t*c ∧ y-y'=t*c) ↔
    V.readout () ⟨R,inferInstance⟩ x y=x'-y' ∧ (∃ t, x+y-(x'+y')=t*c)
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let F := ULift.{u} ℚ
  have hr : (ULift.up (1/2 : ℚ) : F) + ULift.up (1/2 : ℚ) = 1 := by
    apply ULift.down_injective
    change (1/2:ℚ)+(1/2)=1
    norm_num
  have he := h (R := F) (ULift.up (1/2 : ℚ)) 0 1 0 1 0 hr
  have hbad := (he.mp ⟨0, by simp, by simp⟩).1
  change (0 : F)=1-0 at hbad
  have hd := congrArg ULift.down hbad
  change (0:ℚ)=1-0 at hd
  norm_num at hd
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let F := ULift.{u} ℚ
  refine ⟨⟨F,inferInstance⟩, 0, 1, ?_⟩
  intro h
  have he := congrFun h (0 : F)
  change (0:F)-0=1-0 at he
  have hd := congrArg ULift.down he
  change (0:ℚ)-0=1-0 at hd
  norm_num at hd

def family : Registration arena.{u} (type_of% @diagonal_relation_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@diagonal_relation_iff, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@diagonal_relation_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.RationalNormGenus.diagonal_relation_iff.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.DiagonalProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ F x y => letI := F.2; x-y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.RationalNormGenus
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","arg","fn","arg","fn","arg","fn"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.DiagonalProbe

namespace Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.CoinvariantKernelProbe
open _root_.D5.S3.Arith.CyclotomicFields.RationalNormGenus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev Params := Σ _ : ℕ, ℤ
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params
    (fun p => ZMod p.1) (fun p => ZMod p.1)
private def actual : Realization sig :=
  realize sig (fun _ p z => (p.2 : ZMod p.1)*z) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (m : ℕ) (a : ℤ) (hm : Int.gcd a m ∣ m),
    Function.Surjective (ZMod.castHom hm (ZMod (Int.gcd a m))) ∧
    (∀ z : ZMod m, ZMod.castHom hm (ZMod (Int.gcd a m)) z = 0 ↔ ∃ q : ZMod m, z = V.readout () ⟨m,a⟩ q)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hm : Int.gcd (2:ℤ) (4:ℕ) ∣ 4 := by decide
  have he := (h 4 2 hm).2 (2 : ZMod 4)
  have hh : ZMod.castHom hm (ZMod (Int.gcd (2:ℤ) (4:ℕ))) (2 : ZMod 4) = 0 := by
    exact (rank_two_coinvariant_kernel 4 2 hm).2 2 |>.mpr ⟨1, by decide⟩
  obtain ⟨q,hq⟩ := he.mp hh
  change (2 : ZMod 4) = 0 at hq
  exact (by decide : (2:ZMod 4) ≠ 0) hq
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨⟨4,2⟩,0,1,?_⟩
  intro h
  change (2 : ZMod 4)*0=2*1 at h
  exact (by decide : (2 : ZMod 4)*0 ≠ 2*1) h

def family : Registration arena (type_of% @rank_two_coinvariant_kernel) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rank_two_coinvariant_kernel, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_two_coinvariant_kernel) (Realization sig) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.RationalNormGenus.rank_two_coinvariant_kernel.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.CoinvariantKernelProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p z => (p.2 : ZMod p.1)*z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.RationalNormGenus
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","arg","body","arg","arg","body","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.CoinvariantKernelProbe
namespace Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.PairedHalfProbe
open _root_.D5.S3.Arith.CyclotomicFields.RationalNormGenus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u
private abbrev Params := Σ F : Type u, CommRing F
private abbrev sig : Signature where
  Params := Params.{u}
  State F := F.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ F := F.1 → F.1
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ F r d => letI := F.2; r*d) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ F _ _ => letI := F.2; (0 : F.1)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {R : Type u} [CommRing R] (r a b d : R)
    (_hr : r+r=1) (_ha : a-b=0) (_hs : a+b=d),
    a=V.readout () ⟨R,inferInstance⟩ r d ∧ b=r*d
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let F := ULift.{u} ℚ
  have hr : (ULift.up (1/2 : ℚ) : F) + ULift.up (1/2 : ℚ) = 1 := by
    apply ULift.down_injective
    change (1/2:ℚ)+(1/2)=1
    norm_num
  have he := (h (R := F) (ULift.up (1/2 : ℚ)) 1 1 2 hr (by simp) (by apply ULift.down_injective; change (1:ℚ)+1=2; norm_num)).1
  change (1:F)=0 at he
  exact (by decide : (1:ℚ)≠0) (congrArg ULift.down he)
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let F := ULift.{u} ℚ
  refine ⟨⟨F,inferInstance⟩, 0, 1, ?_⟩
  intro h
  have he := congrFun h (1 : F)
  change (0:F)*1=1*1 at he
  have hd := congrArg ULift.down he
  change (0:ℚ)*1=1*1 at hd
  norm_num at hd
def family : Registration arena.{u} (type_of% @paired_uniformizer_half.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@paired_uniformizer_half, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@paired_uniformizer_half.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.RationalNormGenus.paired_uniformizer_half.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.PairedHalfProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ F r d => letI := F.2; r*d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.RationalNormGenus
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","fn","arg","arg","fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.PairedHalfProbe

namespace Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.InvariantCayleyProbe
open _root_.D5.S3.Arith.CyclotomicFields.RationalNormGenus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u v
private abbrev Params := Σ M : Type u, Σ G : AddCommGroup M, letI := G; M →+ M
private abbrev sig : Signature where
  Params := Params.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ p y => letI := p.2.1; p.2.2 y) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ y => y) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {M : Type u} [AddCommGroup M] {C : Type v} [AddCommGroup C]
    (rot u : M →+ M) (χ : M →+ C)
    (_hχ : ∀ x, χ (rot x) = χ x)
    (_hden : Function.Surjective fun x => rot x+x)
    (_hu : ∀ x, u (rot x+x)=rot x-x)
    (y : M), χ (V.readout () ⟨M,inferInstance,u⟩ y)=0
private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  let M := ULift.{u} ℚ
  let C := ULift.{v} ℚ
  let χ : M →+ C := {
    toFun := fun x => ULift.up x.down
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  have hden : Function.Surjective (fun x : M => AddMonoidHom.id M x+x) := by
    intro y
    refine ⟨ULift.up (y.down/2),?_⟩
    apply ULift.down_injective
    change y.down/2+y.down/2=y.down
    ring
  have he := h (M := M) (C := C) (AddMonoidHom.id M) 0 χ
    (by simp) hden (by simp) 1
  change (1:C)=0 at he
  exact (by decide : (1:ℚ)≠0) (congrArg ULift.down he)
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let M := ULift.{u} ℚ
  refine ⟨⟨M,inferInstance,AddMonoidHom.id M⟩, 0, 1, ?_⟩
  intro h
  change (0:M)=1 at h
  exact (by decide : (0:ℚ)≠1) (congrArg ULift.down h)
def family : Registration arena.{u,v} (type_of% @invariant_character_kills_cayley.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@invariant_character_kills_cayley, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@invariant_character_kills_cayley.{u,v}) (Realization sig.{u}) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.RationalNormGenus.invariant_character_kills_cayley.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.InvariantCayleyProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p y => letI := p.2.1; p.2.2 y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.RationalNormGenus
    definition := none
    coordinates := #[0,5]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","fn","arg","arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.InvariantCayleyProbe

namespace Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.FullCoefficientControl
open _root_.D5.S3.Arith.CyclotomicFields.RationalNormGenus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u

private abbrev Params := Σ F : Type u, AddCommGroup F
private abbrev sig : Signature where
  Params := Params.{u}
  State _ := ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ F := F.1 → F.1
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ F a z => letI := F.2; a • z) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ F _ _ => letI := F.2; (0 : F.1)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {M : Type u} [AddCommGroup M] (m : ℕ) (a : ℤ) (z : M)
    (rot u : M →+ M) (χ : M →+ ZMod m)
    (_hχ : ∀ x, χ (rot x) = χ x)
    (_hden : Function.Surjective fun x => rot x+x)
    (_hu : ∀ x, u (rot x+x)=rot x-x)
    (_hz : χ z=1) (_hrel : u (u z)=V.readout () ⟨M,inferInstance⟩ a z),
    (m:ℤ) ∣ a
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let F := ULift.{u} (ZMod 3)
  let χ : F →+ ZMod 3 := { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let rot : F →+ F := AddMonoidHom.id F
  let u : F →+ F := 0
  have hden : Function.Surjective fun x : F => rot x+x := by
    intro y
    refine ⟨⟨2*y.down⟩, ?_⟩
    apply ULift.down_injective
    change 2*y.down + 2*y.down = y.down
    rw [← add_mul]
    have h2 : (2+2 : ZMod 3) = 1 := by decide
    rw [h2,one_mul]
  have hu : ∀ x : F, u (rot x+x)=rot x-x := by intro x; simp [u,rot]
  have hz : χ (1:F)=1 := rfl
  have he := h (M := F) 3 1 (1:F) rot u χ (by intro x; rfl) hden hu hz (by simp [u,rejected,realize])
  norm_num at he
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let F := ULift.{u} ℤ
  refine ⟨⟨F,inferInstance⟩, (0:ℤ), 1, ?_⟩
  intro h
  have he := congrFun h (1:F)
  change (0 : ℤ) • (1:F) = (1:ℤ) • (1:F) at he
  simp at he

def family : Registration arena.{u} (type_of% @full_coefficient_divisible.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@full_coefficient_divisible, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@full_coefficient_divisible.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.RationalNormGenus.full_coefficient_divisible.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.FullCoefficientControl.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ F a z => letI := F.2; a • z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.RationalNormGenus
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","domain","arg","fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.FullCoefficientControl
namespace Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.LowerCoefficientControl
open _root_.D5.S3.Arith.CyclotomicFields.RationalNormGenus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u

private abbrev Params := Σ F : Type u, AddCommGroup F
private abbrev sig : Signature where
  Params := Params.{u}
  State _ := ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ F := F.1 → F.1
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ F a z => letI := F.2; a • z) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ F _ _ => letI := F.2; (0 : F.1)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {M : Type u} [AddCommGroup M] (p v : ℕ) (_hp : p≠0) (a : ℤ) (z : M)
    (rot u : M →+ M) (χ : M →+ ZMod (p^(v+1)))
    (_hχ : ∀ x, χ (rot x)=χ x)
    (_hden : Function.Surjective fun x => rot x+x)
    (_hu : ∀ x, u (rot x+x)=rot x-x)
    (_hz : χ z=1) (_hrel : (p:ℤ) • u (u z)=V.readout () ⟨M,inferInstance⟩ a ((p:ℤ) • z)),
    (p:ℤ)^v ∣ a
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let F := ULift.{u} (ZMod 9)
  let χ : F →+ ZMod 9 := { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let rot : F →+ F := AddMonoidHom.id F
  let u : F →+ F := 0
  have hden : Function.Surjective fun x : F => rot x+x := by
    intro y
    refine ⟨⟨5*y.down⟩, ?_⟩
    apply ULift.down_injective
    change 5*y.down + 5*y.down = y.down
    rw [← add_mul]
    have h2 : (5+5 : ZMod 9) = 1 := by decide
    rw [h2,one_mul]
  have hu : ∀ x : F, u (rot x+x)=rot x-x := by intro x; simp [u,rot]
  have hz : χ (1:F)=1 := rfl
  have he := h (M := F) 3 1 (by decide) 1 (1:F) rot u χ (by intro x; rfl) hden hu hz (by simp [u,rejected,realize])
  norm_num at he
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let F := ULift.{u} ℤ
  refine ⟨⟨F,inferInstance⟩, (0:ℤ), 1, ?_⟩
  intro h
  have he := congrFun h (1:F)
  change (0 : ℤ) • (1:F) = (1:ℤ) • (1:F) at he
  simp at he

def family : Registration arena.{u} (type_of% @lower_coefficient_divisible.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lower_coefficient_divisible, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@lower_coefficient_divisible.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.RationalNormGenus.lower_coefficient_divisible.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.LowerCoefficientControl.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ F a z => letI := F.2; a • z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.RationalNormGenus
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","body","domain","arg","fn"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.LowerCoefficientControl
namespace Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.MateGapControl
open _root_.D5.S3.Arith.CyclotomicFields.RationalNormGenus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u

private abbrev Params := Σ F : Type u, AddCommGroup F
private abbrev sig : Signature where
  Params := Params.{u}
  State F := F.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ F := F.1
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ F x => letI := F.2; (2:ℕ) • x) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ F _ => letI := F.2; (0:F.1)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {M : Type u} [AddCommGroup M] (m : ℕ) (χ : M →+ ZMod m)
    (anchor mate : M) (v : ZMod m) (_ha : χ anchor=v) (_hb : χ mate=2*v),
    χ (mate-V.readout () ⟨M,inferInstance⟩ anchor)=0
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let F := ULift.{u} (ZMod 3)
  let χ : F →+ ZMod 3 := { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have he := h (M := F) 3 χ 1 2 1 rfl (by decide)
  change (2:ZMod 3)-0=0 at he
  exact (by decide : (2:ZMod 3)-0≠0) he
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let F := ULift.{u} ℤ
  refine ⟨⟨F,inferInstance⟩, (0:F), 1, ?_⟩
  intro h
  change (2:ℕ) • (0:F) = (2:ℕ) • (1:F) at h
  have he := congrArg ULift.down h
  change (2:ℕ) • (0:ℤ) = (2:ℕ) • (1:ℤ) at he
  norm_num at he

def family : Registration arena.{u} (type_of% @equal_norm_mate_gap.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@equal_norm_mate_gap, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equal_norm_mate_gap.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.RationalNormGenus.equal_norm_mate_gap.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.MateGapControl.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ F x => letI := F.2; (2:ℕ) • x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.RationalNormGenus
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","fn","arg","arg","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.MateGapControl


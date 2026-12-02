import D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportProbe
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
/-! Exact-order readout for the complete static-support prefix. -/
noncomputable section
open _root_.D5.S3.Arith.PrimitiveRoot.SmallPrimes
open _root_.D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportProbe
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
namespace Reg.D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportProbe
abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)
def actual : Realization signature :=
  realize signature (fun _ _ p => p - 1) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 1, 2, by norm_num [actual, realize]⟩
private def testRows : Nat → RawRow := fun _ => .p 2 [2]
private theorem test_checked (n : Nat) (hn : 3 ≤ n) (_ho : n % 2 = 1) (hu : n < 4) :
    rowOK (fun _ => false) n (testRows n) = true := by
  have : n = 3 := by omega
  subst n
  decide +kernel
abbrev arena : Arena where
  signature := signature
  Law R := ∀ (support : Nat → Bool) (upper : Nat) (rows : Nat → RawRow),
    (∀ n, 3 ≤ n → n % 2 = 1 → n < upper → rowOK support n (rows n) = true) →
    ∀ {n : Nat}, 3 ≤ n → n < upper → n.Prime →
      ∃ q : Nat, q.Prime ∧ q < n ∧ orderOf (q : ZMod n) = R.readout () () n
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨q,hq,hlt,ho⟩ := h (fun _ => false) 4 testRows test_checked
    (n := 3) (by decide) (by decide) (by decide)
  have he : q = 2 := by have := hq.two_le; omega
  subst q
  have hz : orderOf (2 : ZMod 3) = 0 := ho
  have ht : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  omega
def family : Registration arena (type_of% @prefix_prime_root) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prefix_prime_root, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@prefix_prime_root) (Realization signature) Type Unit where
  unitName := `D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportProbe.prefix_prime_root.__information_unit
  realizationName := `Reg.D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => p - 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportProbe
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family

namespace Append

abbrev signature := Reg.Support.SingleDependentReadout.signature
  (Σ _ : Nat → Bool, Σ _ : Nat, Σ _ : Nat, Nat)
  (fun _ => List RawRow) (fun _ => Bool)
def actual : Realization signature :=
  realize signature
    (fun _ p xs => rawBlock p.1 p.2.1 (p.2.2.1 + p.2.2.2) xs)
    (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {support : Nat → Bool} {start n m : Nat} {xs ys : List RawRow},
    rawBlock support start n xs = true →
    rawBlock support (start + 2 * n) m ys = true →
      R.readout () ⟨support, start, n, m⟩ (xs ++ ys) = true
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h (support := fun _ => false) (start := 3) (n := 1) (m := 0)
    (xs := [.p 2 [2]]) (ys := []) (by decide) (by decide)
  change false = true at hh
  cases hh
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨(fun _ => false), 3, 1, 0⟩, [.p 2 [2]], [], ?_⟩
  change rawBlock (fun _ => false) 3 1 [.p 2 [2]] ≠
    rawBlock (fun _ => false) 3 1 []
  decide
def family : Registration arena (type_of% @rawBlock_append) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rawBlock_append, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@rawBlock_append) (Realization signature) Type Unit where
  unitName := `D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportProbe.rawBlock_append.__information_unit
  realizationName := `Reg.D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportProbe.Append.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p xs => rawBlock p.1 p.2.1 (p.2.2.1 + p.2.2.2) xs)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportProbe
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
end Append

end Reg.D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportProbe

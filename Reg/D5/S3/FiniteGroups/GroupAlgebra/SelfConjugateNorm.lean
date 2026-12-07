module

public import LeanInformationAuditInterface.Contract.Registration
public import D5.S3.FiniteGroups.GroupAlgebra.SelfConjugateNorm
public import Reg.Support.UniverseSingleReadout

/-!
The observation is the actual integer coefficient of a group-ring element.
The law retains the original telescope and norm and varies only the
coefficient readout in the divisibility conclusion. A constant-one
readout fails at the zero element on the trivial group.
-/

public section

open LeanInformationAudit MonoidAlgebra
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.GroupAlgebra.SelfConjugateNorm

namespace Reg.D5.S3.FiniteGroups.GroupAlgebra.SelfConjugateNorm
universe u
noncomputable section

abbrev Params := Σ Q : Type u, CommGroup Q × Q

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params
    (fun p => MonoidAlgebra ℤ p.1) (fun _ => ℤ)

def actual : Realization signature.{u} :=
  realize signature (fun _ p T => T.coeff p.2.2) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law f := ∀ {Q : Type u} [q : CommGroup Q]
    (p j : ℕ) (hp : p.Prime) (hj : 0 < j)
    (hpower : ∀ g : Q, g ^ (p ^ j) = g⁻¹) (T : MonoidAlgebra ℤ Q) (n : ℕ),
    (∀ g, (p : ℤ) ^ n ∣ (T * mapDomainRingHom ℤ invMonoidHom T).coeff g) ↔
      ∀ g, (p : ℤ) ^ ((n + 1) / 2) ∣ f.readout () ⟨Q, q, g⟩ T

set_option maxHeartbeats 6000 in
-- Refute the whole varied law in a genuine zero-support instance.
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hz := (h (Q := PUnit.{u + 1}) 2 1 (by decide) (by decide)
    (by intro g; exact Subsingleton.elim _ _) 0 1).mp (by simp)
  have hdiv : (2 : ℤ) ∣ 1 := hz PUnit.unit
  norm_num at hdiv

def family : Registration arena.{u}
    (type_of% (@norm_coeff_dvd_prime_pow_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@norm_coeff_dvd_prime_pow_iff.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro i
    refine ⟨⟨PUnit.{u + 1}, inferInstance, PUnit.unit⟩, 0, single 1 1, ?_⟩
    change (0 : MonoidAlgebra ℤ PUnit.{u + 1}).coeff PUnit.unit ≠
      (single 1 1 : MonoidAlgebra ℤ PUnit.{u + 1}).coeff PUnit.unit
    simp

noncomputable def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@norm_coeff_dvd_prime_pow_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.FiniteGroups.GroupAlgebra.SelfConjugateNorm.norm_coeff_dvd_prime_pow_iff.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.GroupAlgebra.SelfConjugateNorm.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.GroupAlgebra.SelfConjugateNorm
    definition := none
    coordinates := #[0, 1, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.FiniteGroups.GroupAlgebra.SelfConjugateNorm

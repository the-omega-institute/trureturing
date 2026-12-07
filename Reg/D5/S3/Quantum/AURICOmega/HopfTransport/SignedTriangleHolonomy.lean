import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.SignedTriangleHolonomy

/-! Source-bound audit of the ambient loop in the oriented triangle specification. -/

open scoped Quaternion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.SignedTriangleHolonomy

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.SignedTriangleHolonomy


abbrev Params := Σ _ : ℍ[ℝ], Σ _ : ℍ[ℝ], ℍ[ℝ]

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Params (fun _ => ℍ[ℝ]) (fun _ => ℍ[ℝ])

def actual : Realization signature :=
  realize signature (fun _ p q => holonomy p.1 p.2.1 p.2.2 q) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (a b c : ℍ[ℝ])
    (_ : Quaternion.normSq a = 1) (_ : Quaternion.normSq b = 1) (_ : Quaternion.normSq c = 1)
    (_ : -1 < gramDot a b) (_ : -1 < gramDot b c) (_ : -1 < gramDot a c),
    let b' := star a*b
    let c' := star a*c
    let x := gramDot a b
    let y := gramDot b c
    let z := gramDot a c
    let d := 1+x+y+z
    let Δ := 1+2*x*y*z-x^2-y^2-z^2
    let v := imagCross b' c'
    let w := (d : ℍ[ℝ]) + v
    let N := d^2+Δ
    N = 2*(1+x)*(1+y)*(1+z) ∧ 0 < N ∧ Quaternion.normSq v = Δ ∧
    (∀ q : ℍ[ℝ], r.readout () ⟨a, b, c⟩ q = a * (N⁻¹ • (w * (star a*q) * star w))) ∧
    (∀ q : ℍ[ℝ], q.re = 0 → gramDot v q = 0 →
      holonomy a b c (a*q) = a * (((d^2-Δ)/N) • q + ((2*d)/N) • imagCross v q)) ∧
    (∀ q : ℍ[ℝ], holonomy a c b (holonomy a b c q) = q) ∧
    (d = 0 → ∀ q : ℍ[ℝ], q.re = 0 → gramDot v q = 0 → holonomy a b c (a*q) = a*(-q)) ∧
    (Δ = 0 → ∀ q : ℍ[ℝ], holonomy a b c q = q) ∧
    (d ≠ 0 → ∀ E : ℝ, Real.cos E = (d^2-Δ)/N → Real.tan (E/2)^2 = Δ/d^2)

private theorem non_antipodal_identity : -1 < gramDot (1 : ℍ[ℝ]) 1 := by
  norm_num [gramDot]

private theorem at_identity (q : ℍ[ℝ]) : holonomy 1 1 1 q = q := by
  have h := signed_transport_spec 1 1 1 (map_one _) (map_one _) (map_one _)
    non_antipodal_identity non_antipodal_identity non_antipodal_identity
  exact h.2.2.2.2.2.2.2.1 (by norm_num [gramDot]) q

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := (h 1 1 1 (map_one _) (map_one _) (map_one _) non_antipodal_identity
    non_antipodal_identity non_antipodal_identity).2.2.2.1 1
  have ht := (signed_transport_spec 1 1 1 (map_one _) (map_one _) (map_one _)
    non_antipodal_identity non_antipodal_identity non_antipodal_identity).2.2.2.1 1
  exact (zero_ne_one : (0 : ℍ[ℝ]) ≠ 1) (by simpa [rejected, realize, at_identity] using hh.trans ht.symm)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1, 1, 1⟩, 0, 1, ?_⟩
  change holonomy 1 1 1 0 ≠ holonomy 1 1 1 1
  rw [at_identity, at_identity]
  exact zero_ne_one

def source : Registration arena (type_of% @signed_transport_spec) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_transport_spec, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_transport_spec) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.SignedTriangleHolonomy.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.SignedTriangleHolonomy.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p q => holonomy p.1 p.2.1 p.2.2 q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.SignedTriangleHolonomy
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 19
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.SignedTriangleHolonomy

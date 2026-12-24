import D5.S3.Quantum.Algebra.ZeitlinSixJ.GridNormalization
import Reg.D5.S3.Quantum.Algebra.ZeitlinSixJ.Expansion

namespace Reg.D5.S3.Quantum.Algebra.ZeitlinSixJ.GridNormalization

open Finset LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.ZeitlinSixJ.Racah
open _root_.D5.S3.Quantum.Algebra.ZeitlinSixJ.GridNormalization
open Reg.D5.S3.Quantum.Algebra.ZeitlinSixJ.Expansion
  (signature actual zeroReadout actual_dependence)

/-- Observe the rank-n factor of the weighted pairing at each grid point. -/
abbrev arena : Arena where
  signature := signature
  Law R := ∀ (k n m : ℕ), n < k → m < k →
    ∑ i ∈ range k, (2*(i : ℚ)+1)*R.readout () ⟨k, n⟩ i*racahPolynomial k m i =
      if n = m then (k : ℚ)^2 / (2*(n : ℚ)+1) else 0

private theorem zero_fails : ¬ arena.Law zeroReadout := by
  intro h
  have h0 := h 1 0 0 (by decide) (by decide)
  norm_num [zeroReadout, realize, racahPolynomial, sum_range_succ] at h0

def family : Registration arena (type_of% (@racah_grid_orthogonality)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨racah_grid_orthogonality, zeroReadout, zero_fails⟩
  sensitivity := ⟨fun i => ⟨zeroReadout, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, zero_fails⟩, fun e => nomatch e⟩
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@racah_grid_orthogonality) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.ZeitlinSixJ.GridNormalization.racah_grid_orthogonality.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.ZeitlinSixJ.GridNormalization.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => racahPolynomial p.1 p.2 i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.ZeitlinSixJ.GridNormalization
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Algebra.ZeitlinSixJ.GridNormalization

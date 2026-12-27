import D5.S3.Arith.Lattices.PadicTree.HurwitzSplitting
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of traces, of contents and of the exceptional prime two. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Lattices.PadicTree.HurwitzSplitting

open scoped Quaternion
open Quaternion (normSq)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S0.Computability.SinglePrimeQuaternion.Machine
open _root_.D5.S3.Arith.Lattices.PadicTree.LatticeTree
open _root_.D5.S3.Arith.Lattices.PadicTree.HurwitzSplitting

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- There is an integral splitting at the prime `3`. -/
theorem exists_splitting :
    ∃ φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[3], IsIntegralSplitting φ :=
  exists_integralSplitting.2.2.2 (by norm_num)

/-- The quaternion `3`. -/
def three : ℍ[ℚ] := ⟨3, 0, 0, 0⟩

theorem three_ne_zero' : three ≠ 0 := fun h => by
  simpa [three] using congrArg QuaternionAlgebra.re h

theorem three_mem : three ∈ hurwitzAway 3 := by
  have h : three ∈ hurwitz := Or.inl ⟨3, 0, 0, 0, by ext <;> simp [three]⟩
  exact ⟨0, by simpa using h⟩

private theorem inv_smul_three : ((3 : ℕ) : ℚ) ^ (-1 : ℤ) • three ∈ hurwitz := by
  convert hurwitz.one_mem using 1
  ext <;> simp [three]

/-- The quaternion `3` has a larger content at `3` than the quaternion `1`. -/
theorem content_one_ne_three : content 3 1 ≠ content 3 three := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_splitting
  have h1 := ((isLeast_content hφ three_mem three_ne_zero').1 1).1 inv_smul_three
  rw [← h] at h1
  have h2 := ((isLeast_content hφ (hurwitzAway 3).one_mem one_ne_zero).1 1).2 h1
  obtain ⟨n, hn⟩ := (hurwitz_integral h2).2.1
  have h3 : (1 : ℚ) = 9 * n := by
    rw [← hn, Quaternion.normSq_smul, map_one]
    norm_num
  have h4 : (1 : ℕ) = 9 * n := by exact_mod_cast h3
  omega

namespace TraceDet

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Unit) (fun _ => ℍ[ℚ]) (fun _ => ℚ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ x => 2 * x.re) (fun e => nomatch e)

/-- Every doubled real part is replaced by one. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p : ℕ} [Fact p.Prime] (φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p]) (x : ℍ[ℚ]),
    (φ x).trace = ((F.readout () () x : ℚ) : ℚ_[p]) ∧ (φ x).det = ((normSq x : ℚ) : ℚ_[p])

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨φ, -⟩ := exists_splitting
  have h : (φ 0).trace = ((1 : ℚ) : ℚ_[3]) := (law φ 0).1
  rw [map_zero, Matrix.trace_zero] at h
  norm_num at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change 2 * (0 : ℍ[ℚ]).re ≠ 2 * (1 : ℍ[ℚ]).re
  simp

noncomputable def source : Registration arena (type_of% @trace_det) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@trace_det, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@trace_det)
    (Realization signature) Unit Unit where
  unitName := .str ``trace_det "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ x => 2 * x.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.PadicTree.HurwitzSplitting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TraceDet

namespace IsLeastContent

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (ℕ) (fun _ => ℍ[ℚ]) (fun _ => ℤ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ p x => content p x) (fun e => nomatch e)

/-- Every content is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p : ℕ} [Fact p.Prime] {φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p]}
      (_ : IsIntegralSplitting φ) {x : ℍ[ℚ]} (_ : x ∈ hurwitzAway p) (_ : x ≠ 0),
    (∀ c : ℤ, (p : ℚ) ^ (-c) • x ∈ hurwitz ↔ c ≤ F.readout () p x) ∧
      IsLeast {v : ℤ | ∃ i j, φ x i j ≠ 0 ∧ (φ x i j).valuation = v} (content p x)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨φ, hφ⟩ := exists_splitting
  have h := ((law hφ three_mem three_ne_zero').1 1).1 inv_smul_three
  exact absurd h (by simp [rejected, realize])

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨3, 1, three, content_one_ne_three⟩

noncomputable def source : Registration arena (type_of% @isLeast_content) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isLeast_content, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isLeast_content)
    (Realization signature) Unit Unit where
  unitName := .str ``isLeast_content "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p x => content p x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.PadicTree.HurwitzSplitting
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IsLeastContent

namespace ExistsIntegralSplitting

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Unit) (fun _ => ℕ) (fun _ => ℕ)

/-- The prime that is compared with two. -/
private def actual : Realization signature :=
  realize signature (fun _ _ p => p) (fun e => nomatch e)

/-- The prime two is no longer excluded, since three is compared with two instead. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p : ℕ} [Fact p.Prime],
    ((∃ α β : ℤ_[p], α ^ 2 + β ^ 2 = -1) ↔ F.readout () () p ≠ 2) ∧
      (∀ α β : ℤ_[p], α ^ 2 + β ^ 2 = -1 →
        ∃ φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p], IsIntegralSplitting φ ∧
          ∀ ψ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p],
            (ψ ⟨0, 1, 0, 0⟩ = !![0, 1; -1, 0] ∧ ψ ⟨0, 0, 1, 0⟩ = !![(α : ℚ_[p]), β; β, -α]) ↔
              ψ = φ) ∧
      ((∃ φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p], IsIntegralSplitting φ) ↔ p ≠ 2)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h : (3 : ℕ) ≠ 2 := by norm_num
  exact (exists_integralSplitting (p := 2)).1.1 ((law (p := 2)).1.2 h) rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(), 2, 3, by simp [actual, realize]⟩

noncomputable def source : Registration arena (type_of% @exists_integralSplitting) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_integralSplitting, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_integralSplitting)
    (Realization signature) Unit Unit where
  unitName := .str ``exists_integralSplitting "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ p => p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.PadicTree.HurwitzSplitting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsIntegralSplitting

end Reg.D5.S3.Arith.Lattices.PadicTree.HurwitzSplitting

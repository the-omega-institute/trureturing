import D5.S3.Combinatorics.Polycubes.FourRowVertex
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The integer coordinate is observed through its real cast. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.FourRowVertex

open _root_.D5.S3.Combinatorics.Polycubes.FourRowVertex
open _root_.D5.S3.Combinatorics.Polycubes.ParityScoreRounding
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
universe u v

private abbrev scoreSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℝ)

private def actual : Realization scoreSignature :=
  realize scoreSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e)

private def shifted : Realization scoreSignature :=
  realize scoreSignature (fun _ _ n => (n : ℝ) + 1 / 2) (fun e => nomatch e)

private abbrev scoreArena : Arena where
  signature := scoreSignature
  Law T := ∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] [Nonempty κ]
    (l u : ι → ℤ) (a : κ → ι → ℤ)
    (c : κ → ℤ) (_ : ∀ j i, a j i = 1 ∨ a j i = -1)
    (_ : ∀ j k, (c j - c k) % 2 = 0) (_ : Fintype.card κ ≤ 4)
    (x : Option ι → ℝ)
    (_ : x ∈ (boundedScore (fun i => l i) (fun i => u i)
      (fun j i => a j i) (fun j => c j)).extremePoints ℝ),
    let I := interiorAxes (fun i => l i) (fun i => u i) x
    ∃ z : ι → ℤ, ∃ t : ℤ, (∀ i, 2 * x (some i) = T.readout () () (z i)) ∧
      2 * x none = t ∧
      ((t % 2 = 0 ∧ ∀ i, z i % 2 = 0) ∨
        (t % 2 = 1 ∧ Fintype.card I = 3 ∧ ∀ i : I, z i.val % 2 = 1))

private theorem shifted_rejected : ¬ scoreArena.{u,v}.Law shifted := by
  classical
  intro h
  let lo : ULift.{u} Unit → ℤ := fun _ => 0
  let a : ULift.{v} Unit → ULift.{u} Unit → ℤ := fun _ _ => 1
  let c : ULift.{v} Unit → ℤ := fun _ => 0
  let B := boundedScore (fun i => (lo i : ℝ)) (fun i => (lo i : ℝ))
    (fun j i => (a j i : ℝ)) (fun j => (c j : ℝ))
  have hzero : (fun _ : Option (ULift.{u} Unit) => (0 : ℝ)) ∈ B := by
    simp [B, boundedScore, lo, a, c]
  obtain ⟨x, hx, _⟩ := best_score_vertex _ _ _ _ ⟨_, hzero⟩
  have hx' : x ∈ B.extremePoints ℝ := hx
  have hsign : ∀ j i, a j i = 1 ∨ a j i = -1 := fun _ _ => Or.inl rfl
  have hcard : Fintype.card (ULift.{v} Unit) ≤ 4 := by simp
  obtain ⟨z, _, hz, _, _⟩ := h lo lo a c hsign (by simp [c]) hcard x hx'
  let i : ULift.{u} Unit := ULift.up ()
  have hbox := (mem_extremePoints_iff_left.mp hx').1.1 i
  have hxzero : x (some i) = 0 := by simpa [lo] using hbox
  have hr := hz i
  norm_num [hxzero, shifted, scoreSignature, realize] at hr
  have hh : 2 * z i + 1 = 0 := by
    exact_mod_cast (show 2 * (z i : ℝ) + 1 = 0 by linarith)
  omega

def scoreFamily : Registration scoreArena.{u,v} (type_of% @half_grid_vertex.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@half_grid_vertex.{u,v}, shifted, shifted_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ shifted_rejected
  dependence := fun _ => ⟨(), 0, 1, by simp [actual, scoreSignature, realize]⟩

def scoreRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@half_grid_vertex.{u,v}) (Realization scoreSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FourRowVertex.half_grid_vertex.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FourRowVertex.scoreFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scoreArena.{u,v}⟩
  objectArena := .source ⟨scoreArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scoreArena.{u,v} ⟨scoreFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FourRowVertex
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "body", "fn", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.FourRowVertex

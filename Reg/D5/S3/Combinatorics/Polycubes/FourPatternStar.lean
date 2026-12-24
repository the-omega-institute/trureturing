import D5.S3.Combinatorics.Polycubes.FourPatternStar
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! A dependent readout for the attained star grid score. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.FourPatternStar

open Finset
open _root_.FourPatterns
open _root_.D5.S3.Combinatorics.Polycubes.FourPatternStar
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev scoreSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℤ)

private def scoreActual : Realization scoreSignature :=
  realize scoreSignature (fun _ _ n => n) (fun e => nomatch e)

private def increasedScore : Realization scoreSignature :=
  realize scoreSignature (fun _ _ n => n+1) (fun e => nomatch e)

private theorem scoreDepends : ObservationalDependence scoreSignature scoreActual := by
  intro i
  exact ⟨(), 0, 1, by simp [scoreActual, scoreSignature, realize]⟩

private abbrev starArena : Arena where
  signature := scoreSignature
  Law T := ∀ (r : ℕ) (n : Fin 4 → ℕ)
    (_ : ∀ i, 0 < n i) (_ : n 0 = 1) (_ : Allowed starAndTriple (univ.filter (fun i => 1 < n i))),
    let L := leafFloor r n
    let u := starReal r L
    let g := starGrid r L
    Scores r n starAndTriple (u : ℝ) (T.readout () () g) ∧
    (u - g = 3/2 ↔ SharpCase r n starAndTriple) ∧
    (¬ SharpCase r n starAndTriple → u ≤ (g:ℝ) + 1) ∧
    (r%2 = 0 → u - g = ((r/2)%2 : ℕ))

private theorem increased_fails : ¬ starArena.Law increasedScore := by
  intro h
  let n : Fin 4 → ℕ := fun _ => 1
  have hn (i : Fin 4) : 0 < n i := Nat.zero_lt_one
  have hAllowed : Allowed starAndTriple (univ.filter (fun i => 1 < n i)) := by decide
  obtain ⟨_,_,⟨z,hz,hr⟩,_⟩ := (h 0 n hn rfl hAllowed).1
  have hzero (i : Fin 4) : z i = 0 := by
    have h := hz i
    change 0 ≤ z i ∧ z i ≤ 0 ∧ _ at h
    omega
  have h := hr {0,1} (by decide)
  simp [increasedScore,scoreSignature,realize,starGrid,leafFloor,RowScore,hzero] at h
  norm_num at h

def starFamily : Registration starArena (type_of% @star_formula) where
  actual := scoreActual
  bridge := Iff.rfl
  variation := ⟨@star_formula, increasedScore, increased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ increased_fails
  dependence := scoreDepends

def starRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@star_formula) (Realization scoreSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FourPatternStar.star_formula.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FourPatternStar.starFamily
  realizationSource := none
  generated := false
  arena := .source ⟨starArena⟩
  objectArena := .source ⟨starArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source starArena ⟨starFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FourPatternStar
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.FourPatternStar

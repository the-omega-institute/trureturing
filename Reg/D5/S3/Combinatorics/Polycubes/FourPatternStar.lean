import D5.S3.Combinatorics.Polycubes.FourPatternStar
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Dependent readouts for the attained star score, signed row expansion and interval endpoints. -/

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

private abbrev rowSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Fin 4 → ℝ) (fun _ => Fin 4 → ℝ)

private def rowActual : Realization rowSignature :=
  realize rowSignature (fun _ _ n => n) (fun e => nomatch e)

private def rowIncreased : Realization rowSignature :=
  realize rowSignature (fun _ _ v => fun i => v i + 1) (fun e => nomatch e)

private theorem rowDepends : ObservationalDependence rowSignature rowActual := by
  intro i
  refine ⟨(), (fun _ => 0), (fun _ => 1), ?_⟩
  intro h
  have he := congrFun h 0
  norm_num [rowActual,rowSignature,realize] at he

private abbrev rowArena : Arena where
  signature := rowSignature
  Law T := ∀ (S : Finset (Fin 4)) (v : Fin 4 → ℝ),
    RowScore S (T.readout () () v) =
      (if 0 ∈ S then v 0 else -v 0) + (if 1 ∈ S then v 1 else -v 1) +
      (if 2 ∈ S then v 2 else -v 2) + (if 3 ∈ S then v 3 else -v 3)

private theorem rowIncreasedFails : ¬ rowArena.Law rowIncreased := by
  intro h
  have h0 := h ∅ (fun _ => 0)
  norm_num [rowIncreased,rowSignature,realize,RowScore,Fin.sum_univ_four] at h0

def rowFamily : Registration rowArena (type_of% @row_expr) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨@row_expr, rowIncreased, rowIncreasedFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rowIncreasedFails
  dependence := rowDepends

def rowRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@row_expr) (Realization rowSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FourPatternStar.row_expr.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FourPatternStar.rowFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rowArena⟩
  objectArena := .source ⟨rowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rowArena ⟨rowFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FourPatternStar
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev endpointSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def endpointActual : Realization endpointSignature :=
  realize endpointSignature (fun _ _ n => n) (fun e => nomatch e)

private def endpointIncreased : Realization endpointSignature :=
  realize endpointSignature (fun _ _ n => n+1) (fun e => nomatch e)

private theorem endpointDepends : ObservationalDependence endpointSignature endpointActual := by
  intro i
  exact ⟨(), 0, 1, by simp [endpointActual, endpointSignature, realize]⟩

private abbrev endpointArena : Arena where
  signature := endpointSignature
  Law T := ∀ (r k : ℕ) (_ : 0 < k),
    T.readout () () r % 2 ≤ k * (r%2) ∧ r ≤ k*r ∧
      (k : ℤ) * (r%2 : ℕ) ≤ k * (r : ℤ) ∧
      ((k : ℤ) * (r : ℤ) - k * (r%2 : ℕ)) % 2 = 0

private theorem endpointIncreasedFails : ¬ endpointArena.Law endpointIncreased := by
  intro h
  have h0 := (h 0 1 (by decide)).1
  norm_num [endpointIncreased,endpointSignature,realize] at h0

def endpointFamily : Registration endpointArena (type_of% @endpoints) where
  actual := endpointActual
  bridge := Iff.rfl
  variation := ⟨@endpoints, endpointIncreased, endpointIncreasedFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ endpointIncreasedFails
  dependence := endpointDepends

def endpointRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@endpoints) (Realization endpointSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FourPatternStar.endpoints.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FourPatternStar.endpointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena⟩
  objectArena := .source ⟨endpointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena ⟨endpointFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FourPatternStar
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
private abbrev repeatSetSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Finset (Fin 4)) (fun _ => Finset (Fin 4))

private def repeatSetActual : Realization repeatSetSignature :=
  realize repeatSetSignature (fun _ _ n => n) (fun e => nomatch e)

private def repeatSetIncreased : Realization repeatSetSignature :=
  realize repeatSetSignature (fun _ _ _ => univ) (fun e => nomatch e)

private theorem repeatSetDepends : ObservationalDependence repeatSetSignature repeatSetActual := by
  intro i
  exact ⟨(), ∅, {0}, by simp [repeatSetActual, repeatSetSignature, realize]⟩

private abbrev repeatSetArena : Arena where
  signature := repeatSetSignature
  Law T := ∀ (L : Finset (Fin 4)) (_ : Allowed starAndTriple L ∨ Allowed triangleAndSingleton L),
    T.readout () () L ⊆ {0} ∨ L ⊆ {1} ∨ L ⊆ {2} ∨ L ⊆ {3}

private theorem repeatSetIncreasedFails : ¬ repeatSetArena.Law repeatSetIncreased := by
  intro h
  have h0 := h {0} (Or.inl (by decide))
  simp [repeatSetIncreased,repeatSetSignature,realize] at h0
  exact (by decide : ¬ ((univ : Finset (Fin 4)) ⊆ {0} ∨
    ({0} : Finset (Fin 4)) ⊆ {1} ∨ ({0} : Finset (Fin 4)) ⊆ {2} ∨
    ({0} : Finset (Fin 4)) ⊆ {3})) (by simpa using h0)

def repeatSetFamily : Registration repeatSetArena (type_of% @allowed_star) where
  actual := repeatSetActual
  bridge := Iff.rfl
  variation := ⟨@allowed_star, repeatSetIncreased, repeatSetIncreasedFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ repeatSetIncreasedFails
  dependence := repeatSetDepends

def repeatSetRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@allowed_star) (Realization repeatSetSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FourPatternStar.allowed_star.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FourPatternStar.repeatSetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨repeatSetArena⟩
  objectArena := .source ⟨repeatSetArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source repeatSetArena ⟨repeatSetFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize repeatSetSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FourPatternStar
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.FourPatternStar

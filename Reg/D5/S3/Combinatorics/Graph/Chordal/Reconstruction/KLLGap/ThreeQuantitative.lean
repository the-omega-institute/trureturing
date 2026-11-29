import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeQuantitative
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The energy readout for quantitative concentration on the six icosahedral lines. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeQuantitative

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open Finset LeanInformationAudit KLLChordalGap
open scoped BigOperators

noncomputable section
universe u

private abbrev sig := signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ r e => 19 * e / ((min ((r/200)^2) (1/10000))^3 / 8))
    (fun e => nomatch e)

private def bad : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev law (R : Realization sig) : Prop :=
  ∀ {r : ℝ}, 0 < r →
    let η := (min ((r/200)^2) (1/10000))^3 / 8
    ∀ {I : Type u} [Fintype I] (u : I → Fin 3 → ℝ) (τ : I → ℝ),
      (∀ i, 0 ≤ τ i) → (∑ i, τ i = 1) → (∀ i, dot (u i) (u i) = 1) →
      (∀ i, ∑ j, τ j * (dot (u i) (u j)) ^ 2 ≤ 1 / 2) →
      ∀ (e : ℝ), e ≤ η / 18 →
      (∑ i, ∑ j, τ i * τ j * kllQ 3 |dot (u i) (u j)|) ≤ e →
      ∃ w : Fin 6 → Fin 3 → ℝ,
        (∀ j, dot (w j) (w j) = 1) ∧
        (∀ i j, i ≠ j → |dot (w i) (w j)| = kllS 3) ∧
        (∀ z : Fin 3 → ℝ, (∑ j, dot z (w j) • w j) = (2 : ℝ) • z) ∧
        (∑ i ∈ univ.filter (fun i => ∀ j, r ≤ dist (u i) (w j) ∧
          r ≤ dist (u i) (-w j)), τ i) ≤ R.readout () r e

private abbrev arena : Arena := ⟨sig, law.{u}⟩

private theorem rejected : ¬ law.{u} bad := by
  classical
  intro h
  let I := ULift.{u} (Fin 6)
  let w (i : I) := icoUnit i.down
  let τ (_ : I) : ℝ := 1/6
  have hτ (i : I) : 0 ≤ τ i := by norm_num [τ]
  have hτ' : ∑ i : I, τ i = 1 := by norm_num [τ,I,nsmul_eq_mul]
  have hunit (i : I) : dot (w i) (w i) = 1 := icoUnit_unit _
  have hoff (i j : I) (hij : i ≠ j) : |dot (w i) (w j)| = kllS 3 :=
    icoUnit_pair _ _ (fun h => hij (ULift.ext h))
  have hpoint (i j : I) : (dot (w i) (w j))^2 =
      (1/5 : ℝ) + (if j = i then 4/5 else 0) := by
    by_cases hji : j = i
    · subst j
      norm_num [hunit]
    · rw [← sq_abs, hoff _ _ (Ne.symm hji), kllS_three_sq]
      simp [hji]
  have hsecond (i : I) : ∑ j, τ j * (dot (w i) (w j))^2 ≤ 1/2 := by
    simp only [τ,hpoint,mul_add,sum_add_distrib,mul_ite,mul_zero,
      sum_const,nsmul_eq_mul]
    norm_num [I]
  have hQpoint (i j : I) : kllQ 3 |dot (w i) (w j)| = 0 := by
    by_cases he : i = j
    · subst j
      simp [hunit,kllQ]
    · simp [hoff _ _ he,kllQ]
  have henergy : (∑ i, ∑ j, τ i * τ j * kllQ 3 |dot (w i) (w j)|) ≤ 0 := by
    simp [hQpoint]
  obtain ⟨v,_,_,_,hbound⟩ := h (r := 1) (by norm_num) w τ hτ hτ' hunit hsecond
    0 (by norm_num [min_def]) henergy
  have hp : 0 ≤ ∑ i ∈ univ.filter (fun i => ∀ j : Fin 6, 1 ≤ dist (w i) (v j) ∧
      1 ≤ dist (w i) (-v j)), τ i := sum_nonneg fun i _ => hτ i
  change _ ≤ (-1 : ℝ) at hbound
  linarith only [hp,hbound]

def family : Registration arena.{u} (type_of% (@dim_three_clustered_mass_quantitative.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dim_three_clustered_mass_quantitative.{u}, bad, rejected⟩
  sensitivity := sensitivity law.{u} actual bad rejected
  dependence := by
    intro _
    refine ⟨1, 0, 1, ?_⟩
    change (19 * (0 : ℝ)) / _ ≠ (19 * (1 : ℝ)) / _
    norm_num [min_def]

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@dim_three_clustered_mass_quantitative.{u}) (Realization sig) Unit Unit where
  unitName := `KLLChordalGap.dim_three_clustered_mass_quantitative.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeQuantitative.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeQuantitative
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeQuantitative

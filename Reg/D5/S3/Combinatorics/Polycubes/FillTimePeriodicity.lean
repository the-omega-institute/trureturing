import D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def one : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev periodArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (left right : Fin d → ℕ) (D : ℕ),
    (bilateralAxes left right).card ≤ D → (feasibleVectors left right D).Nonempty →
      ∃ v ∈ convexHull ℝ (feasibleVectors left right D),
        (∀ u ∈ convexHull ℝ (feasibleVectors left right D), l1Norm v ≤ l1Norm u) ∧
        ∃ N : ℕ → ℕ,
          (∀ w, 0 < w → AttainableBy left right w (R.readout () () D) (N w) ∧
            ∀ n, AttainableBy left right w D n → N w ≤ n) ∧
          ∃ q : ℕ, 0 < q ∧ Even q ∧
            (∀ w, 0 < w → (N w : ℝ) + (q : ℝ)*
              ((D : ℝ)-(bilateralAxes left right).card/2+l1Norm v/2) ≤ (N (w+q) : ℝ)) ∧
            ∃ K : ℕ, ∀ w ≥ K, (N (w+q) : ℝ) = (N w : ℝ) + (q : ℝ)*
              ((D : ℝ)-(bilateralAxes left right).card/2+l1Norm v/2)

private theorem period_rejected : ¬ periodArena.Law one := by
  intro h
  let L : Fin 0 → ℕ := Fin.elim0
  let σ : Fin 0 → Bool := Fin.elim0
  have hk : (bilateralAxes L L).card = 0 := by decide
  have hne : (feasibleVectors L L 0).Nonempty :=
    ⟨signVector L L σ,σ,Nat.zero_le _,rfl⟩
  obtain ⟨_,_,_,N,hN,_⟩ := h L L 0 (by rw [hk]) hne
  have hbad : AttainableBy L L 1 1 (N 1) := (hN 1 Nat.one_pos).1
  obtain ⟨_,_,⟨_,s,_,hs⟩,_⟩ := hbad
  simpa [coarseDist, Finset.univ_eq_empty] using hs

def periodFamily : Registration periodArena (type_of% @eventual_optimal_fill_period) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eventual_optimal_fill_period,one,period_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ period_rejected
  dependence := depends

def periodRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eventual_optimal_fill_period) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.eventual_optimal_fill_period.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.periodFamily
  realizationSource := none
  generated := false
  arena := .source ⟨periodArena⟩
  objectArena := .source ⟨periodArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source periodArena ⟨periodFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "arg", "body", "fn", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev nonemptyArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (left right : Fin d → ℕ) (D : ℕ),
    (feasibleVectors left right D).Nonempty →
    (signFamily left right (R.readout () () D)).Nonempty

private theorem nonempty_rejected : ¬ nonemptyArena.Law one := by
  classical
  intro h
  let L : Fin 0 → ℕ := Fin.elim0
  let σ : Fin 0 → Bool := Fin.elim0
  have hne : (feasibleVectors L L 0).Nonempty :=
    ⟨signVector L L σ, σ, Nat.zero_le _, rfl⟩
  have hbad : (signFamily L L 1).Nonempty := h L L 0 hne
  obtain ⟨_, hs⟩ := hbad
  unfold signFamily at hs
  obtain ⟨τ, hτ, _⟩ := Finset.mem_image.mp hs
  have hf := (Finset.mem_filter.mp hτ).2
  simp [feasible, Finset.univ_eq_empty] at hf

def nonemptyFamily : Registration nonemptyArena (type_of% @signFamily_nonempty) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signFamily_nonempty,one,nonempty_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ nonempty_rejected
  dependence := depends

def nonemptyRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signFamily_nonempty) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.signFamily_nonempty.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.nonemptyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨nonemptyArena⟩
  objectArena := .source ⟨nonemptyArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source nonemptyArena ⟨nonemptyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev gridPeriodArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (left right : Fin d → ℕ) (D : ℕ),
    (bilateralAxes left right).card ≤ D → (feasibleVectors left right D).Nonempty →
    ∀ (hA : (signFamily left right D).Nonempty) (q K : ℕ) (s : ℤ),
      0 < q → Even q → 0 ≤ s → Even s →
      (∀ r, gridLevel (signFamily left right D) hA r + s ≤
        gridLevel (signFamily left right D) hA (r + q)) →
      (∀ r ≥ K, gridLevel (signFamily left right D) hA (r + q) =
        gridLevel (signFamily left right D) hA r + s) →
    ∃ v ∈ convexHull ℝ (feasibleVectors left right D),
        (∀ u ∈ convexHull ℝ (feasibleVectors left right D), l1Norm v ≤ l1Norm u) ∧
        ∃ N : ℕ → ℕ,
          (∀ w, 0 < w → AttainableBy left right w (R.readout () () D) (N w) ∧
            ∀ n, AttainableBy left right w D n → N w ≤ n) ∧
          (∀ w, 0 < w → (N w : ℝ) + (q : ℝ) *
            ((D : ℝ) - (bilateralAxes left right).card / 2 + l1Norm v / 2) ≤ (N (w + q) : ℝ)) ∧
          ∀ w ≥ K + 1, (N (w + q) : ℝ) = (N w : ℝ) + (q : ℝ) *
            ((D : ℝ) - (bilateralAxes left right).card / 2 + l1Norm v / 2)

private theorem grid_period_rejected : ¬ gridPeriodArena.Law one := by
  classical
  intro h
  let L : Fin 0 → ℕ := Fin.elim0
  let σ : Fin 0 → Bool := Fin.elim0
  have hk : (bilateralAxes L L).card = 0 := by decide
  have hne : (feasibleVectors L L 0).Nonempty :=
    ⟨signVector L L σ, σ, Nat.zero_le _, rfl⟩
  have hA := signFamily_nonempty L L 0 hne
  let _ : IsEmpty (Axis L L) := ⟨fun i => Fin.elim0 i.val⟩
  have hgrid (r : ℕ) : gridLevel (signFamily L L 0) hA r = 0 := by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (Finset.max'_mem _ (Finset.univ_nonempty.image
      (probeMin (signFamily L L 0) hA (r := r))))
    obtain ⟨τ, _, hτ⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hA.image (probeDot t)))
    change probeDot t τ = probeMin (signFamily L L 0) hA t at hτ
    change probeMin (signFamily L L 0) hA t = gridLevel (signFamily L L 0) hA r at ht
    rw [← ht, ← hτ]
    simp [probeDot]
  obtain ⟨_, _, _, N, hN, _⟩ := h L L 0 (by rw [hk]) hne hA 2 0 0
    (by decide) ⟨1, by decide⟩ (by decide) ⟨0, by decide⟩
    (fun r => by simp only [hgrid, add_zero, le_refl])
    (fun r _ => by simp only [hgrid, add_zero])
  have hbad : AttainableBy L L 1 1 (N 1) := (hN 1 Nat.one_pos).1
  obtain ⟨_, _, ⟨_, s, _, hs⟩, _⟩ := hbad
  simp [coarseDist, Finset.univ_eq_empty] at hs

def gridPeriodFamily : Registration gridPeriodArena (type_of% @optimal_fill_period_of_grid_increment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@optimal_fill_period_of_grid_increment,one,grid_period_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ grid_period_rejected
  dependence := depends

def gridPeriodRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimal_fill_period_of_grid_increment) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.optimal_fill_period_of_grid_increment.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.gridPeriodFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gridPeriodArena⟩
  objectArena := .source ⟨gridPeriodArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gridPeriodArena ⟨gridPeriodFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "body", "fn", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev coeffSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℤ)

private def absoluteCoefficient : Realization coeffSignature :=
  realize coeffSignature (fun _ _ z => |z|) (fun e => nomatch e)

private def twoCoefficient : Realization coeffSignature :=
  realize coeffSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev coeffArena : Arena where
  signature := coeffSignature
  Law R := ∀ {d : ℕ} (left right : Fin d → ℕ) (D : ℕ),
    ∀ σ ∈ signFamily left right D, ∀ i, R.readout () () (σ i) ≤ 1

private theorem coeff_rejected : ¬ coeffArena.Law twoCoefficient := by
  intro h
  let L : Fin 1 → ℕ := fun _ => 1
  let σ : Fin 1 → Bool := fun _ => false
  have hne : (feasibleVectors L L 0).Nonempty :=
    ⟨signVector L L σ, σ, Nat.zero_le _, rfl⟩
  obtain ⟨s, hs⟩ := signFamily_nonempty L L 0 hne
  have haxis : (0 : Fin 1) ∈ bilateralAxes L L := by decide
  have hb := h L L 0 s hs ⟨0, haxis⟩
  change (2 : ℤ) ≤ 1 at hb
  omega

def coeffFamily : Registration coeffArena (type_of% @signFamily_coeff) where
  actual := absoluteCoefficient
  bridge := Iff.rfl
  variation := ⟨@signFamily_coeff, twoCoefficient, coeff_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ coeff_rejected
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change |(0 : ℤ)| ≠ |(1 : ℤ)|
    norm_num

def coeffRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signFamily_coeff) (Realization coeffSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.signFamily_coeff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.coeffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coeffArena⟩
  objectArena := .source ⟨coeffArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coeffArena ⟨coeffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coeffSignature (fun _ _ z => |z|) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

universe u

private abbrev scaledSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℝ)

private def scaledActual : Realization scaledSignature :=
  realize scaledSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e)

private def scaledBad : Realization scaledSignature :=
  realize scaledSignature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev scaledArena : Arena where
  signature := scaledSignature
  Law R := ∀ {ι : Type u} [Fintype ι] (A : Finset (ι → ℤ)) (hA : A.Nonempty)
    (_hcoeff : ∀ σ ∈ A, ∀ i, |σ i| ≤ 1)
    (x : Option ι → ℝ)
    (_hx : ∀ y : Option ι → ℝ,
      (∀ i, |y i| ≤ scoreBound (Fintype.card ι) i) →
      (∀ σ ∈ A, y none ≤ ∑ i, (σ i : ℝ) * y (some i)) → y none ≤ x none)
    {r : ℕ} (t : ι → Fin (r + 1)),
    (probeMin A hA t : ℝ) ≤ R.readout () () r * x none

private theorem scaled_rejected : ¬ scaledArena.{u}.Law scaledBad := by
  classical
  intro h
  let ι := ULift.{u} Empty
  let σ : ι → ℤ := fun i => nomatch i.down
  let A : Finset (ι → ℤ) := {σ}
  have hA : A.Nonempty := ⟨σ, Finset.mem_singleton_self _⟩
  have hcoeff : ∀ s ∈ A, ∀ i, |s i| ≤ 1 := fun _ _ i => isEmptyElim i
  let x : Option ι → ℝ := fun _ => 1
  have hx : ∀ y : Option ι → ℝ, (∀ i, |y i| ≤ scoreBound (Fintype.card ι) i) →
      (∀ s ∈ A, y none ≤ ∑ i, (s i : ℝ) * y (some i)) →
      y none ≤ x none := by
    intro y hb _
    have hh := (abs_le.mp (hb none)).2
    have hz : y none ≤ 0 := by simpa [scoreBound] using hh
    exact hz.trans (by norm_num [x])
  have he := h A hA hcoeff x hx (r := 0) (fun i => isEmptyElim i)
  have heq : probeMin A hA (fun i => isEmptyElim i : ι → Fin 1) = 0 := by
    simp [probeMin, probeDot, A]
  norm_num [scaledBad, realize, x, heq] at he

def scaledFamily : Registration scaledArena.{u} (type_of% @min_le_scaled_optimum.{u}) where
  actual := scaledActual
  bridge := Iff.rfl
  variation := ⟨@min_le_scaled_optimum.{u}, scaledBad, scaled_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ scaled_rejected
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    norm_num [scaledActual, realize]

def scaledRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@min_le_scaled_optimum.{u}) (Realization scaledSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.min_le_scaled_optimum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.scaledFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scaledArena.{u}⟩
  objectArena := .source ⟨scaledArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scaledArena.{u} ⟨scaledFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scaledSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity

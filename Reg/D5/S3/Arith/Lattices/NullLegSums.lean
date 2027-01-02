import D5.S3.Arith.Lattices.NullLegSums
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout
import LeanInformationAuditInterface.Contract.Registration

set_option autoImplicit false

universe u

namespace Reg.D5.S3.Arith.Lattices.NullLegSums

open _root_.D5.S3.Arith.Lattices.NullLegSums
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

/-! ### Parity of the time component -/

/-- The observed time component of a displacement with space indices in `ι`. -/
private abbrev timeSignature := Reg.Support.UniverseSingleReadout.signature (Type u)
  (fun ι => Displacement ι) (fun _ => ℤ)

private def timeActual : Realization timeSignature.{u} :=
  realize timeSignature (fun _ _ c => c.1) (fun e => nomatch e)

/-- Parity is tested on `1` instead of the time component. -/
private def timeConstant : Realization timeSignature.{u} :=
  realize timeSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem time_depends : ObservationalDependence timeSignature.{u} timeActual := by
  intro i
  refine ⟨PEmpty, (0, fun _ => 0), (1, fun _ => 0), ?_⟩
  change (0 : ℤ) ≠ 1
  exact zero_ne_one

private abbrev supportArena : Arena where
  signature := timeSignature
  Law R := ∀ {ι : Type u} [Fintype ι] (c : Displacement ι), 0 < c.1 → 2 ≤ interval c →
    Odd (R.readout () ι c) → (∀ i, Odd (c.2 i) ∨ c.2 i = 0) →
      (∀ n, NullLeg n → 2 ≤ pair c n) ∧
        ∀ v, pair c v ≤ 3 → interval v ≠ 0 → ¬ Laid v

/-- The vector `(2; 1, 1)` of interval `2` has pairing `1` with the null leg `(1; 1, 0)`. -/
private theorem support_rejected : ¬ supportArena.{u}.Law timeConstant := by
  intro h
  have h1 := (h (ι := ULift.{u} (Fin 2)) (2, fun _ => 1) (by decide) (by decide) odd_one
    fun _ => .inl odd_one).1 (1, fun i => if i.down = 0 then 1 else 0) ⟨by decide, by decide⟩
  revert h1
  decide

/-! ### Positivity of the pairing with a null leg -/

/-- The observed pairing with a fixed displacement. -/
private abbrev pairSignature := Reg.Support.UniverseSingleReadout.signature
  (Σ ι : Type u, Σ _ : Fintype ι, Displacement ι) (fun p => Displacement p.1) (fun _ => ℤ)

private def pairActual : Realization pairSignature.{u} :=
  realize pairSignature (fun _ p v => letI := p.2.1; pair v p.2.2) (fun e => nomatch e)

/-- Positivity is tested on `1` instead of the pairing. -/
private def pairConstant : Realization pairSignature.{u} :=
  realize pairSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem pair_depends : ObservationalDependence pairSignature.{u} pairActual := by
  intro i
  refine ⟨⟨PEmpty, inferInstance, (1, fun _ => 0)⟩, (0, fun _ => 0), (1, fun _ => 0), ?_⟩
  change (0 * 1 - _ : ℤ) ≠ 1 * 1 - _
  simp

private abbrev pairArena : Arena where
  signature := pairSignature
  Law R := ∀ {ι : Type u} [Fintype ι] (w v : Displacement ι), NullLeg w →
    0 < R.readout () ⟨ι, inferInstance, w⟩ v → 0 ≤ interval v → 2 * pair v w ∣ interval v → Laid v

/-- Without positivity of the pairing the zero displacement would be a sum of null legs. -/
private theorem pair_rejected : ¬ pairArena.{u}.Law pairConstant := by
  intro h
  obtain ⟨l, hl, hnull, hsum⟩ := h (ι := PUnit.{u + 1}) (1, fun _ => 1) 0 ⟨one_pos, by decide⟩
    one_pos (by decide) (by decide)
  have hnonneg : ∀ t : List (Displacement PUnit.{u + 1}), (∀ n ∈ t, NullLeg n) → 0 ≤ t.sum.1 := by
    intro t ht
    induction t with
    | nil => exact le_rfl
    | cons n t ih =>
      rw [List.sum_cons, Prod.fst_add]
      exact add_nonneg (ht n List.mem_cons_self).1.le (ih fun x hx => ht x (List.mem_cons_of_mem _ hx))
  match l, hl with
  | n :: t, _ =>
    have h1 := (hnull n List.mem_cons_self).1
    have h2 := hnonneg t fun x hx => hnull x (List.mem_cons_of_mem _ hx)
    have h3 : n.1 + t.sum.1 = 0 := by rw [← Prod.fst_add, ← List.sum_cons, hsum]; rfl
    omega

/-! ### Parity of the null leg -/

private abbrev nullArena : Arena where
  signature := timeSignature
  Law R := ∀ {ι : Type u} [Fintype ι] (w v : Displacement ι), NullLeg w → Odd (R.readout () ι w) →
    (∀ i, Odd (w.2 i)) → pair v w = 2 → (Laid v ↔ 0 ≤ interval v ∧ 4 ∣ interval v)

/-- For the null leg `(2; 1, 1, 1, 1)` the sum `(2; 1, 1, 0, 0)` of two null legs has pairing `2`
and interval `2`. -/
private theorem null_rejected : ¬ nullArena.{u}.Law timeConstant := by
  intro h
  let e : Fin 4 → Displacement (ULift.{u} (Fin 4)) := fun j =>
    (1, fun i => if i.down = j then 1 else 0)
  have h4 := ((h (ι := ULift.{u} (Fin 4)) (2, fun _ => 1) (e 0 + e 1) ⟨by decide, by decide⟩
    odd_one (fun _ => odd_one) (by decide)).mp ⟨[e 0, e 1], by simp, fun n hn => ?_, by simp⟩).2
  · revert h4
    decide
  · rcases List.mem_pair.mp hn with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩

/-! ### The attained interval -/

private abbrev valueSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℤ)

private def valueActual : Realization valueSignature :=
  realize valueSignature (fun _ _ q => q) (fun e => nomatch e)

/-- The attained interval is `0` instead of `q`. -/
private def valueConstant : Realization valueSignature :=
  realize valueSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem value_depends : ObservationalDependence valueSignature valueActual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℤ) ≠ 1
  exact zero_ne_one

private abbrev valueArena : Arena where
  signature := valueSignature
  Law R := ∀ d : ℕ, 9 ≤ d → d % 8 = 1 → ∀ q : ℤ, 0 < q → q % 4 = 2 →
    ∃ v : Displacement (Fin d), 0 < v.1 ∧ interval v = R.readout () () q ∧ ¬ Laid v

/-- A future-pointing displacement of interval `0` is itself a null leg. -/
private theorem value_rejected : ¬ valueArena.Law valueConstant := by
  intro h
  obtain ⟨v, hv, hq, hl⟩ := h 9 le_rfl rfl 2 two_pos rfl
  exact hl ⟨[v], by simp, fun n hn => List.mem_singleton.mp hn ▸ ⟨hv, hq⟩, by simp⟩

/-! ### Registrations -/

def supportFamily : Registration supportArena.{u} (type_of% @not_laid_of_odd_support.{u}) where
  actual := timeActual
  bridge := Iff.rfl
  variation := ⟨@not_laid_of_odd_support.{u}, timeConstant, support_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ support_rejected
  dependence := time_depends

def supportRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@not_laid_of_odd_support.{u}) (Realization timeSignature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.Lattices.NullLegSums.not_laid_of_odd_support.__information_unit
  realizationName := `Reg.D5.S3.Arith.Lattices.NullLegSums.supportFamily
  realizationSource := none
  generated := false
  arena := .source ⟨supportArena.{u}⟩
  objectArena := .source ⟨supportArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source supportArena.{u} ⟨supportFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize timeSignature.{u} (fun _ _ c => c.1)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.NullLegSums
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def pairFamily : Registration pairArena.{u} (type_of% @laid_of_two_mul_pair_dvd_interval.{u}) where
  actual := pairActual
  bridge := Iff.rfl
  variation := ⟨@laid_of_two_mul_pair_dvd_interval.{u}, pairConstant, pair_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ pair_rejected
  dependence := pair_depends

def pairRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@laid_of_two_mul_pair_dvd_interval.{u}) (Realization pairSignature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.Lattices.NullLegSums.laid_of_two_mul_pair_dvd_interval.__information_unit
  realizationName := `Reg.D5.S3.Arith.Lattices.NullLegSums.pairFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pairArena.{u}⟩
  objectArena := .source ⟨pairArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairArena.{u} ⟨pairFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSignature.{u} (fun _ p v => letI := p.2.1; pair v p.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.NullLegSums
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def nullFamily : Registration nullArena.{u} (type_of% @laid_iff_four_dvd_interval.{u}) where
  actual := timeActual
  bridge := Iff.rfl
  variation := ⟨@laid_iff_four_dvd_interval.{u}, timeConstant, null_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ null_rejected
  dependence := time_depends

def nullRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@laid_iff_four_dvd_interval.{u}) (Realization timeSignature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.Lattices.NullLegSums.laid_iff_four_dvd_interval.__information_unit
  realizationName := `Reg.D5.S3.Arith.Lattices.NullLegSums.nullFamily
  realizationSource := none
  generated := false
  arena := .source ⟨nullArena.{u}⟩
  objectArena := .source ⟨nullArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source nullArena.{u} ⟨nullFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize timeSignature.{u} (fun _ _ c => c.1)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.NullLegSums
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def valueFamily : Registration valueArena (type_of% @exists_not_laid_interval) where
  actual := valueActual
  bridge := Iff.rfl
  variation := ⟨@exists_not_laid_interval, valueConstant, value_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ value_rejected
  dependence := value_depends

def valueRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_not_laid_interval) (Realization valueSignature) Unit Unit where
  unitName := `D5.S3.Arith.Lattices.NullLegSums.exists_not_laid_interval.__information_unit
  realizationName := `Reg.D5.S3.Arith.Lattices.NullLegSums.valueFamily
  realizationSource := none
  generated := false
  arena := .source ⟨valueArena⟩
  objectArena := .source ⟨valueArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source valueArena ⟨valueFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize valueSignature (fun _ _ q => q)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.NullLegSums
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.Lattices.NullLegSums

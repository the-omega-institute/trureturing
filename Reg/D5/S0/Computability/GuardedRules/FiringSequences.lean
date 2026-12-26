import D5.S0.Computability.GuardedRules.FiringSequences
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of end states, capacities and maximal words of firing sequences. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.GuardedRules.FiringSequences

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S0.Computability.GuardedRules.Commutation
open _root_.D5.S0.Computability.GuardedRules.FiringSequences
open scoped Nat

universe u v

/-- One register holding the value one. -/
private noncomputable def one : PUnit.{u + 1} →₀ ℕ := Finsupp.single PUnit.unit 1

/-- The rule on one register that removes one. -/
private noncomputable def remove : Rule PUnit.{u + 1} := ⟨0, one⟩

private theorem one_ne_zero' : one.{u} ≠ 0 := by simp [one]

private theorem remove_enabled : maxFirings remove.{u} one ≠ maxFirings remove.{u} 0 := by
  have hd : remove.{u}.d ≠ 0 := one_ne_zero'
  have h := (maxFirings_eq_firingCount remove.{u}).2 ⟨fun i => by simp [remove], hd⟩
  rw [h, h, Ne, ENat.natCast_inj]
  have h1 : 1 ≤ firingCount remove.{u} one := (le_firingCount hd).2 fun i => by simp [remove]
  have h0 : ¬ 1 ≤ firingCount remove.{u} 0 := fun h => by
    simpa [remove, one] using (le_firingCount hd).1 h PUnit.unit
  omega

namespace RunOfFirable

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ I : Type u, Σ J : Type v, Σ _ : J → Rule I, List J)
    (fun p => p.1 →₀ ℕ) (fun p => p.1 →₀ ℕ)

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p s => run p.2.2.1 p.2.2.2 s) (fun e => nomatch e)

/-- Every state is sent to the zero state. -/
private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {I : Type u} {J : Type v} [DecidableEq J] {r : J → Rule I} {w : List J} {s : I →₀ ℕ}
    (_ : Firable r w s) (i : I),
      (R.readout () ⟨I, J, r, w⟩ s i : ℤ) = s i + ∑ᶠ j, (w.count j : ℤ) * (r j).disp i

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have h := law (I := PUnit) (J := PEmpty) (r := fun j => j.elim) (w := []) (s := one) trivial
    PUnit.unit
  simp [rejected, realize, one] at h

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  exact ⟨⟨PUnit.{u + 1}, PUnit.{v + 1}, fun _ => remove, []⟩, one, 0, one_ne_zero'⟩

noncomputable def source :
    Registration arena.{u,v} (type_of% @run_of_firable.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@run_of_firable, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_of_firable.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``run_of_firable "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p s => run p.2.2.1 p.2.2.2 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.FiringSequences
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RunOfFirable

namespace LeFiringCount

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ I : Type u, Rule I) (fun p => p.1 →₀ ℕ) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p s => firingCount p.2 s) (fun e => nomatch e)

/-- No state allows a firing. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {I : Type u} {r : Rule I} (_ : r.d ≠ 0) {s : I →₀ ℕ} {n : ℕ},
      n ≤ R.readout () ⟨I, r⟩ s ↔ ∀ i, n * r.d i ≤ s i

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (r := remove) one_ne_zero' (s := one) (n := 1)).2 fun i => by simp [remove]
  exact absurd h (by simp [rejected, realize])

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, remove⟩, one, 0, fun h => remove_enabled ?_⟩
  have h1 : firingCount remove.{u} one = firingCount remove.{u} 0 := h
  have h2 := (maxFirings_eq_firingCount remove.{u}).2 ⟨fun i => by simp [remove], one_ne_zero'⟩
  rw [h2, h2, h1]

noncomputable def source :
    Registration arena.{u} (type_of% @le_firingCount.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@le_firingCount, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@le_firingCount.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``le_firingCount "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p s => firingCount p.2 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.FiringSequences
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LeFiringCount

namespace MaxFiringsEq

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ I : Type u, Rule I) (fun p => p.1 →₀ ℕ) (fun _ => ℕ∞)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p s => maxFirings p.2 s) (fun e => nomatch e)

/-- Every rule can fire without end from every state. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {I : Type u} (r : Rule I),
      (∀ s, R.readout () ⟨I, r⟩ s = (firingCount r s : ℕ∞)) ↔ r.Reduced ∧ r.d ≠ 0

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law remove).2 ⟨fun i => by simp [remove], one_ne_zero'⟩ 0
  exact ENat.top_ne_natCast _ h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  exact ⟨⟨PUnit.{u + 1}, remove⟩, one, 0, remove_enabled⟩

noncomputable def source :
    Registration arena.{u} (type_of% @maxFirings_eq_firingCount.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@maxFirings_eq_firingCount, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@maxFirings_eq_firingCount.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``maxFirings_eq_firingCount "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p s => maxFirings p.2 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.FiringSequences
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MaxFiringsEq

namespace ExistsMaximal

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ I : Type u, Σ J : Type v, J → Rule I) (fun p => p.2.1) (fun p => Rule p.1)

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p j => p.2.2 j) (fun e => nomatch e)

/-- In the maximality clause every rule is replaced by the rule that is always enabled. -/
private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => ⟨0, 0⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {I : Type u} {J : Type v} (r : J → Rule I) (s : I →₀ ℕ),
      (∃ w, IsMaximalWord (R.readout () ⟨I, J, r⟩) s w) ∨ ∃ σ, IsInfiniteFiring r s σ

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  rcases law (I := PUnit) (J := PUnit) (fun _ => remove) 0 with ⟨w, h⟩ | ⟨σ, h⟩
  · exact h.2 PUnit.unit zero_le
  · simpa [remove, one] using (h 1).1 PUnit.unit

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, ULift.{v} Bool, fun b => if b.down then remove else ⟨0, 0⟩⟩,
    ⟨true⟩, ⟨false⟩, fun h => ?_⟩
  have h1 : remove.{u} = ⟨0, 0⟩ := h
  exact one_ne_zero' (congrArg Rule.d h1)

noncomputable def source :
    Registration arena.{u,v} (type_of% @exists_maximalWord_or_infiniteFiring.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_maximalWord_or_infiniteFiring, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_maximalWord_or_infiniteFiring.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``exists_maximalWord_or_infiniteFiring "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p j => p.2.2 j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.FiringSequences
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "body", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsMaximal

namespace FirableIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ I : Type u, Σ J : Type v, Σ _ : J → Rule I, (I →₀ ℕ))
    (fun p => p.2.1) (fun _ => ℕ∞)

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p j => maxFirings (p.2.2.1 j) p.2.2.2) (fun e => nomatch e)

/-- No rule has a bound on its number of firings. -/
private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {I : Type u} {J : Type v} [DecidableEq J] (r : J → Rule I),
      (∀ s w, Firable r w s ↔ ∀ j, (w.count j : ℕ∞) ≤ R.readout () ⟨I, J, r, s⟩ j) ↔
        Pairwise fun j t => ∀ i, (r j).disp i ≠ 0 → (r t).d i ≤ min ((r j).a i) ((r j).d i)

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have h := ((law (I := PUnit) (J := PUnit) fun _ => remove).2 (fun _ _ h => absurd rfl h) 0
    [PUnit.unit]).2 fun _ => le_top
  simpa [remove, one] using h.1 PUnit.unit

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, ULift.{v} Bool, fun b => if b.down then remove else ⟨0, 0⟩, 0⟩,
    ⟨true⟩, ⟨false⟩, fun h => ?_⟩
  have h1 : maxFirings remove.{u} 0 = maxFirings (⟨0, 0⟩ : Rule PUnit.{u + 1}) 0 := by
    simpa [actual, realize] using h
  simp [maxFirings, remove, one, Rule.disp] at h1

noncomputable def source :
    Registration arena.{u,v} (type_of% @firable_iff_count_le.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@firable_iff_count_le, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@firable_iff_count_le.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``firable_iff_count_le "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p j => maxFirings (p.2.2.1 j) p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.FiringSequences
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "arg", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FirableIff

namespace MaximalFiringSequences

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ I : Type u, Σ J : Type v, Σ _ : J → Rule I, (I →₀ ℕ))
    (fun p => List p.2.1) (fun p => p.1 →₀ ℕ)

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p w => run p.2.2.1 w p.2.2.2) (fun e => nomatch e)

/-- Every word is sent to the zero state. -/
private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {I : Type u} {J : Type v} {r : J → Rule I} [DecidableEq J]
    (_ : Pairwise fun j t => ∀ i, (r j).disp i ≠ 0 → (r t).d i ≤ min ((r j).a i) ((r j).d i))
    (s : I →₀ ℕ),
      (∑' j, maxFirings (r j) s ≠ ⊤ →
      (¬ ∃ σ, IsInfiniteFiring r s σ) ∧
      (∀ w, IsMaximalWord r s w ↔ ∀ j, (w.count j : ℕ∞) = maxFirings (r j) s) ∧
      {w | IsMaximalWord r s w}.ncard * ∏ᶠ j, (maxFirings (r j) s).toNat ! =
        (∑' j, maxFirings (r j) s).toNat ! ∧
      ∀ w, IsMaximalWord r s w → (w.length : ℕ∞) = ∑' j, maxFirings (r j) s ∧
        ∀ i, (R.readout () ⟨I, J, r, s⟩ w i : ℤ) =
          s i + ∑ᶠ j, ((maxFirings (r j) s).toNat : ℤ) * (r j).disp i) ∧
    (∑' j, maxFirings (r j) s = ⊤ →
      (∀ w, ¬ IsMaximalWord r s w) ∧ ∃ σ, IsInfiniteFiring r s σ)

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have h := ((law (I := PUnit) (J := PEmpty) (r := fun j => j.elim) (fun j => j.elim) one).1
    (by simp)).2.2.2 [] ⟨trivial, fun j => j.elim⟩
  have h1 := h.2 PUnit.unit
  simp [rejected, realize, one, finsum_of_isEmpty] at h1

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, PUnit.{v + 1}, fun _ => remove, one⟩, [], [PUnit.unit], fun h => ?_⟩
  have h1 : one.{u} = remove.{u}.T one := h
  have h2 := DFunLike.congr_fun h1 PUnit.unit
  simp [remove, Rule.T, one] at h2

noncomputable def source :
    Registration arena.{u,v} (type_of% @maximal_firing_sequences.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@maximal_firing_sequences, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@maximal_firing_sequences.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``maximal_firing_sequences "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p w => run p.2.2.1 w p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.FiringSequences
    definition := none
    coordinates := #[0, 1, 2, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "arg", "arg",
        "arg", "body", "body", "arg", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MaximalFiringSequences

end Reg.D5.S0.Computability.GuardedRules.FiringSequences

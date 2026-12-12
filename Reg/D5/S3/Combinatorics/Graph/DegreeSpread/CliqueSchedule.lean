import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.DegreeSpread.CliqueSchedule
import Reg.Support.SingleDependentReadout

/-! Retiring one distinct, already present vertex per step preserves the active width,
although the retirement schedule changes which vertices are active. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.DegreeSpread.CliqueSchedule.ActiveWidth

open CaroZarb.CliqueSchedule LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Σ _ : ℕ, Σ _ : ℕ, ℕ)
    (fun p => Fin p.1 → Fin p.2.1 ⊕ Fin p.1)
    (fun p => Finset (Fin p.2.1 ⊕ Fin p.1))

private def actual : Realization signature :=
  realize signature (fun _ p retire => activeBefore retire p.2.2) (fun e => nomatch e)

private def emptyReadout : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {L d : ℕ} (retire : Fin L → Fin d ⊕ Fin L),
    Function.Injective retire →
    (∀ (step i : Fin L), retire step = .inr i → i.val ≤ step.val) →
    ∀ cut : ℕ, (R.readout () ⟨L, ⟨d, cut⟩⟩ retire).card = d

private theorem emptyReadout_fails : ¬ arena.Law emptyReadout := by
  intro law
  let retire : Fin 1 → Fin 1 ⊕ Fin 1 := Sum.inr
  have hinj : Function.Injective retire := by
    intro step other h
    exact Sum.inr.inj h
  have hpresent (step i : Fin 1) (h : retire step = .inr i) : i.val ≤ step.val := by
    have hstep : step = i := Sum.inr.inj h
    exact le_of_eq (congrArg (fun j : Fin 1 => j.val) hstep.symm)
  have h := law (L := 1) (d := 1) retire hinj hpresent 1
  change (0 : ℕ) = 1 at h
  exact Nat.zero_ne_one h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let retireSeed : Fin 1 → Fin 1 ⊕ Fin 1 := fun _ => .inl 0
  let retireArrival : Fin 1 → Fin 1 ⊕ Fin 1 := Sum.inr
  let seed : Fin 1 ⊕ Fin 1 := .inl 0
  refine ⟨⟨1, ⟨1, 1⟩⟩, retireSeed, retireArrival, ?_⟩
  change activeBefore retireSeed 1 ≠ activeBefore retireArrival 1
  intro h
  have kept : seed ∈ activeBefore retireArrival 1 := by
    rw [activeBefore, Finset.mem_sdiff]
    refine ⟨Finset.inl_mem_disjSum.mpr (Finset.mem_univ _), ?_⟩
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    change Sum.inr i = Sum.inl (0 : Fin 1) at hi
    cases hi
  have removed : seed ∉ activeBefore retireSeed 1 := by
    rw [activeBefore, Finset.mem_sdiff]
    intro hmem
    apply hmem.2
    apply Finset.mem_image.mpr
    refine ⟨0, ?_, rfl⟩
    change (0 : Fin 1) ∈ Finset.univ.filter (fun i : Fin 1 => i.val < 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  rw [← h] at kept
  exact removed kept

def family : Registration arena (type_of% @card_activeBefore) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_activeBefore, emptyReadout, emptyReadout_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual emptyReadout emptyReadout_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@card_activeBefore) (Realization signature) Unit Unit where
  unitName := `CaroZarb.CliqueSchedule.card_activeBefore.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.DegreeSpread.CliqueSchedule.ActiveWidth.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p retire => activeBefore retire p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DegreeSpread.CliqueSchedule
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.DegreeSpread.CliqueSchedule.ActiveWidth

import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation
open _root_.D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation

universe u
noncomputable section

private abbrev Probe := ULift.{u} (Fin 2)
private def probeGraph : SimpleGraph (Probe.{u}) := ⊥

private def other (v : Probe.{u}) : Probe.{u} :=
  if v = ⟨0⟩ then ⟨1⟩ else ⟨0⟩

private theorem ne_other (v : Probe.{u}) : v ≠ other v := by
  by_cases h : v = ⟨0⟩
  · subst v
    simp [other]
  · simp [other, h]

private def probeCop : CopStrategy (ordinary (probeGraph.{u})) where
  start := ⟨0⟩
  turn _ p := ⟨p.pursuer, Or.inl rfl⟩

private def probeRobber : RobberStrategy (probeGraph.{u}) where
  start := other
  turn _ p _ := ⟨p.robber, Or.inl rfl⟩

private theorem probe_survives (C : CopStrategy (ordinary (probeGraph.{u}))) :
    play C probeRobber 1 = some (⟨C.start, other C.start⟩, [⟨C.start, other C.start⟩]) := by
  have hs : play C probeRobber 0 = some (⟨C.start, other C.start⟩, []) := rfl
  have hd : (C.turn [] ⟨C.start, other C.start⟩).val = C.start := by
    rcases (C.turn [] ⟨C.start, other C.start⟩).property with he | he
    · exact he.symm
    · exact False.elim he
  have h := play_succ_of_survives hs (hd.trans_ne (ne_other C.start))
  simpa only [hd, probeRobber] using h

private theorem one_role_sensitive {A : Arena} (actual rejected : Realization A.signature)
    (role : A.signature.Role = Unit) (anchor : A.signature.Anchor = Empty)
    (h : ¬ A.Law rejected) : Sensitivity A actual := by
  rcases A with ⟨⟨Params, State, Role, finiteRole, nonemptyRole, Output, Anchor, finiteAnchor⟩, Law⟩
  cases role
  cases anchor
  refine ⟨fun i => ⟨rejected, fun j hji => (hji (Subsingleton.elim j i)).elim, ?_, h⟩,
    fun a => nomatch a⟩
  funext a
  exact nomatch a

abbrev PlayParams :=
  Σ V : Type u, Σ G : SimpleGraph V, Σ P : PursuitRule V, Σ _ : CopStrategy P, RobberStrategy G

abbrev playSignature : Signature where
  Params := PlayParams.{u}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Option (History p.1)
  Anchor := Empty
  finiteAnchor := inferInstance

def actualPlay : Realization playSignature.{u} :=
  realize playSignature (fun _ p n => play p.2.2.2.1 p.2.2.2.2 n) (fun a => nomatch a)

def badPlay : Realization playSignature.{u} :=
  realize playSignature (fun _ _ _ => none) (fun a => nomatch a)

abbrev playArena : Arena where
  signature := playSignature.{u}
  Law r := ∀ {V : Type u} {G : SimpleGraph V} {P : PursuitRule V} {C : CopStrategy P}
    {R : RobberStrategy G} {n : ℕ} {p : Position V} {past : List (Position V)},
    play C R n = some (p, past) → (C.turn past p).val ≠ p.robber →
    r.readout () ⟨V, G, P, C, R⟩ (n + 1) =
      some (⟨(C.turn past p).val, (R.turn past p (C.turn past p).val).val⟩, p :: past)

private theorem bad_play : ¬ playArena.{u}.Law badPlay.{u} := by
  intro h
  have h' := h (C := probeCop.{u}) (R := probeRobber.{u}) (n := 0)
    (p := ⟨probeCop.start, other probeCop.start⟩) (past := []) rfl (ne_other probeCop.start)
  change none = some _ at h'
  cases h'

private theorem play_depends : ObservationalDependence playSignature.{u} actualPlay.{u} := by
  rintro ⟨⟩
  refine ⟨⟨Probe, probeGraph, ordinary probeGraph, probeCop, probeRobber⟩, 0, 1, ?_⟩
  change play probeCop.{u} probeRobber 0 ≠ play probeCop probeRobber 1
  rw [probe_survives]
  intro h
  have hh := congrArg Prod.snd (Option.some.inj h)
  change [] = [_] at hh
  cases hh

def playEvidence : Registration playArena.{u} (type_of% (@play_succ_of_survives.{u})) where
  actual := actualPlay
  bridge := Iff.rfl
  variation := ⟨@play_succ_of_survives.{u}, badPlay, bad_play⟩
  sensitivity := one_role_sensitive _ _ rfl rfl bad_play
  dependence := play_depends

def playRegistration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@play_succ_of_survives.{u}) (Realization playSignature.{u}) Unit Unit where
  unitName := Lean.Name.str ``play_succ_of_survives "__information_unit"
  realizationName := ``playEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨playArena.{u}⟩
  objectArena := .source ⟨playArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source playArena.{u} ⟨playEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize playSignature (fun _ p n => play p.2.2.2.1 p.2.2.2.2 n) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation

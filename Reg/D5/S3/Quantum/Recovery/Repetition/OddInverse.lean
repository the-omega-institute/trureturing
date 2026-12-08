import Reg.Support.DependentFamily
import Reg.D5.S3.Quantum.Recovery.Repetition.OddRound
import D5.S3.Quantum.Recovery.Repetition.OddInverse

/-! Source-bound readouts for the odd repetition syndrome inverse. -/

noncomputable section
open scoped Matrix BigOperators
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Recovery.Repetition
open OddRound InverseCompatibility
open OddInverse OddSyndromeLaw
open Reg.D5.S3.Quantum.Recovery.Repetition.OddRound

namespace Reg.D5.S3.Quantum.Recovery.Repetition.OddInverse

abbrev signature := readoutSignature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ x => x) (fun e _ => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e _ => nomatch e)

private theorem dependence : ObservationalDependence signature actual :=
  fun _ => ⟨(), 0, 1, by simp [actual, realize]⟩

private theorem sparse_witness : SparseChannel 1 0 0 (1 / 4) := by
  norm_num [SparseChannel, tie]

private theorem negative_bias {r : ℕ} {a κ : ℝ} : ¬ SparseChannel r a (-1) κ := by
  intro h
  have hn : 0 ≤ 2 * tie r * Real.sqrt a := by unfold tie; positivity
  linarith [h.2.1.1]

private def fair : Syndrome 1 → ℝ := fun _ => (2 : ℝ)⁻¹ ^ (2 * 1)

private theorem pair_fair (i j : Fin (2 * 1 + 1)) (h : i ≠ j) : pairMoment fair i j = 0 := by
  simpa using ((syndrome_law_iff fair (fun _ => 0)).1 uniform_syndrome.symm).1 i j h

namespace TriangleReadout

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r : ℕ} {m : PairData r} {i j k : Fin (2 * r + 1)}
      (_ : Triangle m i j k) (τ κ : ℝ),
    PairChannel m τ κ ↔
      let x := reconstructed m i j k
      Factors m x ∧ R.readout () () τ = majority x ∧ (κ = radius x ∨ κ = -radius x)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let m : PairData 1 := fun _ _ => 1
  have ht : Triangle m 0 1 2 := by norm_num [Triangle, m]
  have hx : reconstructed m 0 1 2 = fun _ => 1 := by
    funext i
    simp [reconstructed, m]
  have hfactor : Factors m (reconstructed m 0 1 2) := by
    simp [hx, Factors, m]
  let x := reconstructed m 0 1 2
  have hc : PairChannel m (majority x) (radius x) :=
    (positive_triangle_channel_iff ht _ _).2 ⟨hfactor, rfl, Or.inl rfl⟩
  have h' := ((h ht _ _).1 hc).2.1
  change -1 = majority x at h'
  have hmaj : majority x = 1 := by
    change majority (reconstructed m 0 1 2) = 1
    rw [hx]
    have he (E : Representative 1) : weight (fun _ => 1) E.valᶜ = 0 := by
      obtain ⟨i, hi⟩ : E.valᶜ.Nonempty := by
        apply Finset.card_pos.mp
        have := E.property
        simp [Finset.card_compl]
        omega
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    have hd (E : Representative 1) :
        weight (fun _ => 1) E.val = if E = ⟨∅, by simp⟩ then 1 else 0 := by
      split
      · rename_i hE
        subst E
        norm_num [weight]
      · rename_i hE
        obtain ⟨i, hi⟩ : E.val.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr fun h => hE (Subtype.ext h)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hi]
    simp [majority, he, hd]
  linarith

def source : Registration arena (type_of% (@positive_triangle_channel_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨(@positive_triangle_channel_iff), rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Quantum.Recovery.Repetition.OddInverse.positive_triangle_channel_iff)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddInverse.TriangleReadout.unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddInverse.TriangleReadout.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e _ => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddInverse
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end TriangleReadout

namespace SparseReadout

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r : ℕ} {m : PairData r} {i j : Fin (2 * r + 1)}
      {a : ℝ} (_ : Sparse m i j a) (τ κ : ℝ),
    PairChannel m τ κ ↔ SparseChannel r a (R.readout () () τ) κ

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let m : PairData 1 := fun _ _ => 0
  have hm : Sparse m 0 1 0 := by simp [Sparse, m]
  exact negative_bias ((h hm 0 (1 / 4)).1 ((sparse_channel_iff hm _ _).2 sparse_witness))

def source : Registration arena (type_of% (@sparse_channel_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨(@sparse_channel_iff), rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Quantum.Recovery.Repetition.OddInverse.sparse_channel_iff)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddInverse.SparseReadout.unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddInverse.SparseReadout.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e _ => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddInverse
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end SparseReadout

namespace UniformReadout

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r : ℕ} (_ : 1 ≤ r) (τ κ : ℝ),
    (∃ θ, Angles θ ∧
      (fun _ : Syndrome r => (2 : ℝ)⁻¹ ^ (2 * r)) = syndromeLaw (fun j => Real.cos (θ j)) ∧
      ∀ ρ, decodedRound θ ρ = normalChannel τ κ ρ) ↔
      SparseChannel r 0 (R.readout () () τ) κ

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact negative_bias ((h (r := 1) (by decide) 0 (1 / 4)).1
    ((uniform_channel_iff (r := 1) (by decide) _ _).2 sparse_witness))

def source : Registration arena (type_of% (@uniform_channel_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨(@uniform_channel_iff), rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Quantum.Recovery.Repetition.OddInverse.uniform_channel_iff)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddInverse.UniformReadout.unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddInverse.UniformReadout.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e _ => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddInverse
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end UniformReadout

namespace LawReadout

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r : ℕ} (_ : 1 ≤ r) (μ : Syndrome r → ℝ) (τ κ : ℝ),
    (∃ θ, Angles θ ∧ μ = syndromeLaw (fun j => Real.cos (θ j)) ∧
      ∀ ρ, decodedRound θ ρ = normalChannel τ κ ρ) ↔
      CharacterIdentities μ ∧ ChannelCases (pairMoment μ) (R.readout () () τ) κ

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h' := (h (r := 1) (by decide) fair 0 (1 / 4)).1
    ((uniform_channel_iff (r := 1) (by decide) _ _).2 sparse_witness)
  change CharacterIdentities fair ∧ ChannelCases (pairMoment fair) (-1) (1 / 4) at h'
  rcases h'.2 with ⟨i, j, k, ⟨hij, _, _, hp, _, _⟩, _⟩ | ⟨i, j, a, _, hs⟩
  · rw [pair_fair i j hij] at hp
    exact (lt_irrefl 0) hp
  · exact negative_bias hs

def source : Registration arena (type_of% (@syndrome_channel_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨(@syndrome_channel_iff), rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Quantum.Recovery.Repetition.OddInverse.syndrome_channel_iff)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddInverse.LawReadout.unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddInverse.LawReadout.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e _ => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddInverse
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end LawReadout

end Reg.D5.S3.Quantum.Recovery.Repetition.OddInverse

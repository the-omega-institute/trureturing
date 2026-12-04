import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixLoss
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixLoss

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset
open scoped BigOperators Classical

noncomputable section

namespace LiveLoss

abbrev Params := Σ n : ℕ, Finset (Ambient n)

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Params (fun p => Ambient p.1 → ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p loss => ∑ u ∈ p.2, loss u) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (L B : Finset (Ambient n))
      (_hL : 28 ≤ L.card) (_hlow : ∀ u ∈ L, B.card - shiftCount B u ≤ 25)
      (_hr : B.card % 81 = 26 ∨ B.card % 81 = 55),
    26 * (L.card - 26) ≤ R.readout () ⟨n, L⟩ (fun u => B.card - shiftCount B u)

private def plane : Finset (Ambient 4) := univ.filter fun x => x 3 = 0

private def transverse : Ambient 4 := fun i => if i = 3 then 1 else 0

private def directions : Finset (Ambient 4) := insert transverse plane

private def sample : Finset (Ambient 4) :=
  insert transverse (plane \ {![1, 0, 0, 0], ![2, 0, 0, 0]})

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem directions_size : directions.card = 28 := by decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem sample_size : sample.card = 26 := by decide +kernel

private theorem sample_low : ∀ u ∈ directions, sample.card - shiftCount sample u ≤ 25 := by
  intro u hu
  rw [sample_size]
  suffices 0 < shiftCount sample u by omega
  rw [shiftCount, Finset.card_pos]
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact ⟨0, Finset.mem_filter.mpr ⟨by decide +kernel, by simpa only [add_zero, sample] using
      (Finset.mem_insert_self transverse (plane \ {![1, 0, 0, 0], ![2, 0, 0, 0]}))⟩⟩
  · have hlast : u 3 = 0 := (Finset.mem_filter.mp hu).2
    let D := plane \ {![1, 0, 0, 0], ![2, 0, 0, 0]}
    have hD : D.card = 25 := by decide +kernel
    let T := D.map (Equiv.addLeft u).toEmbedding
    have hT : T.card = 25 := by simp [T, hD]
    have hplane : (T ∪ D) ⊆ plane := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
        have hb' : b 3 = 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hlast, hb']⟩
      · exact (Finset.mem_sdiff.mp hx).1
    have hplane_card : plane.card = 27 := by decide +kernel
    have hs := Finset.card_le_card hplane
    rw [hplane_card] at hs
    have hsum := Finset.card_union_add_card_inter T D
    rw [hD, hT] at hsum
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (T ∩ D).card by omega)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).1
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hb,
      Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).2⟩⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 4 directions sample (by rw [directions_size]) sample_low
    (Or.inl (by rw [sample_size]))
  change 26 * (directions.card - 26) ≤ 0 at bad
  rw [directions_size] at bad
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, {0}⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  change (∑ u ∈ ({0} : Finset (Ambient 0)), (fun _ : Ambient 0 => 0) u) ≠
    ∑ u ∈ ({0} : Finset (Ambient 0)), (fun _ : Ambient 0 => 1) u
  simp

def family : Registration arena (type_of% (@low_loss26)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@low_loss26, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@low_loss26) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.low_loss26.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixLoss.LiveLoss.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p loss => ∑ u ∈ p.2, loss u)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixLoss
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LiveLoss

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixLoss

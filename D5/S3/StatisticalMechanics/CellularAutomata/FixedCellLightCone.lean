/- GID: D5/S3/StatisticalMechanics/CellularAutomata/FixedCellLightCone
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/FixedCellLightCone
   mirror-E: none(waiver:symbolic-finite-propagation)
   anchors: []
   utility: none
   digest: A private rewrite has a two-tick delay before its influence can travel along mixer edges. -/

import D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction
import Mathlib.Data.Set.Defs
import Mathlib.Logic.Function.Iterate

namespace FixedCellLightCone

open FixedCellReconstruction
open Function

set_option autoImplicit false

private theorem foldl_agree_outside {Site : Type} (phase : Control ≃ Control)
    (mix : (Site → Frame) → Site → Frame) (reads : Site → Site → Prop)
    (locality : ∀ i (a b : Site → Frame), (∀ j, reads i j → a j = b j) → mix a i = mix b i)
    (rewrites : List (Site → Control)) (w w' : World Site) (support : Set Site)
    (agrees : ∀ i, i ∉ support → w i = w' i) :
    let expand (s : Set Site) : Set Site := {i | i ∈ s ∨ ∃ j, reads i j ∧ j ∈ s}
    ∀ i, i ∉ (expand^[rewrites.length]) support →
      rewrites.foldl (fun state δ => worldStep phase mix δ state) w i =
        rewrites.foldl (fun state δ => worldStep phase mix δ state) w' i := by
  dsimp only
  induction rewrites generalizing w w' support with
  | nil => exact agrees
  | cons δ rewrites ih =>
    rw [List.length_cons, iterate_succ_apply]
    apply ih
    intro i outside
    have hCell := agrees i (fun h => outside (Or.inl h))
    have hField := locality i (fun j => current (w j)) (fun j => current (w' j)) (by
      intro j hr
      exact congrArg current (agrees j (fun h => outside (Or.inr ⟨j, hr, h⟩))))
    simp only [worldStep, hCell, hField]

/-- Two runs from one world use different first rewrites and then the same schedule.
Past and current frames agree at tick one. At tick two a possible disagreement is confined to
sites where the first rewrites differ. Each remaining tick can add only sites reading one of the
previously affected sites. -/
theorem initial_rewrite_light_cone {Site : Type} (phase : Control ≃ Control)
    (mix : (Site → Frame) → Site → Frame) (reads : Site → Site → Prop)
    (locality : ∀ i (a b : Site → Frame), (∀ j, reads i j → a j = b j) → mix a i = mix b i)
    (initial : World Site) (δ δ' shared : Site → Control) :
    let first := worldStep phase mix δ initial
    let first' := worldStep phase mix δ' initial
    let changed : Set Site := {i | δ i ≠ δ' i}
    let expand (s : Set Site) : Set Site := {i | i ∈ s ∨ ∃ j, reads i j ∧ j ∈ s}
    (∀ i, past (first i) = past (first' i) ∧ current (first i) = current (first' i)) ∧
      ∀ (rest : List (Site → Control)) (i : Site), i ∉ (expand^[rest.length]) changed →
        rest.foldl (fun state rewrite => worldStep phase mix rewrite state)
            (worldStep phase mix shared first) i =
          rest.foldl (fun state rewrite => worldStep phase mix rewrite state)
            (worldStep phase mix shared first') i := by
  dsimp only
  have publicAgreement : ∀ i, past (worldStep phase mix δ initial i) =
      past (worldStep phase mix δ' initial i) ∧
      current (worldStep phase mix δ initial i) = current (worldStep phase mix δ' initial i) :=
    fun _ => ⟨rfl, rfl⟩
  refine ⟨publicAgreement, fun rest => foldl_agree_outside phase mix reads locality rest _ _ _ ?_⟩
  intro i outside
  have sameRewrite : δ i = δ' i := Classical.not_not.mp outside
  have sameCell : worldStep phase mix δ initial i = worldStep phase mix δ' initial i := by
    unfold worldStep
    rw [sameRewrite]
  have sameOldFrame : (fun j => current (worldStep phase mix δ initial j)) =
      (fun j => current (worldStep phase mix δ' initial j)) :=
    funext (fun j => (publicAgreement j).2)
  change cellStep phase (mix (fun j => current (worldStep phase mix δ initial j)) i)
      (shared i) (worldStep phase mix δ initial i) =
    cellStep phase (mix (fun j => current (worldStep phase mix δ' initial j)) i)
      (shared i) (worldStep phase mix δ' initial i)
  rw [sameOldFrame, sameCell]

end FixedCellLightCone

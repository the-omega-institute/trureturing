import D5.S3.Combinatorics.Polycubes.ThresholdThirteenAxisRows
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The column-change observation for the thirteen-axis obstruction with a common core. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdThirteenAxisRows

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers
open _root_.D5.S3.Combinatorics.Polycubes.ThresholdThirteenAxisRows
open LeanInformationAudit

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Finset (Fin n)) (fun _ => ℕ)

private def actualReadout : Realization signature :=
  realize signature (fun _ _ indices => indices.card) (fun e => nomatch e)

private def relaxedReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {n : ℕ} {w : Fin 13 → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin 13))
    (_ : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    {A B C D : Finset (Fin 13)} {g t x : Fin 13}
    (_ : minimalWinner w q A) (_ : minimalWinner w q B)
    (_ : minimalWinner w q C) (_ : minimalWinner w q D)
    (_ : B ∩ D = {g}) (_ : B ∪ D = univ) (_ : A ∩ C = {g,t,x})
    (_ : g ≠ t) (_ : g ≠ x) (_ : t ≠ x)
    (_ : A.card + C.card = 10) (_ : B.card % 2 ≠ A.card % 2)
    (_ : ∀ U V, minimalWinner w q U → minimalWinner w q V → 16 ≤ carrierCost 3 U V), False

private def weights : Fin 13 → ℕ := ![5,5,1,1,2,2,2,2,2,2,2,2,20]
private def core : Fin 13 := 12
private def A : Finset (Fin 13) := {0,1,5,6,12}
private def B : Finset (Fin 13) := {0,1,2,3,4,12}
private def C : Finset (Fin 13) := {0,1,7,8,12}
private def D : Finset (Fin 13) := {5,6,7,8,9,10,11,12}

local instance (S : Finset (Fin 13)) : Decidable (minimalWinner weights 34 S) := by
  unfold minimalWinner winning
  infer_instance

private theorem fromQuota {S : Finset (Fin 13)} (exactQuota : ∑ i ∈ S, weights i = 34) :
    minimalWinner weights 34 S := by
  have positive : ∀ i : Fin 13, 0 < weights i := by decide +kernel
  refine ⟨by unfold winning; omega, ?_⟩
  intro T proper win
  obtain ⟨i,iS,iT⟩ : ∃ i ∈ S, i ∉ T := by
    by_contra! all
    exact proper.ne (subset_antisymm proper.subset all)
  have larger : insert i T ⊆ S := insert_subset_iff.mpr ⟨iS,proper.subset⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f := weights) larger (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert iT] at bound
  have pos := positive i
  unfold winning at win
  omega

private theorem mA : minimalWinner weights 34 A := fromQuota (by decide +kernel)
private theorem mB : minimalWinner weights 34 B := fromQuota (by decide +kernel)
private theorem mC : minimalWinner weights 34 C := fromQuota (by decide +kernel)
private theorem mD : minimalWinner weights 34 D := fromQuota (by decide +kernel)

private theorem containsCore {S : Finset (Fin 13)} (wins : winning weights 34 S) : core ∈ S := by
  by_contra away
  have total : (∑ i : Fin 13, weights i) = 48 := by decide +kernel
  have large : weights core = 20 := by decide +kernel
  have upper := sum_le_sum_of_subset_of_nonneg (f := weights) (subset_univ (insert core S))
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert away,total,large] at upper
  unfold winning at wins
  omega

private theorem smallRow {S : Finset (Fin 13)} (wins : winning weights 34 S) :
    5 ≤ S.card ∧ (S.card ≤ 6 → 0 ∈ S ∧ 1 ∈ S) := by
  have covered := containsCore wins
  have large : weights core = 20 := by decide +kernel
  have offset : ∑ i ∈ S.erase core, weights i ≥ 14 := by
    have split := sum_erase_add S weights covered
    unfold winning at wins
    omega
  have regular : ∀ i : Fin 13, i ≠ core → i ≠ 0 → i ≠ 1 → weights i ≤ 2 := by decide +kernel
  have top : ∀ i : Fin 13, i ≠ core → weights i ≤ 5 := by decide +kernel
  have heavyPair : 0 ∈ S ∧ 1 ∈ S ∨ (∑ i ∈ S.erase core, weights i) ≤ 5 + 2*((S.erase core).card-1) := by
    by_cases both : 0 ∈ S ∧ 1 ∈ S
    · exact Or.inl both
    · right
      let T := S.erase core
      have boundMissing (x y : Fin 13) (bothCases : ∀ i : Fin 13, i ≠ x → i ≠ y → i ≠ 0 ∧ i ≠ 1)
          (outside : y ∉ T) : (∑ i ∈ T, weights i) ≤ 5 + 2*(T.card-1) := by
        by_cases onT : x ∈ T
        · have sum := sum_erase_add T weights onT
          have cap : ∑ i ∈ T.erase x, weights i ≤ 2*(T.erase x).card := by
            simpa [Nat.mul_comm] using
              (sum_le_sum (f := weights) (g := fun _ => 2)
                (fun i hi => by
                  obtain ⟨xNe,hi⟩ := mem_erase.mp hi
                  have yNe : i ≠ y := fun eq => outside (eq ▸ hi)
                  exact regular i (ne_of_mem_erase hi) (bothCases i xNe yNe).1 (bothCases i xNe yNe).2))
          rw [card_erase_of_mem onT] at cap
          have hi := top x (ne_of_mem_erase onT)
          omega
        · have cap : ∑ i ∈ T, weights i ≤ 2*T.card := by
            simpa [Nat.mul_comm] using
              (sum_le_sum (f := weights) (g := fun _ => 2)
                (fun i hi => by
                  have xNe : i ≠ x := fun eq => onT (eq ▸ hi)
                  have yNe : i ≠ y := fun eq => outside (eq ▸ hi)
                  exact regular i (ne_of_mem_erase hi) (bothCases i xNe yNe).1 (bothCases i xNe yNe).2))
          omega
      by_cases atZero : 0 ∈ S
      · exact boundMissing 0 1 (fun _ a b => ⟨a,b⟩) (fun h => both ⟨atZero,mem_of_mem_erase h⟩)
      · exact boundMissing 1 0 (fun _ a b => ⟨b,a⟩) (fun h => atZero (mem_of_mem_erase h))
  have enough : 4 ≤ (S.erase core).card := by
    rcases heavyPair with heavy | max
    · have i0 : (0 : Fin 13) ∈ S.erase core := mem_erase.mpr ⟨by decide,heavy.1⟩
      have i1 : (1 : Fin 13) ∈ S.erase core := mem_erase.mpr ⟨by decide,heavy.2⟩
      have pos1 : (1 : Fin 13) ∈ (S.erase core).erase 0 := mem_erase.mpr ⟨by decide,i1⟩
      have sum0 := sum_erase_add (S.erase core) weights i0
      have sum1 := sum_erase_add ((S.erase core).erase 0) weights pos1
      have rest : ∑ i ∈ ((S.erase core).erase 0).erase 1, weights i ≤
          2 * (((S.erase core).erase 0).erase 1).card := by
        simpa [Nat.mul_comm] using (sum_le_sum (f := weights) (g := fun _ => 2)
          (fun i hi => regular i (ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hi)))
            (ne_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi)))
      have w0 : weights 0 = 5 := by decide +kernel
      have w1 : weights 1 = 5 := by decide +kernel
      rw [card_erase_of_mem pos1,card_erase_of_mem i0] at rest
      omega
    · omega
  rw [card_erase_of_mem covered] at enough
  refine ⟨by omega, fun bound => ?_⟩
  rcases heavyPair with heavy | sum
  · exact heavy
  · rw [card_erase_of_mem covered] at sum
    omega

private theorem pairMinimum {S T : Finset (Fin 13)}
    (sWin : winning weights 34 S) (tWin : winning weights 34 T) : 16 ≤ carrierCost 3 S T := by
  obtain ⟨sSize,sHeavy⟩ := smallRow sWin
  obtain ⟨tSize,tHeavy⟩ := smallRow tWin
  have shared : core ∈ S ∩ T := mem_inter.mpr ⟨containsCore sWin,containsCore tWin⟩
  have nonempty := card_pos.mpr ⟨core,shared⟩
  have size := card_union_add_card_inter S T
  by_cases exactlyOne : (S ∩ T).card = 1
  · have eq : S ∩ T = {core} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr shared) (by simp [exactlyOne])).symm
    have total : (∑ i : Fin 13, weights i) = 48 := by decide +kernel
    have wCore : weights core = 20 := by decide +kernel
    have positive : ∀ i : Fin 13, 0 < weights i := by decide +kernel
    have sum := sum_union_inter (s₁ := S) (s₂ := T) (f := weights)
    rw [eq,sum_singleton,wCore] at sum
    have full : S ∪ T = univ := by
      apply eq_univ_of_forall
      intro i
      by_contra away
      have upper := sum_le_sum_of_subset_of_nonneg (f := weights) (subset_univ (insert i (S ∪ T)))
        (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert away,total] at upper
      have pos := positive i
      unfold winning at sWin tWin
      omega
    simp [carrierCost,exactlyOne,full]
  · unfold carrierCost
    by_cases enough : 12 ≤ S.card + T.card
    · omega
    · obtain ⟨s0,s1⟩ := sHeavy (by omega)
      obtain ⟨t0,t1⟩ := tHeavy (by omega)
      have sub : ({0,1,core} : Finset (Fin 13)) ⊆ S ∩ T := by
        simp [insert_subset_iff,s0,s1,t0,t1,containsCore sWin,containsCore tWin]
      have three : ({0,1,core} : Finset (Fin 13)).card = 3 := by decide +kernel
      have count := card_le_card sub
      omega

private lemma relaxed_listing :
    ∃ (n : ℕ) (rows : Fin (n + 1) → Finset (Fin 13)),
      ∀ S, minimalWinner weights 34 S ↔ ∃ i, rows i = S := by
  classical
  let Winning := {S : Finset (Fin 13) // minimalWinner weights 34 S}
  let _ : Nonempty Winning := ⟨⟨A, mA⟩⟩
  have card_pos := Fintype.card_pos (α := Winning)
  let n := Fintype.card Winning - 1
  have size : n + 1 = Fintype.card Winning := by dsimp [n]; omega
  let e : Fin (n + 1) ≃ Winning := (finCongr size).trans (Fintype.equivFin Winning).symm
  refine ⟨n, fun i => (e i).val, fun S => ⟨?_, ?_⟩⟩
  · intro win
    obtain ⟨i,hi⟩ := e.surjective ⟨S,win⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (e i).property

private theorem observation_matches_source
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    arena.Law T ↔ (type_of% @thirteen_axis_four_private_axes_excluded) := by
  simp only [observe]

private theorem rejects_relaxed_readout : ¬ arena.Law relaxedReadout := by
  intro law
  obtain ⟨n, rows, complete⟩ := relaxed_listing
  exact law rows complete (fun _ => Nat.zero_le _)
    (A := A) (B := B) (C := C) (D := D) (g := core) (t := 0) (x := 1)
    mA mB mC mD
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (fun _ _ mS mT => pairMinimum mS.1 mT.1)

def columnChanges : Registration arena (type_of% @thirteen_axis_four_private_axes_excluded) where
  actual := actualReadout
  bridge := (observation_matches_source actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(observation_matches_source actualReadout (fun _ _ => rfl)).mpr
    (@thirteen_axis_four_private_axes_excluded), relaxedReadout, rejects_relaxed_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_relaxed_readout
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def changeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@thirteen_axis_four_private_axes_excluded) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdThirteenAxisRows.thirteen_axis_four_private_axes_excluded
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdThirteenAxisRows.columnChanges
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨columnChanges⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ indices => indices.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdThirteenAxisRows
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdThirteenAxisRows

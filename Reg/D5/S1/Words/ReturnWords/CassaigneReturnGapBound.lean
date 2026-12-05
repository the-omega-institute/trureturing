import D5.S1.Words.ReturnWords.CassaigneReturnGapBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

open _root_.D5.S1.Words.Complexity
open _root_.D5.S1.Words.ReturnWords.CassaigneReturnGapBound
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S1.Words.ReturnWords.CassaigneReturnGapBound

universe u

abbrev Params := Σ A : Type u, ℕ → A

abbrev signature : Signature where
  Params := Params.{u}
  State _ := Nat
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, word⟩ n => maxGap word n) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R :=
    ∀ {A : Type u} (word : ℕ → A), UniformlyRecurrent word → ∀ n : ℕ,
      recurrenceFunction word n = (↑(n + R.readout () ⟨A, word⟩ n - 1) : ℕ∞)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro bad
  let word : ℕ → ULift.{u} Unit := fun _ => ⟨()⟩
  have hu : UniformlyRecurrent word := fun n => ⟨n, fun i s => ⟨s, le_rfl, le_rfl, rfl⟩⟩
  have h := bad word hu 1
  change recurrenceFunction word 1 = 0 at h
  have low : (1 : ℕ∞) ≤ recurrenceFunction word 1 := by
    apply le_sInf
    rintro _ ⟨L, rfl, hL⟩
    obtain ⟨t, _, ht, _⟩ := hL 0 0
    have h1 : 1 ≤ L := by omega
    exact_mod_cast h1
  rw [h] at low
  exact (not_le_of_gt (show (0 : ℕ∞) < 1 by decide)) low

private theorem gap_zero_length {A : Type u} (word : ℕ → A) :
    maxGap word 0 = 1 := by
  have eq0 (i j : ℕ) : wordFactor word 0 i = wordFactor word 0 j :=
    funext fun k => Fin.elim0 k
  have hc : Consecutive word 0 0 1 := ⟨by omega, eq0 0 1, by intro k h₁ h₂; omega⟩
  let S := {d | ∃ i j, Consecutive word 0 i j ∧ d = j - i}
  have hi : 1 ∈ S := ⟨0, 1, hc, rfl⟩
  have ub : ∀ d ∈ S, d ≤ 1 := by
    rintro d ⟨i,j,h,d_eq⟩
    have hlt := h.1
    have hm : j ≤ i+1 := by
      by_contra! hh
      exact h.2.2 (i+1) (by omega) hh (eq0 _ _)
    omega
  exact le_antisymm (csSup_le ⟨1,hi⟩ ub) (le_csSup ⟨1,ub⟩ hi)

private theorem gap_alt_one : 2 ≤ maxGap (fun n => (⟨n % 2⟩ : ULift.{u} ℕ)) 1 := by
  let word : ℕ → ULift.{u} ℕ := fun n => ⟨n % 2⟩
  have aligned (i j : ℕ) (he : wordFactor word 1 i = wordFactor word 1 j) :
      i % 2 = j % 2 := by
    have h := congrArg ULift.down (congrFun he (0 : Fin 1))
    simpa [wordFactor, word] using h
  change 2 ≤ maxGap word 1
  apply le_csSup
  · refine ⟨2, ?_⟩
    rintro d ⟨i,j,h,hz⟩
    have hj : j ≤ i+2 := by
      by_contra! hh
      apply h.2.2 (i+2) (by omega) hh
      funext k
      change word (i+2+k.val) = word (i+k.val)
      apply ULift.ext
      dsimp [word]
      omega
    omega
  · refine ⟨0,2,⟨by omega,?_ ,?_⟩,rfl⟩
    · funext k
      change word (0+k.val) = word (2+k.val)
      apply ULift.ext
      dsimp [word]
      omega
    · intro k hk hk' he
      have := aligned _ _ he
      omega

noncomputable def recurrenceFamily :
    Registration arena.{u} (type_of% (@recurrenceFunction_eq.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨recurrenceFunction_eq, rejected, rejected_law⟩
  sensitivity := by
    refine ⟨?_, fun e => nomatch e⟩
    intro i
    refine ⟨rejected, ?_, rfl, rejected_law⟩
    exact fun j hj => (hj (Subsingleton.elim j i)).elim
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} ℕ, fun n => ⟨n % 2⟩⟩, 0, 1, ?_⟩
    change maxGap (fun n => (⟨n % 2⟩ : ULift.{u} ℕ)) 0 ≠ maxGap _ 1
    rw [gap_zero_length]
    have h := gap_alt_one.{u}
    omega

open LeanInformationAudit in
noncomputable def recurrenceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@recurrenceFunction_eq.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `D5.S1.Words.ReturnWords.CassaigneReturnGapBound.recurrenceFunction_eq.__information_unit
  realizationName := `Reg.D5.S1.Words.ReturnWords.CassaigneReturnGapBound.recurrenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨recurrenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ⟨_, word⟩ n => maxGap word n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.ReturnWords.CassaigneReturnGapBound
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]
}

#print axioms recurrenceRegistration

end Reg.D5.S1.Words.ReturnWords.CassaigneReturnGapBound

import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Permutation.Cayley.Song1212Minimum
import Reg.Support.DependentFamily

/-! The numerical insertion readout distinguishes the cuts of an inserted doublet. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.Cayley.Song1212
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212Minimum

noncomputable section

private abbrev Params := Σ p : ℕ, Σ s : ℕ, Σ k : ℕ, Σ _ : Mask p s, Fin p → Fin k

private abbrev signature : Signature where
  Params := Params
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def read (p : Params) (c : ℕ) : ℕ :=
  insertProfile p.2.2.2.1 (profile p.2.2.2.2) c

private def actual : Realization signature :=
  realize signature (fun _ p c => read p c) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {p s k : ℕ} (m : Mask p s) (v : Fin p → Fin k) (c : ℕ),
    profile (insertMin m v) c = R.readout () ⟨p, s, k, m, v⟩ c

private def rejected : Realization signature :=
  realize signature (fun _ p c => read p c + 1) (fun e => nomatch e)

private def witness : Params := ⟨0, 2, 0, ⟨Finset.univ, by simp⟩, Fin.elim0⟩

private theorem read_eq (c : ℕ) :
    profile (insertMin witness.2.2.2.1 witness.2.2.2.2) c = read witness c :=
  profile_insertMin _ _ c

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := @h _ _ _ witness.2.2.2.1 witness.2.2.2.2 0
  change profile (insertMin witness.2.2.2.1 witness.2.2.2.2) 0 = read witness 0 + 1 at hb
  have he := read_eq 0
  omega

def registration : Registration arena (type_of% (@profile_insertMin)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨profile_insertMin, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (@Subsingleton.elim Unit _ j i)).elim, rfl, rejected_law⟩,
    fun i => nomatch i⟩
  dependence := by
    intro role
    cases role
    refine ⟨witness, (0 : ℕ), (1 : ℕ), ?_⟩
    change read witness 0 ≠ read witness 1
    rw [← read_eq 0, ← read_eq 1]
    have hz : profile (insertMin witness.2.2.2.1 witness.2.2.2.2) 0 = 0 :=
      Nat.eq_zero_of_le_zero (profile_le_gap _ _)
    have hone : profile (insertMin witness.2.2.2.1 witness.2.2.2.2) 1 = 1 :=
      profile_flat _ (0 : Fin 2) 1 rfl (by
        change (_ : Fin 1) = _
        exact Subsingleton.elim _ _)
    rw [hz, hone]
    exact Nat.zero_ne_one

set_option linter.style.longLine false in
def registration_1 :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0} (@profile_insertMin)
      (type_of% (realize signature (fun _ p c => read p c) (fun e => nomatch e)))
      Unit Unit where
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.Combinatorics.Permutation.Cayley.Song1212.profile_insertMin
    "Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212Minimum/Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212Minimum.arena/[anonymous]")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212Minimum.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p c => read p c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.Cayley.Song1212Minimum
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }]

end

end Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212Minimum

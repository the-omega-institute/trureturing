import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Permutation.Cayley.Song1212Profile
import Reg.Support.DependentFamily

/-! The profile readout distinguishes cuts before a copied letter and between its copies. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.Cayley.Song1212
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212Profile

universe u

noncomputable section

private abbrev Params := Σ A : Type u, Σ n : ℕ, Σ _ : Fin n → A, Fin n

private abbrev signature : Signature where
  Params := Params.{u}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def read (p : Params.{u}) (b : ℕ) : ℕ :=
  duplicateProfile (profile p.2.2.1) (p.2.2.2.val+1) b

private def actual : Realization signature.{u} :=
  realize signature (fun _ p b => read p b) (fun e => nomatch e)

def arena : Arena where
  signature := signature.{u}
  Law R := ∀ {A : Type u} {n : ℕ} (w : Fin n → A) (t : Fin n) (b : ℕ),
    profile (w ∘ duplicateIndex t) b = R.readout () ⟨A, n, w, t⟩ b

private def rejected : Realization signature.{u} :=
  realize signature (fun _ p b => read p b + 1) (fun e => nomatch e)

private abbrev witness : Params.{u} := ⟨ULift.{u} Unit, 1, fun _ => ⟨()⟩, 0⟩

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let q := witness.{u}
  have hb := @h q.1 q.2.1 q.2.2.1 q.2.2.2 0
  have he := profile_duplicate q.2.2.1 q.2.2.2 0
  change profile (q.2.2.1 ∘ duplicateIndex q.2.2.2) 0 = read q 0 + 1 at hb
  change profile (q.2.2.1 ∘ duplicateIndex q.2.2.2) 0 = read q 0 at he
  omega

def registration : Registration arena.{u} (type_of% (@profile_duplicate.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨profile_duplicate, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (@Subsingleton.elim Unit _ j i)).elim, rfl, rejected_law⟩,
    fun i => nomatch i⟩
  dependence := by
    intro role
    cases role
    let q := witness.{u}
    refine ⟨q, (0 : ℕ), (1 : ℕ), ?_⟩
    change duplicateProfile (profile q.2.2.1) 1 0 ≠
      duplicateProfile (profile q.2.2.1) 1 1
    have hz : profile q.2.2.1 0 = 0 := Nat.eq_zero_of_le_zero (profile_le_gap _ _)
    simp [duplicateProfile, hz]

set_option linter.style.longLine false in
def registration_1 :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0} (@profile_duplicate.{u})
      (type_of% (realize signature.{u} (fun _ p b => read p b) (fun e => nomatch e)))
      Unit Unit where
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.Combinatorics.Permutation.Cayley.Song1212.profile_duplicate
    "Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212Profile/Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212Profile.arena/[anonymous]")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212Profile.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨registration.{u}⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p b => read p b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.Cayley.Song1212Profile
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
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

end Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212Profile

import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource.Positive
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Spanning laws for observations of each target's labeling polynomial. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource.Positive

open _root_.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MvPolynomial

private abbrev signature (t : ℕ) : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => LoopedGraph (Fin (5 + t))) (fun _ => MvPolynomial (Fin (5 + t)) ℚ)

private def actual (t : ℕ) : Realization (signature t) :=
  realize (signature t) (fun _ _ H => hChromatic (bipartiteSource t) H) (fun e => nomatch e)

private def rejected (t : ℕ) : Realization (signature t) :=
  realize (signature t) (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev law (t : ℕ) (R : Realization (signature t)) : Prop :=
  ∃ H : (5 + t).Partition → LoopedGraph (Fin (5 + t)),
    Submodule.span ℚ (Set.range (fun p => R.readout () () (H p))) = symmetricDegree (5 + t)

private abbrev arena (t : ℕ) : Arena := ⟨signature t, law t⟩

private theorem degree_ne_bot (t : ℕ) : symmetricDegree (5 + t) ≠ ⊥ := by
  let P := psum (Fin (5 + t)) ℚ (5 + t)
  have hp : P ∈ symmetricDegree (5 + t) :=
    ⟨psum_isSymmetric _ _ _, IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i _⟩
  intro h
  rw [h, Submodule.mem_bot] at hp
  have he := congrArg (eval (fun _ => (1 : ℚ))) hp
  simp [P, psum] at he
  have hpos : (0 : ℚ) < 5 + (t : ℚ) := by positivity
  exact hpos.ne' he

private theorem rejects (t : ℕ) : ¬ law t (rejected t) := by
  rintro ⟨H, h⟩
  apply degree_ne_bot t
  apply h.symm.trans
  apply le_antisymm _ bot_le
  rw [Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  exact Submodule.zero_mem _

private def empty (t : ℕ) : LoopedGraph (Fin (5 + t)) :=
  ⟨fun _ _ => False, fun {_ _} h => h.elim⟩

private theorem empty_zero (t : ℕ) : hChromatic (bipartiteSource t) (empty t) = 0 := by
  have hempty : IsEmpty (Hom (bipartiteSource t) (empty t)) :=
    ⟨fun f => f.map_rel (a := Fin.castAdd t (0 : Fin 5)) (b := Fin.castAdd t (1 : Fin 5))
      (Or.inl ⟨rfl, rfl⟩)⟩
  unfold hChromatic
  exact Finset.sum_of_isEmpty _

private def family (t : ℕ) (h : HasSpanningFamily (bipartiteSource t)) :
    Registration (arena t) (HasSpanningFamily (bipartiteSource t)) where
  actual := actual t
  bridge := Iff.rfl
  variation := ⟨h, rejected t, rejects t⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity (law t) (actual t)
    (rejected t) (rejects t)
  dependence := by
    intro i
    cases i
    obtain ⟨H, hH⟩ := h
    have hExists : ∃ p, hChromatic (bipartiteSource t) (H p) ≠ 0 := by
      by_contra! hzero
      apply degree_ne_bot t
      apply hH.symm.trans
      apply le_antisymm _ bot_le
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      change hChromatic (bipartiteSource t) (H p) ∈ (⊥ : Submodule ℚ _)
      rw [hzero p]
      exact Submodule.zero_mem _
    obtain ⟨p, hp⟩ := hExists
    exact ⟨(), H p, empty t, fun he => hp (he.trans (empty_zero t))⟩

private def family_eight : Registration (arena 3) (HasSpanningFamily (bipartiteSource 3)) :=
  family 3 hasSpanningFamily_eight

private def family_nine : Registration (arena 4) (HasSpanningFamily (bipartiteSource 4)) :=
  family 4 hasSpanningFamily_nine

local macro "bindSpanning% " order:term:max unit:str familyName:str familyProof:term:max : term =>
  `({ unitName := .str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource.Positive $unit
      realizationName := .str
        `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource.Positive $familyName
      realizationSource := none
      generated := false
      arena := .source ⟨arena $order⟩
      objectArena := .source ⟨arena $order⟩
      catalog := Lean.Name.anonymous
      localNames := false
      realization := .source (arena $order) ⟨$familyProof⟩
      correspondence := { stage := .evidence, objectStage := .evidence }
      bundleNonempty := .absent
      readout := some (realize (signature $order) (fun _ _ H => hChromatic (bipartiteSource $order) H)
        (fun e => nomatch e))
      variation := .absent
      sensitivity := .absent
      partialSensitivity := none
      escapeFrom := none
      sourceSelection := some {
        owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource.Positive
        definition := some {
          owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
          name := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource.HasSpanningFamily
          path := #[] }
        coordinates := #[]
        readouts := #[{
          path := #["arg", "body", "fn", "arg", "arg", "body"]
          stateBinder := 0
          functionOperand := false
          stateOperand := some #["arg"]
          booleanPredicate := false }] }
      continuation := .unknown
      familyRecord := none
      options := #[] })

def registration_eight :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      hasSpanningFamily_eight (Realization (signature 3)) Unit Unit :=
  bindSpanning% 3 "eight_information_unit" "family_eight" family_eight

def registration_nine :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      hasSpanningFamily_nine (Realization (signature 4)) Unit Unit :=
  bindSpanning% 4 "nine_information_unit" "family_nine" family_nine

end Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource.Positive

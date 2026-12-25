import D5.S3.Quantum.Measurement.Dephasing.TwoTransitiveDephasing
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound registrations for the uniform family and the dimension count. -/

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.TwoTransitiveDephasing

open _root_.D5.S3.Quantum.Measurement.Dephasing.TwoTransitiveDephasing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

namespace uniformFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ c => c) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {N : ℕ} (G : Subgroup (Equiv.Perm (Fin N))),
    (covariantDephasing G ⊆ Set.range uniformDephasing ↔
      MulAction.IsMultiplyPretransitive G (Fin N) 2) ∧
    (covariantDephasing G =
        {Φ | ∃ c : ℝ, (-1 / ((N : ℝ) - 1) ≤ c ∧ R.readout () () c ≤ 1) ∧
          Φ = uniformDephasing c} ↔
      MulAction.IsMultiplyPretransitive G (Fin N) 2)

/-- With the bounded coefficient replaced by the constant `2`, the family is empty, while the
identity map is always covariant. -/
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have htrans : MulAction.IsMultiplyPretransitive (⊤ : Subgroup (Equiv.Perm (Fin 2))) (Fin 2) 2 :=
    MulAction.is_two_pretransitive_iff.mpr fun {a b c d} hab hcd => by
      refine ⟨⟨if a = c then 1 else Equiv.swap 0 1, trivial⟩, ?_⟩
      revert a b c d
      decide
  have hgood := (covariantDephasing_eq_uniform_iff _).2.mpr htrans
  have hbad := (h (⊤ : Subgroup (Equiv.Perm (Fin 2)))).2.mpr htrans
  have hmem : uniformDephasing 1 ∈ covariantDephasing (⊤ : Subgroup (Equiv.Perm (Fin 2))) := by
    rw [hgood]
    exact ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩
  rw [hbad] at hmem
  obtain ⟨_, ⟨_, h2⟩, _⟩ := hmem
  change (2 : ℝ) ≤ 1 at h2
  norm_num at h2

def family : Registration arena (type_of% @covariantDephasing_eq_uniform_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@covariantDephasing_eq_uniform_iff, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℝ) ≠ 1
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@covariantDephasing_eq_uniform_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Measurement.Dephasing.TwoTransitiveDephasing.uniformFamily.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Measurement.Dephasing.TwoTransitiveDephasing.uniformFamily.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.TwoTransitiveDephasing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "arg", "arg", "body", "arg", "body",
        "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end uniformFamily

namespace dimension

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun N => Subgroup (Equiv.Perm (Fin N))) (fun N => Subgroup (Equiv.Perm (Fin N)))

private def actual : Realization signature :=
  realize signature (fun _ _ G => G) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {N : ℕ} (G : Subgroup (Equiv.Perm (Fin N))),
    Module.finrank ℝ (vectorSpan ℝ (covariantDephasing G)) =
      Nat.card (Orbital (R.readout () N G))

/-- The orbits of the full symmetric group on two labels number one, those of the trivial
group two. -/
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hEq : Nat.card (Orbital (⊥ : Subgroup (Equiv.Perm (Fin 2)))) =
      Nat.card (Orbital (⊤ : Subgroup (Equiv.Perm (Fin 2)))) :=
    (finrank_vectorSpan_covariantDephasing _).symm.trans (h ⊥)
  have hswap : ∀ e e' : Fin 2 ↪ Fin 2, ∃ g : Equiv.Perm (Fin 2), ∀ i, g (e' i) = e i := by
    intro e e'
    let E := Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective)
    let E' := Equiv.ofBijective e' (Finite.injective_iff_bijective.mp e'.injective)
    refine ⟨E'.symm.trans E, fun i => ?_⟩
    change E (E'.symm (E' i)) = E i
    rw [Equiv.symm_apply_apply]
  have hsub : Subsingleton (Orbital (⊤ : Subgroup (Equiv.Perm (Fin 2)))) := ⟨fun o o' => by
    induction o using Quotient.inductionOn' with
    | h e =>
      induction o' using Quotient.inductionOn' with
      | h e' =>
        obtain ⟨g, hg⟩ := hswap e e'
        exact Quotient.sound' ⟨⟨g, trivial⟩, DFunLike.ext _ _ hg⟩⟩
  have hle : Nat.card (Orbital (⊥ : Subgroup (Equiv.Perm (Fin 2)))) ≤ 1 :=
    hEq.trans_le (Finite.card_le_one_iff_subsingleton.mpr hsub)
  have hsub' := Finite.card_le_one_iff_subsingleton.mp hle
  let e : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
  let e' : Fin 2 ↪ Fin 2 := (Equiv.swap (0 : Fin 2) 1).toEmbedding
  obtain ⟨⟨g, hg⟩, h1⟩ := Quotient.exact' (hsub'.elim (Quotient.mk'' e) (Quotient.mk'' e'))
  have hg1 : g = 1 := Subgroup.mem_bot.mp hg
  subst hg1
  have h2 : (1 : Fin 2) = 0 := DFunLike.congr_fun h1 0
  exact absurd h2 (by decide)

def family : Registration arena (type_of% @finrank_vectorSpan_covariantDephasing) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finrank_vectorSpan_covariantDephasing, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro _
    refine ⟨2, ⊥, ⊤, ?_⟩
    change (⊥ : Subgroup (Equiv.Perm (Fin 2))) ≠ ⊤
    exact bot_ne_top

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finrank_vectorSpan_covariantDephasing) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Measurement.Dephasing.TwoTransitiveDephasing.dimension.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Measurement.Dephasing.TwoTransitiveDephasing.dimension.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.TwoTransitiveDephasing
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end dimension

end
end Reg.D5.S3.Quantum.Measurement.Dephasing.TwoTransitiveDephasing

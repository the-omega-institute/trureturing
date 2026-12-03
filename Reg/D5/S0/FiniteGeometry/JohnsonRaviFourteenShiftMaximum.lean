import D5.S0.FiniteGeometry.JohnsonRaviFourteenShiftMaximum
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! A source-bound audit of the two `B` factors in the fourteen-shift ordered-triple count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaFourteen : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ}, 4 ≤ n → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 14 ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (14 * (t - t % 27) + (t % 27) ^ 2 -
        13 * max (t % 27 - 9) (2 * (t % 27) - 27))

theorem emptyB_fails_fourteen : ¬ arenaFourteen.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 4) (t := 1) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familyFourteen : Registration arenaFourteen (type_of% (@result_fourteen)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_fourteen, emptyB, emptyB_fails_fourteen⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaFourteen.Law actual emptyB
    emptyB_fails_fourteen
  dependence := dependence

def auditFourteen : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_fourteen) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result_fourteen.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyFourteen
  realizationSource := none
  generated := false
  arena := .source ⟨arenaFourteen⟩
  objectArena := .source ⟨arenaFourteen⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaFourteen ⟨familyFourteen⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviFourteenShiftMaximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open Finset

private def coord (i : Fin 4) : Ambient 4 := Pi.single i 1

private theorem coord_independent : LinearIndependent F ![coord 0, coord 1, coord 2] := by
  let j : Fin 3 → Fin 4 := Fin.castLE (by decide)
  have hj : Function.Injective j := fun _ _ h => Fin.ext (congrArg (fun k : Fin 4 => k.val) h)
  convert (Pi.basisFun F (Fin 4)).linearIndependent.comp j hj using 1
  funext i
  fin_cases i <;> simp [coord, j, Pi.basisFun_apply]

private abbrev cardSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Finset (Ambient n)) (fun _ => ℕ)

private def actualCard : Realization cardSignature :=
  realize cardSignature (fun _ _ C => C.card) (fun e => nomatch e)

private theorem actualCard_depends : ObservationalDependence cardSignature actualCard := by
  intro i
  cases i
  exact ⟨4, {0}, ∅, by decide⟩

def arenaCubeBasis : Arena where
  signature := cardSignature
  Law R := ∀ {n : ℕ} (T : Finset (Ambient n)), R.readout () n T = 11 →
    ∀ (a b c : Ambient n), LinearIndependent F ![a, b, c] →
    (∀ p ∈ T, p ∈ Submodule.span F (Set.range ![a, b, c])) →
    ∃ u v w : Ambient n, LinearIndependent F ![u, v, w] ∧ u ∈ T ∧ v ∈ T ∧ w ∈ T ∧
      ∀ p ∈ T, p ∈ Submodule.span F (Set.range ![u, v, w])

private def elevenCard : Realization cardSignature :=
  realize cardSignature (fun _ _ _ => 11) (fun e => nomatch e)

private theorem elevenCard_fails : ¬ arenaCubeBasis.Law elevenCard := by
  intro h
  obtain ⟨u, _, _, _, hu, _⟩ :=
    h (∅ : Finset (Ambient 4)) rfl (coord 0) (coord 1) (coord 2) coord_independent (by simp)
  exact notMem_empty u hu

def familyCubeBasis : Registration arenaCubeBasis (type_of% (@exists_cube_basis_in)) where
  actual := actualCard
  bridge := Iff.rfl
  variation := ⟨@exists_cube_basis_in, elevenCard, elevenCard_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaCubeBasis.Law actualCard
    elevenCard elevenCard_fails
  dependence := actualCard_depends

def arenaWeightedFifth : Arena where
  signature := cardSignature
  Law R := ∀ {n : ℕ} (S B : Finset (Ambient n)), S.card = 9 →
    (∀ a ∈ S, -a ∈ S) → 0 ∈ S →
    ∀ (u v w y : Ambient n), LinearIndependent F ![u, v, w] →
    u ∈ S → v ∈ S → w ∈ S →
    (∀ a ∈ S, a ∈ Submodule.span F (Set.range ![u, v, w])) →
    y ∉ Submodule.span F (Set.range ![u, v, w]) →
    (∀ a ∈ S, shiftCount B y ≤ shiftCount B a) →
    ∀ (weight D : ℕ), 4 ≤ weight →
    D ≤ 2 * fourDirectionDeficit (B.card : ZMod 27) +
      (weight - 4) * ((fourDirectionDeficit (B.card : ZMod 27) + 3) / 4) +
      2 * ((fourDirectionDeficit (B.card : ZMod 27) + 1) / 2) →
    shiftTripleCount S B + weight * shiftCount B y + D ≤ (9 + weight) * R.readout () n B

private def zeroCard : Realization cardSignature :=
  realize cardSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem zeroCard_fails : ¬ arenaWeightedFifth.Law zeroCard := by
  intro h
  let a := coord 0
  let b := coord 1
  let c := coord 2
  let y := coord 3
  let S : Finset (Ambient 4) := {0, a, -a, b, -b, c, -c, a + b, -(a + b)}
  let B : Finset (Ambient 4) := {0}
  let P := Submodule.span F (Set.range ![a, b, c])
  have hS : S.card = 9 := by decide
  have hneg (p : Ambient 4) (hp : p ∈ S) : -p ∈ S := by
    simp only [S, mem_insert, mem_singleton] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have ha : a ∈ P := Submodule.subset_span ⟨0, rfl⟩
  have hb : b ∈ P := Submodule.subset_span ⟨1, rfl⟩
  have hc : c ∈ P := Submodule.subset_span ⟨2, rfl⟩
  have hspan (p : Ambient 4) (hp : p ∈ S) : p ∈ P := by
    simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact P.zero_mem
    · exact ha
    · exact P.neg_mem ha
    · exact hb
    · exact P.neg_mem hb
    · exact hc
    · exact P.neg_mem hc
    · exact P.add_mem ha hb
    · exact P.neg_mem (P.add_mem ha hb)
  have hy : y ∉ P := by
    have hP (p : Ambient 4) (hp : p ∈ P) : p 3 = 0 := by
      refine Submodule.span_induction ?_ (by simp) ?_ ?_ hp
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;> decide
      · intro p q _ _ hp hq
        change p 3 + q 3 = 0
        rw [hp, hq, add_zero]
      · intro k p _ hp
        change k * p 3 = 0
        rw [hp, mul_zero]
    exact fun hy => (by decide : y 3 ≠ 0) (hP y hy)
  have hshift : shiftCount B y = 0 := by decide
  have hkeep (p : Ambient 4) (_hp : p ∈ S) : shiftCount B y ≤ shiftCount B p := by
    rw [hshift]
    exact Nat.zero_le _
  have hle := h S B hS hneg (by decide) a b c y coord_independent
    (by decide) (by decide) (by decide) hspan hy hkeep 4 0 (by decide) (Nat.zero_le _)
  exact (by decide : ¬ shiftTripleCount S B + 4 * shiftCount B y + 0 ≤ 0) hle

def familyWeightedFifth : Registration arenaWeightedFifth (type_of% (@weighted_fifth_rank_deficit)) where
  actual := actualCard
  bridge := Iff.rfl
  variation := ⟨@weighted_fifth_rank_deficit, zeroCard, zeroCard_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaWeightedFifth.Law actualCard
    zeroCard zeroCard_fails
  dependence := actualCard_depends

def auditCubeBasis : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_cube_basis_in) (Realization cardSignature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.exists_cube_basis_in.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyCubeBasis
  realizationSource := none
  generated := false
  arena := .source ⟨arenaCubeBasis⟩
  objectArena := .source ⟨arenaCubeBasis⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaCubeBasis ⟨familyCubeBasis⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cardSignature (fun _ _ C => C.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviFourteenShiftMaximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def auditWeightedFifth : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@weighted_fifth_rank_deficit) (Realization cardSignature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.weighted_fifth_rank_deficit.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyWeightedFifth
  realizationSource := none
  generated := false
  arena := .source ⟨arenaWeightedFifth⟩
  objectArena := .source ⟨arenaWeightedFifth⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaWeightedFifth ⟨familyWeightedFifth⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cardSignature (fun _ _ C => C.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviFourteenShiftMaximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def arenaWeightedFifthBasis : Arena where
  signature := cardSignature
  Law R := ∀ {n : ℕ} (S B : Finset (Ambient n)), S.card = 9 →
    (∀ a ∈ S, -a ∈ S) → 0 ∈ S →
    ∀ (u v w y : Ambient n), LinearIndependent F ![u, v, w] →
    u ∈ S → v ∈ S → w ∈ S →
    (∀ a ∈ S, a ∈ Submodule.span F (Set.range ![u, v, w])) →
    y ∉ Submodule.span F (Set.range ![u, v, w]) →
    (∀ a ∈ S, shiftCount B y ≤ shiftCount B a) →
    ∀ (Q weight D : ℕ),
    (∀ a b c : Ambient n, a ∈ S → b ∈ S → c ∈ S →
      LinearIndependent F ![a, b, c, y] →
      Q ≤ (B.card - shiftCount B a) + (B.card - shiftCount B b) +
        (B.card - shiftCount B c) + (B.card - shiftCount B y)) →
    4 ≤ weight → D ≤ 2 * Q + (weight - 4) * ((Q + 3) / 4) + 2 * ((Q + 1) / 2) →
    shiftTripleCount S B + weight * shiftCount B y + D ≤ (9 + weight) * R.readout () n B

private theorem weightedFifthBasisZero_fails : ¬ arenaWeightedFifthBasis.Law zeroCard := by
  intro h
  apply zeroCard_fails
  intro n S B hS hneg hzero u v w y huvw hu hv hw hspan hy hInside weight D hweight hD
  refine h S B hS hneg hzero u v w y huvw hu hv hw hspan hy hInside
    (fourDirectionDeficit (B.card : ZMod 27)) weight D ?_ hweight hD
  intro a b c _ _ _ hLI
  have hfour := four_direction_upper B a b c y hLI
  have := shiftCount_le_card B a
  have := shiftCount_le_card B b
  have := shiftCount_le_card B c
  have := shiftCount_le_card B y
  omega

def familyWeightedFifthBasis : Registration arenaWeightedFifthBasis (type_of% (@weighted_fifth_rank_deficit_of_basis_bound)) where
  actual := actualCard
  bridge := Iff.rfl
  variation := ⟨@weighted_fifth_rank_deficit_of_basis_bound, zeroCard, weightedFifthBasisZero_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaWeightedFifthBasis.Law actualCard
    zeroCard weightedFifthBasisZero_fails
  dependence := actualCard_depends

def auditWeightedFifthBasis : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@weighted_fifth_rank_deficit_of_basis_bound) (Realization cardSignature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.weighted_fifth_rank_deficit_of_basis_bound.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyWeightedFifthBasis
  realizationSource := none
  generated := false
  arena := .source ⟨arenaWeightedFifthBasis⟩
  objectArena := .source ⟨arenaWeightedFifthBasis⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaWeightedFifthBasis ⟨familyWeightedFifthBasis⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cardSignature (fun _ _ C => C.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviFourteenShiftMaximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev complementSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Finset (Cube × F)) (fun _ => ℕ)

private def complementCard : Realization complementSignature :=
  realize complementSignature (fun _ _ C => C.card) (fun e => nomatch e)

private def oneComplementCard : Realization complementSignature :=
  realize complementSignature (fun _ _ _ => 1) (fun e => nomatch e)

def arenaComplementShift : Arena where
  signature := complementSignature
  Law R := ∀ (C : Finset (Cube × F)) (a : Cube × F),
    shiftCount Cᶜ a + 2 * R.readout () () C = 81 + shiftCount C a

private theorem oneComplementCard_fails : ¬ arenaComplementShift.Law oneComplementCard := by
  intro h
  have hcount := h ∅ 0
  change shiftCount (∅ : Finset (Cube × F))ᶜ 0 + 2 * 1 =
    81 + shiftCount (∅ : Finset (Cube × F)) 0 at hcount
  simp only [compl_empty, shiftCount_zero, card_univ, card_empty, add_zero,
    show Fintype.card (Cube × F) = 81 by decide] at hcount
  omega

def familyComplementShift : Registration arenaComplementShift (type_of% (@complement_shiftCount)) where
  actual := complementCard
  bridge := Iff.rfl
  variation := ⟨@complement_shiftCount, oneComplementCard, oneComplementCard_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaComplementShift.Law complementCard
    oneComplementCard oneComplementCard_fails
  dependence := by
    intro i
    cases i
    refine ⟨(), ({0} : Finset (Cube × F)), (∅ : Finset (Cube × F)), ?_⟩
    change ({0} : Finset (Cube × F)).card ≠ (∅ : Finset (Cube × F)).card
    simp

def auditComplementShift : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@complement_shiftCount) (Realization complementSignature) Unit Unit where
  unitName :=
    `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.complement_shiftCount.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyComplementShift
  realizationSource := none
  generated := false
  arena := .source ⟨arenaComplementShift⟩
  objectArena := .source ⟨arenaComplementShift⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaComplementShift ⟨familyComplementShift⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize complementSignature (fun _ _ C => C.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviFourteenShiftMaximum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

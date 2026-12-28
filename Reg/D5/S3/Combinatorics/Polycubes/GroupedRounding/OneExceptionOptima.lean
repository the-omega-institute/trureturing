import D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open ThresholdRelaxedTick.PairBounds
open LeanInformationAudit



namespace OneExceptionZeroRadius

def cover : Finset (Finset (Fin 1)) := {∅, univ}

def rows : Fin 2 → ↥cover := fun i =>
  if i = 0 then ⟨∅, mem_insert_self _ _⟩ else ⟨univ, by simp [cover]⟩

def exception : ↥(groups cover) := ⟨mask cover 0, mem_image_of_mem _ (mem_univ _)⟩

theorem complete : Function.Surjective rows := by
  intro row
  have h : row.val ∈ ({∅, univ} : Finset (Finset (Fin 1))) := row.property
  simp only [mem_insert, mem_singleton] at h
  rcases h with hp | hp
  · exact ⟨0, Subtype.ext (by simp [rows, hp])⟩
  · exact ⟨1, Subtype.ext (by simp [rows, hp])⟩

theorem regular :
    ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2 := by
  intro g _
  exact (card_le_univ (changes (groupMember rows) g)).trans (by decide +kernel)

theorem varies :
    ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception :=
  ⟨1, by decide +kernel⟩

end OneExceptionZeroRadius

private abbrev realSignature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actualReal : Realization realSignature :=
  realize realSignature (fun _ _ q => 2 * q) (fun e => nomatch e)

private def shiftedReal : Realization realSignature :=
  realize realSignature (fun _ _ q => 2 * q + 1) (fun e => nomatch e)

private abbrev realArena : Arena where
  signature := realSignature
  Law V := ∀ {k m r : ℕ}
      (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
      (exception : ↥(groups M)),
      (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
      (∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) →
    let member := groupMember rows
    let off := rowOffset M r (fun i => (rows i).val)
    let cap : ↥(groups M) → ℤ := groupCapacity r
    let O := orientedOffset member off cap
    let p := O 0 % 2
    let a := fun i => (O i - p) / 2
    let B : Matrix (Fin (m + 1)) {g : ↥(groups M) // g ≠ exception} ℤ :=
      fun i g => opposedCol member i g.val
    let u : Fin (m + 1) → Bool := fun i => decide (member i exception ≠ member 0 exception)
    let A := fun i j => pairPrice B (fun l => (a l : ℝ) / 2) (fun g => cap g.val) (i, j)
    ∃ L N R : ℝ, IsLeast (pairCostsWithBits A u false false) L ∧
      IsLeast (pairCostsWithBits A u false true) N ∧ IsLeast (pairCostsWithBits A u true true) R ∧
      IsGreatest (realScores M r rows)
        (V.readout () () (min N (min (L + (cap exception : ℝ)) (min R ((L + R) / 2)))) + (p : ℝ))

private theorem reject_real_shift : ¬ realArena.Law shiftedReal := by
  intro law
  open OneExceptionZeroRadius in
  obtain ⟨L, N, R, l, n, r, opt⟩ := law (r := 0) cover rows exception regular varies
  open OneExceptionZeroRadius in
  obtain ⟨L', N', R', l', n', r', opt'⟩ :=
    grouped_real_optimum_one_exception (r := 0) cover rows exception regular varies
  have hl := l.unique l'
  have hn := n.unique n'
  have hr := r.unique r'
  subst L'
  subst N'
  subst R'
  have h := opt.unique opt'
  simp only [shiftedReal, realize] at h
  linarith

private theorem real_observation_varies : ObservationalDependence realSignature actualReal := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change 2 * (0 : ℝ) ≠ 2 * 1
  norm_num

private theorem real_arena_bridge :
    realArena.Law actualReal ↔ type_of% @grouped_real_optimum_one_exception :=
  Iff.rfl




private abbrev integerSignature : Signature where
  Params := Unit
  State _ := ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actualInteger : Realization integerSignature :=
  realize integerSignature (fun _ _ q => 2 * q) (fun e => nomatch e)

private def shiftedInteger : Realization integerSignature :=
  realize integerSignature (fun _ _ q => 2 * q + 1) (fun e => nomatch e)

private abbrev integerArena : Arena where
  signature := integerSignature
  Law V := ∀ {k m r : ℕ}
      (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M),
      Function.Surjective rows →
      ∀ exception : ↥(groups M),
      (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
      (∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) →
    let member := groupMember rows
    let off := rowOffset M r (fun i => (rows i).val)
    let cap : ↥(groups M) → ℤ := groupCapacity r
    let O := orientedOffset member off cap
    let p := O 0 % 2
    let a := fun i => (O i - p) / 2
    let B : Matrix (Fin (m + 1)) {g : ↥(groups M) // g ≠ exception} ℤ :=
      fun i g => opposedCol member i g.val
    let u : Fin (m + 1) → Bool := fun i => decide (member i exception ≠ member 0 exception)
    let A := fun e i j => integerPairCost B (fun l => (a l - e) / 2)
      (fun g => cap g.val) i j
    let opt := fun L N R : ℤ => min N (min (L + cap exception) (min R ((L + R) / 2)))
    ∃ L₀ N₀ R₀ L₁ N₁ R₁ : ℤ,
      IsLeast (pairCostsWithBits (fun i j => (A 0 i j : ℝ)) u false false) (L₀ : ℝ) ∧
      IsLeast (pairCostsWithBits (fun i j => (A 0 i j : ℝ)) u false true) (N₀ : ℝ) ∧
      IsLeast (pairCostsWithBits (fun i j => (A 0 i j : ℝ)) u true true) (R₀ : ℝ) ∧
      IsLeast (pairCostsWithBits (fun i j => (A 1 i j : ℝ)) u false false) (L₁ : ℝ) ∧
      IsLeast (pairCostsWithBits (fun i j => (A 1 i j : ℝ)) u false true) (N₁ : ℝ) ∧
      IsLeast (pairCostsWithBits (fun i j => (A 1 i j : ℝ)) u true true) (R₁ : ℝ) ∧
      groupedBest M r rows = some (V.readout () () (max (opt L₀ N₀ R₀) (opt L₁ N₁ R₁ + 1)) + p)

private theorem reject_integer_shift : ¬ integerArena.Law shiftedInteger := by
  intro law
  open OneExceptionZeroRadius in
  obtain ⟨L₀, N₀, R₀, L₁, N₁, R₁, l₀, n₀, r₀, l₁, n₁, r₁, opt⟩ :=
    law (r := 0) cover rows complete exception regular varies
  open OneExceptionZeroRadius in
  obtain ⟨l0, n0, r0, l1, n1, r1, hL₀, hN₀, hR₀, hL₁, hN₁, hR₁, opt'⟩ :=
    grouped_integer_optimum_one_exception (r := 0) cover rows complete exception regular varies
  have hl₀ : L₀ = l0 := by exact_mod_cast l₀.unique hL₀
  have hn₀ : N₀ = n0 := by exact_mod_cast n₀.unique hN₀
  have hr₀ : R₀ = r0 := by exact_mod_cast r₀.unique hR₀
  have hl₁ : L₁ = l1 := by exact_mod_cast l₁.unique hL₁
  have hn₁ : N₁ = n1 := by exact_mod_cast n₁.unique hN₁
  have hr₁ : R₁ = r1 := by exact_mod_cast r₁.unique hR₁
  subst l0
  subst n0
  subst r0
  subst l1
  subst n1
  subst r1
  have h := Option.some.inj (opt.symm.trans opt')
  simp only [shiftedInteger, realize] at h
  omega

private theorem integer_observation_varies : ObservationalDependence integerSignature actualInteger := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change 2 * (0 : ℤ) ≠ 2 * 1
  decide +kernel

private theorem integer_arena_bridge :
    integerArena.Law actualInteger ↔ type_of% @grouped_integer_optimum_one_exception :=
  Iff.rfl




def realFamily : Registration realArena (type_of% @grouped_real_optimum_one_exception) where
  actual := actualReal
  bridge := Iff.rfl
  variation := ⟨@grouped_real_optimum_one_exception, shiftedReal, reject_real_shift⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_real_shift
  dependence := real_observation_varies

def realAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@grouped_real_optimum_one_exception) (Realization realSignature) Unit Unit where
  unitName := Lean.Name.str `D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima.grouped_real_optimum_one_exception "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima.realFamily
  realizationSource := none
  generated := false
  arena := .source ⟨realArena⟩
  objectArena := .source ⟨realArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source realArena ⟨realFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realSignature (fun _ _ q => 2 * q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def integerFamily : Registration integerArena (type_of% @grouped_integer_optimum_one_exception) where
  actual := actualInteger
  bridge := Iff.rfl
  variation := ⟨@grouped_integer_optimum_one_exception, shiftedInteger, reject_integer_shift⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_integer_shift
  dependence := integer_observation_varies

def integerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@grouped_integer_optimum_one_exception) (Realization integerSignature) Unit Unit where
  unitName := Lean.Name.str `D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima.grouped_integer_optimum_one_exception "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima.integerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨integerArena⟩
  objectArena := .source ⟨integerArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source integerArena ⟨integerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize integerSignature (fun _ _ q => 2 * q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg",
        "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima

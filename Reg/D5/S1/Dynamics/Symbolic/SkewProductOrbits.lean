import D5.S1.Dynamics.Symbolic.SkewProductOrbits
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of the constraint set of a bi-infinite path at a time, of the number of orbits
over a letter sequence, and of the composite map of a word. -/

namespace Reg.D5.S1.Dynamics.Symbolic.SkewProductOrbits

open _root_.D5.S1.Dynamics.Symbolic.SkewProductOrbits
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Set

noncomputable section

universe u v

set_option linter.checkUnivs false

/-! ### The constraint set of a path at time `k` -/

private abbrev PathParams := Σ A : Type u, ℤ → Set A

private abbrev pathSignature := signature PathParams.{u} (fun _ => ℤ) (fun p => Set p.1)

private def pathActual : Realization pathSignature.{u} :=
  realize pathSignature (fun _ p k => p.2 k) (fun e => nomatch e)

private def pathErased : Realization pathSignature.{u} :=
  realize pathSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev pathArena : Arena where
  signature := pathSignature.{u}
  Law R := ∀ {A : Type u} {S : ℤ → Set A} {r : ℤ → A → A → Prop},
    (∀ k, ∀ a ∈ S k, ∃ a' ∈ S (k + 1), r k a a') →
    (∀ k, ∀ a' ∈ S (k + 1), ∃ a ∈ S k, r k a a') → ∀ (k₀ : ℤ) {a : A}, a ∈ S k₀ →
    ∃ y : ℤ → A, y k₀ = a ∧ ∀ k, y k ∈ R.readout () ⟨A, S⟩ k ∧ r k (y k) (y (k + 1))

private theorem pathErased_rejected : ¬ pathArena.{u}.Law pathErased := by
  intro h
  obtain ⟨y, -, hy⟩ := h (A := PUnit.{u + 1}) (S := fun _ => univ) (r := fun _ _ _ => True)
    (fun _ _ _ => ⟨PUnit.unit, mem_univ _, trivial⟩)
    (fun _ _ _ => ⟨PUnit.unit, mem_univ _, trivial⟩) 0 (a := PUnit.unit) (mem_univ _)
  exact notMem_empty _ (hy 0).1

private theorem pathDependence : ObservationalDependence pathSignature.{u} pathActual := by
  rintro ⟨⟩
  refine ⟨⟨PUnit.{u + 1}, fun k => {_a | k = 1}⟩, 0, 1, fun h => ?_⟩
  have h1 : PUnit.unit ∈ ({_a | (1 : ℤ) = 1} : Set PUnit.{u + 1}) := rfl
  rw [← show ({_a | (0 : ℤ) = 1} : Set PUnit.{u + 1}) = {_a | (1 : ℤ) = 1} from h] at h1
  exact absurd (h1 : (0 : ℤ) = 1) (by decide)

def pathSource : Registration pathArena.{u} (type_of% @exists_biinfinite.{u}) where
  actual := pathActual
  bridge := Iff.rfl
  variation := ⟨@exists_biinfinite, pathErased, pathErased_rejected⟩
  sensitivity := sensitivity pathArena.Law pathActual pathErased pathErased_rejected
  dependence := pathDependence

def pathAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_biinfinite.{u}) (Realization pathSignature.{u}) Unit Unit where
  unitName := .str ``exists_biinfinite "audit"
  realizationName := ``pathSource
  realizationSource := none
  generated := false
  arena := .source ⟨pathArena⟩
  objectArena := .source ⟨pathArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pathArena ⟨pathSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pathSignature (fun _ p k => p.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.SkewProductOrbits
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The number of orbits over a letter sequence -/

/-- Parameters of an orbit count: the state set, the letters and the maps. -/
abbrev OrbitParams := Σ A : Type u, Σ B : Type v, B → A → A

/-- The number of orbits as a function of the letter sequence. -/
abbrev orbitCountSignature :=
  signature OrbitParams.{u, v} (fun p => ℤ → p.2.1) (fun _ => ℕ)

/-- The actual orbit count `b ↦ |O(b)|`. -/
def orbitCountActual : Realization orbitCountSignature.{u, v} :=
  realize orbitCountSignature (fun _ p b => (orbits p.2.2 b).ncard) (fun e => nomatch e)

/-- The orbit count that is identically zero. -/
def orbitCountErased : Realization orbitCountSignature.{u, v} :=
  realize orbitCountSignature (fun _ _ _ => 0) (fun e => nomatch e)

/-- The two-letter alphabet has two letters in every universe. -/
theorem card_ulift_bool : Nat.card (ULift.{u} Bool) = 2 := by simp

/-- A constant letter with a bijective map carries more orbits than a constant letter with a
non-bijective map. -/
theorem ncard_orbits_const_ne {A : Type u} {B : Type v} [Finite A] (g : B → A → A) {c c' : B}
    (hc : Function.Bijective (g c)) (hc' : ¬ Function.Bijective (g c')) :
    (orbits g fun _ => c).ncard ≠ (orbits g fun _ => c').ncard := by
  have h1 := ((ncard_orbits g fun _ => c).2.2.2.2.2.2.2).2 ⟨0, fun _ _ => hc⟩
  have h2 : (orbits g fun _ => c').ncard ≠ Nat.card A := fun h => by
    obtain ⟨k₀, hk⟩ := ((ncard_orbits g fun _ => c').2.2.2.2.2.2.2).1 h
    exact hc' (hk (k₀ - 1) (by omega))
  rw [h1]
  exact fun h => h2 h.symm

/-- The switch `g_c(a) = a` for the letter `true` and `g_c(a) = false` for the letter `false`. -/
def switch : ULift.{v} Bool → ULift.{u} Bool → ULift.{u} Bool :=
  fun c a => if c.down then a else ⟨false⟩

theorem switch_true_bijective : Function.Bijective (switch.{u, v} ⟨true⟩) := by
  have : switch.{u, v} ⟨true⟩ = id := funext fun _ => rfl
  rw [this]
  exact Function.bijective_id

theorem switch_false_not_bijective : ¬ Function.Bijective (switch.{u, v} ⟨false⟩) := fun h =>
  absurd (h.1 (show switch.{u, v} ⟨false⟩ ⟨true⟩ = switch ⟨false⟩ ⟨false⟩ from rfl)) (by decide)

/-- Under the switch, the constant letter `true` carries two orbits and the constant letter
`false` carries fewer. -/
theorem orbitCountDependence : ObservationalDependence orbitCountSignature.{u, v}
    orbitCountActual := by
  rintro ⟨⟩
  exact ⟨⟨ULift.{u} Bool, ULift.{v} Bool, switch⟩, fun _ => ⟨true⟩, fun _ => ⟨false⟩,
    ncard_orbits_const_ne switch switch_true_bijective switch_false_not_bijective⟩

private abbrev orbitArena : Arena where
  signature := orbitCountSignature.{u, v}
  Law R := ∀ {A : Type u} {B : Type v} [Finite A] (g : B → A → A) (b : ℤ → B),
    (orbits g b).Finite ∧
      (∀ k, pastImage g b k = (fun y => y k) '' orbits g b) ∧
      IsGreatest (range fun k : ℤ => (pastImage g b k).ncard) (R.readout () ⟨A, B, g⟩ b) ∧
      (1 ≤ minRank g ↔ Nonempty A) ∧
      minRank g ≤ (orbits g b).ncard ∧ (orbits g b).ncard ≤ Nat.card A ∧
      ((orbits g b).ncard = minRank g ↔ ∀ K : ℤ, ∃ l : ℤ, ∃ n : ℕ, l + n ≤ K ∧
        (range (wordMap g (block b l n))).ncard = minRank g) ∧
      ((orbits g b).ncard = Nat.card A ↔
        ∃ k₀ : ℤ, ∀ k < k₀, Function.Bijective (g (b k)))

private theorem orbitErased_rejected : ¬ orbitArena.{u, v}.Law orbitCountErased := by
  intro h
  let g : PUnit.{v + 1} → PUnit.{u + 1} → PUnit.{u + 1} := fun _ a => a
  have hA := ncard_orbits g fun _ => PUnit.unit
  have hE := (h g fun _ => PUnit.unit).2.2.1
  obtain ⟨⟨k, hk⟩, -⟩ := hA.2.2.1
  have h1 : 1 ≤ (orbits g fun _ => PUnit.unit).ncard :=
    le_trans (hA.2.2.2.1.2 ⟨PUnit.unit⟩) hA.2.2.2.2.1
  have h2 := hE.2 ⟨k, rfl⟩
  dsimp only [orbitCountErased, realize] at hk h2
  omega

def orbitSource : Registration orbitArena.{u, v} (type_of% @ncard_orbits.{u, v}) where
  actual := orbitCountActual
  bridge := Iff.rfl
  variation := ⟨@ncard_orbits, orbitCountErased, orbitErased_rejected⟩
  sensitivity := sensitivity orbitArena.Law orbitCountActual orbitCountErased
    orbitErased_rejected
  dependence := orbitCountDependence

def orbitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ncard_orbits.{u, v}) (Realization orbitCountSignature.{u, v}) Unit Unit where
  unitName := .str ``ncard_orbits "audit"
  realizationName := ``orbitSource
  realizationSource := none
  generated := false
  arena := .source ⟨orbitArena⟩
  objectArena := .source ⟨orbitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source orbitArena ⟨orbitSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orbitCountSignature (fun _ p b => (orbits p.2.2 b).ncard)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.SkewProductOrbits
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The composite map of a word -/

private abbrev wordSignature :=
  signature OrbitParams.{u, v} (fun p => List p.2.1) (fun p => p.1 → p.1)

private def wordActual : Realization wordSignature.{u, v} :=
  realize wordSignature (fun _ p u => wordMap p.2.2 u) (fun e => nomatch e)

private def wordErased : Realization wordSignature.{u, v} :=
  realize wordSignature (fun _ _ _ => id) (fun e => nomatch e)

private abbrev wordArena : Arena where
  signature := wordSignature.{u, v}
  Law R := ∀ {A : Type u} {B : Type v} [Finite A] (g : B → A → A) {n : ℕ},
    Nat.card A - 1 ≤ n →
    ((∀ b : ℤ → B, (orbits g b).Subsingleton) ↔
      ∀ u : List B, u.length = n → ∀ a a', R.readout () ⟨A, B, g⟩ u a = wordMap g u a') ∧
    ((∀ b : ℤ → B, (orbits g b).Subsingleton) ↔
      ∀ (b b' : ℤ → B) (y y' : ℤ → A), y ∈ orbits g b → y' ∈ orbits g b' → ∀ k : ℤ,
        (∀ j, k < j + Nat.card A → j < k → b j = b' j) → y k = y' k)


private theorem wordErased_rejected : ¬ wordArena.{u, v}.Law wordErased := by
  intro h
  let g : PUnit.{v + 1} → ULift.{u} Bool → ULift.{u} Bool := fun _ _ => ⟨false⟩
  have hn : Nat.card (ULift.{u} Bool) - 1 ≤ 1 := by rw [card_ulift_bool]
  have hconst : ∀ u : List PUnit.{v + 1}, u.length = 1 → ∀ a a' : ULift.{u} Bool,
      wordMap g u a = wordMap g u a' := by
    intro u hu a a'
    match u, hu with
    | [_], _ => rfl
  have hsub := ((forall_subsingleton_orbits_iff g hn).1).2 hconst
  have := ((h g hn).1).1 hsub [PUnit.unit] rfl ⟨true⟩ ⟨true⟩
  exact absurd this (by decide)

private theorem wordDependence : ObservationalDependence wordSignature.{u, v} wordActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, PUnit.{v + 1}, fun _ _ => ⟨false⟩⟩, [], [PUnit.unit], ?_⟩
  intro h
  exact absurd (congrFun h ⟨true⟩) (by decide)

def wordSource : Registration wordArena.{u, v}
    (type_of% @forall_subsingleton_orbits_iff.{u, v}) where
  actual := wordActual
  bridge := Iff.rfl
  variation := ⟨@forall_subsingleton_orbits_iff, wordErased, wordErased_rejected⟩
  sensitivity := sensitivity wordArena.Law wordActual wordErased wordErased_rejected
  dependence := wordDependence

def wordAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@forall_subsingleton_orbits_iff.{u, v}) (Realization wordSignature.{u, v}) Unit Unit where
  unitName := .str ``forall_subsingleton_orbits_iff "audit"
  realizationName := ``wordSource
  realizationSource := none
  generated := false
  arena := .source ⟨wordArena⟩
  objectArena := .source ⟨wordArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source wordArena ⟨wordSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordSignature (fun _ p u => wordMap p.2.2 u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.SkewProductOrbits
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S1.Dynamics.Symbolic.SkewProductOrbits

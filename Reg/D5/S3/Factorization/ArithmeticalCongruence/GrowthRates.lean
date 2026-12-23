import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Factorization.ArithmeticalCongruence.GrowthRates
import Reg.Support.DependentFamily

/-! Source-bound observations of the three attained factorization extrema. -/

namespace Reg.D5.S3.Factorization.ArithmeticalCongruence.GrowthRates

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Factorization.ArithmeticalCongruence.Coordinates
open _root_.D5.S3.Factorization.ArithmeticalCongruence.GrowthRates
open LeanInformationAudit

open private max_support_attained min_max_multiplicity_attained min_length_attained
  support_le_max min_length_le lengthValues length_le_weight nonunit_pow
  from D5.S3.Factorization.ArithmeticalCongruence.GrowthRates

inductive Extremum where
  | support
  | multiplicity
  | length
  deriving DecidableEq

abbrev signature : Signature where
  Params := Σ _ : ℕ, ℕ
  State _ := ℕ
  Role := Extremum
  finiteRole := ⟨⟨([Extremum.support, .multiplicity, .length] : List Extremum), by decide⟩,
    fun i => by cases i <;> decide⟩
  nonemptyRole := ⟨.support⟩
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def extrema (i : Extremum) (p : signature.Params) (y : ℕ) : ℕ :=
  match i with
  | .support => maxSupport p.1 p.2 y
  | .multiplicity => minMaxMultiplicity p.1 p.2 y
  | .length => minLength p.1 p.2 y

noncomputable def actual : Realization signature :=
  realize signature extrema (fun e => nomatch e)

/-- Each coordinate is attained and bounds every factorization in the same fiber. -/
theorem actual_attains_extrema {a b y : ℕ} (hy : y = 1 ∨ Nonunit a b y) :
    (∃ f, IsFactorization a b y f ∧ supportLength f = actual.readout .support ⟨a, b⟩ y ∧
      ∀ g, IsFactorization a b y g → supportLength g ≤ actual.readout .support ⟨a, b⟩ y) ∧
    (∃ f, IsFactorization a b y f ∧ maxMultiplicity f = actual.readout .multiplicity ⟨a, b⟩ y ∧
      ∀ g, IsFactorization a b y g → actual.readout .multiplicity ⟨a, b⟩ y ≤ maxMultiplicity g) ∧
    (∃ f, IsFactorization a b y f ∧ ordinaryLength f = actual.readout .length ⟨a, b⟩ y ∧
      ∀ g, IsFactorization a b y g → actual.readout .length ⟨a, b⟩ y ≤ ordinaryLength g) := by
  obtain ⟨f, hf, hmax⟩ := max_support_attained hy
  obtain ⟨g, hg, hmult⟩ := min_max_multiplicity_attained hy
  obtain ⟨h, hh, hlen⟩ := min_length_attained hy
  refine ⟨⟨f, hf, hmax, fun _ => support_le_max⟩,
    ⟨g, hg, hmult, ?_⟩, ⟨h, hh, hlen, fun _ => min_length_le⟩⟩
  intro k hk
  change sInf (lengthValues a b y maxMultiplicity) ≤ maxMultiplicity k
  exact csInf_le (OrderBot.bddBelow _) ⟨k, hk, rfl⟩

/-- The three observations occur in the lower support bound, the local linear
lower bound, and the global uniform upper bound, respectively. -/
def arena : Arena where
  signature := signature
  Law R := ∀ {a b x : ℕ}
      (_ha : 0 < a) (_hb : 0 < b) (_hidem : a * a ≡ a [MOD b])
      (_hd : 1 < a.gcd b) (_hx : Nonunit a b x),
    let r := x.primeFactors.card
    let q := (a.gcd b).primeFactors.card
    (∃ C₁ C₂ N : ℕ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < N ∧ ∀ n : ℕ, N ≤ n →
      n ^ (r - 1) ≤ C₁ * (R.readout .support ⟨a, b⟩ (x ^ n)) ^ r ∧
      (maxSupport a b (x ^ n)) ^ r ≤ C₂ * n ^ (r - 1)) ∧
    (q = 1 → ∃ C E : ℕ, 0 < C ∧ 0 < E ∧ ∀ n : ℕ, 0 < n →
      n ≤ C * R.readout .multiplicity ⟨a, b⟩ (x ^ n) ∧
      minMaxMultiplicity a b (x ^ n) ≤ minLength a b (x ^ n) ∧
      minLength a b (x ^ n) ≤ E * n) ∧
    (2 ≤ q → ∃ C : ℕ, 0 < C ∧ ∀ y : ℕ, Nonunit a b y →
      1 ≤ minMaxMultiplicity a b y ∧
      minMaxMultiplicity a b y ≤ minLength a b y ∧ R.readout .length ⟨a, b⟩ y ≤ C)

private noncomputable def intervention (i : Extremum) : Realization signature :=
  realize signature
    (fun j p y => if j = i then (if i = .length then y else 0) else extrema j p y)
    (fun e => nomatch e)

private theorem two_nonunit : Nonunit 2 2 2 := ⟨by decide, by decide⟩

private theorem two_prime_count : (2 : ℕ).primeFactors.card = 1 := by
  rw [Nat.prime_two.primeFactors, Finset.card_singleton]

private theorem intervention_fails (i : Extremum) : ¬ arena.Law (intervention i) := by
  intro law
  cases i
  · obtain ⟨C₁, _, N, _, _, _, h⟩ :=
      (law (a := 2) (b := 2) (x := 2) (by decide) (by decide) (by decide) (by decide)
        two_nonunit).1
    have lower := (h N le_rfl).1
    change N ^ ((2 : ℕ).primeFactors.card - 1) ≤ C₁ * 0 ^ (2 : ℕ).primeFactors.card at lower
    simp [two_prime_count] at lower
  · have q : (Nat.gcd 2 2).primeFactors.card = 1 := two_prime_count
    obtain ⟨C, _, _, _, h⟩ :=
      (law (a := 2) (b := 2) (x := 2) (by decide) (by decide) (by decide) (by decide)
        two_nonunit).2.1 q
    have lower := (h 1 (by decide)).1
    change 1 ≤ C * 0 at lower
    omega
  · have six : Nonunit 6 6 6 := ⟨by decide, by decide⟩
    have q : 2 ≤ (Nat.gcd 6 6).primeFactors.card := by
      change 2 ≤ (2 * 3 : ℕ).primeFactors.card
      rw [Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      decide
    obtain ⟨C, _, h⟩ :=
      (law (a := 6) (b := 6) (x := 6) (by decide) (by decide) (by decide) (by decide) six).2.2 q
    have hy : Nonunit 6 6 (6 * (C + 1)) := by
      refine ⟨by omega, ?_⟩
      change (6 * (C + 1)) % 6 = 6 % 6
      omega
    have upper := (h _ hy).2.2
    change 6 * (C + 1) ≤ C at upper
    omega

private theorem atom_two_or_six {u : ℕ} (hu : u = 2 ∨ u = 6) : Atom 2 2 u := by
  refine ⟨?_, ?_⟩
  · rcases hu with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · rintro ⟨v, w, hv, hw, heq⟩
    have hv' := hv.1
    have hw' := hw.1
    have hvc := hv.2
    have hwc := hw.2
    change v % 2 = 2 % 2 at hvc
    change w % 2 = 2 % 2 at hwc
    have hprod : v * w ≤ 6 := by omega
    have hv₂ : 2 * v ≤ 6 := (Nat.mul_le_mul_right v (by omega : 2 ≤ w)).trans
      (by simpa [Nat.mul_comm] using hprod)
    have hw₂ : 2 * w ≤ 6 := (Nat.mul_le_mul_right w (by omega : 2 ≤ v)).trans hprod
    have hv_eq : v = 2 := by omega
    have hw_eq : w = 2 := by omega
    simp_all

private theorem support_changes : maxSupport 2 2 2 < maxSupport 2 2 12 := by
  obtain ⟨f, hf, hmax, _⟩ := (actual_attains_extrema (Or.inr two_nonunit)).1
  change supportLength f = maxSupport 2 2 2 at hmax
  have hsmall : maxSupport 2 2 2 ≤ 1 := by
    rw [← hmax]
    have hweight := length_le_weight hf
    rw [Nat.primeFactorsList_two] at hweight
    exact f.toFinset_card_le.trans hweight
  let g : Multiset ℕ := {2, 6}
  have hg : IsFactorization 2 2 12 g := by
    refine ⟨by simp [g], ?_⟩
    intro u hu
    exact atom_two_or_six (by simpa [g] using hu)
  have hlarge : 2 ≤ maxSupport 2 2 12 := support_le_max hg
  exact lt_of_le_of_lt hsmall (lt_of_lt_of_le (by decide) hlarge)

private theorem minima_change :
    ∃ y, Nonunit 2 2 y ∧
      minMaxMultiplicity 2 2 2 < minMaxMultiplicity 2 2 y ∧
      minLength 2 2 2 < minLength 2 2 y := by
  have q : (Nat.gcd 2 2).primeFactors.card = 1 := two_prime_count
  obtain ⟨C, _, _, _, bound⟩ :=
    (three_growth_rates (a := 2) (b := 2) (x := 2)
      (by decide) (by decide) (by decide) (by decide) two_nonunit).2.1 q
  let m := minMaxMultiplicity 2 2 2 + minLength 2 2 2
  let n := C * m + 1
  have hn : 0 < n := Nat.zero_lt_succ _
  obtain ⟨hlower, hcompare, _⟩ := bound n hn
  have hm : m < minMaxMultiplicity 2 2 (2 ^ n) := by
    by_contra! h
    have := (Nat.mul_le_mul_left C h).trans' hlower
    omega
  refine ⟨2 ^ n, nonunit_pow (by decide) two_nonunit hn, ?_, ?_⟩
  · exact (Nat.le_add_right ..).trans_lt hm
  · exact (Nat.le_add_left ..).trans_lt (hm.trans_le hcompare)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  · exact ⟨⟨2, 2⟩, 2, 12, support_changes.ne⟩
  · obtain ⟨y, _, hm, _⟩ := minima_change
    exact ⟨⟨2, 2⟩, 2, y, hm.ne⟩
  · obtain ⟨y, _, _, hl⟩ := minima_change
    exact ⟨⟨2, 2⟩, 2, y, hl.ne⟩

abbrev sourceScope := type_of% (@three_growth_rates)

noncomputable def family : Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨three_growth_rates, intervention .support, intervention_fails .support⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨intervention i, ?_, rfl, intervention_fails i⟩
      intro j h
      funext p y
      change Extremum at i j
      change (Σ _ : ℕ, ℕ) at p
      change ℕ at y
      change extrema j p y = if j = i then (if i = .length then y else 0) else extrema j p y
      split
      · next heq => exact (h heq).elim
      · rfl
    · intro e
      exact nomatch e
  dependence := dependence

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@three_growth_rates) (Realization signature) Unit Unit where
  unitName := `D5.S3.Factorization.ArithmeticalCongruence.GrowthRates.three_growth_rates.__information_unit
  realizationName := `Reg.D5.S3.Factorization.ArithmeticalCongruence.GrowthRates.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature extrema (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.ArithmeticalCongruence.GrowthRates
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "fn", "arg", "arg", "body", "arg", "body", "arg", "body",
          "arg", "arg", "arg", "body", "body", "fn", "arg", "arg", "arg", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["arg"]
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "arg", "fn", "arg", "body", "arg", "body", "arg", "body",
          "arg", "arg", "body", "body", "fn", "arg", "arg", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["arg"]
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "arg", "arg", "body", "arg", "body", "arg", "body", "body",
          "arg", "arg", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["arg"]
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Factorization.ArithmeticalCongruence.GrowthRates

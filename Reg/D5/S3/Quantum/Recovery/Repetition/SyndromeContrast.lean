import Reg.D5.S3.Quantum.Recovery.Repetition.OddRound
import D5.S3.Quantum.Recovery.Repetition.SyndromeContrast

/-! Source-bound readouts for the physical repetition syndrome and its sign statistic. -/

namespace Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeContrast

open scoped Matrix BigOperators
open Finset LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Recovery.Repetition.Round (checks weight)
open _root_.D5.S3.Quantum.Recovery.Repetition.SyndromeContrast
open _root_.Reg.D5.S3.Quantum.Recovery.Repetition.OddRound
  (readoutSignature oneRoleSensitivity)

set_option autoImplicit false

noncomputable section

abbrev Logical := Matrix (Fin 2) (Fin 2) ℂ

private def basisZero : Logical := !![1, 0; 0, 0]

private theorem basisZero_trace : basisZero.trace = 1 := by
  norm_num [basisZero, Matrix.trace, Fin.sum_univ_two]

private theorem baseline_zero (m : ℕ) :
    baseline (fun _ => 0) (fun _ => false : Syndrome m) = 1 := by
  classical
  unfold baseline
  rw [sum_eq_single ∅]
  · simp [weight]
  · intro E _ hE
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    apply prod_eq_zero (mem_univ j)
    simp [hj]
  · intro h
    apply (h ?_).elim
    exact mem_filter.mpr ⟨mem_univ _, funext fun j => by simp [checks]⟩

private theorem sin_zero_product (m : ℕ) : (∏ _ : Fin (m + 1), Real.sin 0) = 0 :=
  prod_eq_zero (mem_univ 0) (by simp)

private theorem born_two_zero (ρ : Logical) (hρ : ρ.trace = 1) :
    bornLaw (fun _ => 0) ρ (fun _ => false : Syndrome 1) = 1 := by
  rw [born_law_even (by decide) _ ρ hρ, baseline_zero]
  simp only [sin_zero_product, mul_zero, zero_mul, add_zero]

namespace Born

/-- At fixed length and rotation angles, observe the complete syndrome mass function. -/
abbrev signature :=
  readoutSignature (Σ m : ℕ, Fin (m + 1) → ℝ) (fun _ => Logical) (fun p => Syndrome p.1 → ℝ)

def actual : Realization signature :=
  realize signature (fun _ p ρ => bornLaw p.2 ρ) (fun e => nomatch e)

/-- Replace the selected mass function by zero at every input. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, fun _ => 0⟩, basisZero, 0, ?_⟩
  intro h
  have hs := congrFun h (fun _ => false)
  change bornLaw (fun _ => 0) basisZero (fun _ => false : Syndrome 1) =
    bornLaw (fun _ => 0) 0 (fun _ => false : Syndrome 1) at hs
  rw [born_two_zero basisZero basisZero_trace] at hs
  norm_num [bornLaw] at hs

abbrev oddArena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (_h : Odd (m + 1)) (θ : Fin (m + 1) → ℝ)
    (ρ : Logical) (_hρ : ρ.trace = 1) (s : Syndrome m),
    R.readout () ⟨m, θ⟩ ρ s = baseline θ s

abbrev evenArena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (_h : Even (m + 1)) (θ : Fin (m + 1) → ℝ)
    (ρ : Logical) (_hρ : ρ.trace = 1) (s : Syndrome m),
    R.readout () ⟨m, θ⟩ ρ s = baseline θ s +
      ((-1 : ℝ) ^ ((m + 1) / 2) / 2 ^ m) * chi s *
        (∏ j, Real.sin (θ j)) * logicalX ρ

/-- The selected occurrence is the first mass function in the TV sum. -/
abbrev tvArena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (_h : Even (m + 1)) (θ : Fin (m + 1) → ℝ)
    (ρ σ : Logical) (_hρ : ρ.trace = 1) (_hσ : σ.trace = 1),
    (1 / 2 : ℝ) * ∑ s, |R.readout () ⟨m, θ⟩ ρ s - bornLaw θ σ s| =
      (1 / 2 : ℝ) * |∏ j, Real.sin (θ j)| * |logicalX ρ - logicalX σ|

/-- The selected occurrence takes the let-bound plus projector as its state operand. -/
abbrev eigenstatesArena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (_h : Even (m + 1)) (θ : Fin (m + 1) → ℝ),
    let plus : Logical := (1 / 2 : ℂ) • !![1, 1; 1, 1]
    let minus : Logical := (1 / 2 : ℂ) • !![1, -1; -1, 1]
    (1 / 2 : ℝ) * ∑ s, |R.readout () ⟨m, θ⟩ plus s - bornLaw θ minus s| =
      |∏ j, Real.sin (θ j)|

private theorem oddRejected : ¬ oddArena.Law rejected := by
  intro h
  have hz := h (m := 0) (by decide) (fun _ => 0) basisZero basisZero_trace (fun _ => false)
  change (0 : ℝ) = baseline (fun _ => 0) (fun _ => false : Syndrome 0) at hz
  rw [baseline_zero] at hz
  norm_num at hz

private theorem evenRejected : ¬ evenArena.Law rejected := by
  intro h
  have hz := h (m := 1) (by decide) (fun _ => 0) basisZero basisZero_trace (fun _ => false)
  simp [rejected, realize, baseline_zero] at hz

private theorem zeroReadoutTV_pos (σ : Logical) (hσ : σ.trace = 1) :
    0 < (1 / 2 : ℝ) * ∑ s : Syndrome 1, |0 - bornLaw (fun _ => 0) σ s| := by
  have hterm : (1 : ℝ) ≤ ∑ s : Syndrome 1, |0 - bornLaw (fun _ => 0) σ s| := by
    have hle := single_le_sum
      (f := fun s : Syndrome 1 => |0 - bornLaw (fun _ => 0) σ s|)
      (fun s _ => abs_nonneg _) (mem_univ (fun _ => false))
    simpa only [born_two_zero σ hσ, zero_sub, abs_neg, abs_one] using hle
  linarith

private theorem tvRejected : ¬ tvArena.Law rejected := by
  intro h
  have hz := h (m := 1) (by decide) (fun _ => 0) basisZero basisZero basisZero_trace basisZero_trace
  change (1 / 2 : ℝ) * ∑ s : Syndrome 1, |0 - bornLaw (fun _ => 0) basisZero s| =
    (1 / 2 : ℝ) * |∏ _ : Fin 2, Real.sin 0| * |logicalX basisZero - logicalX basisZero| at hz
  have hp := zeroReadoutTV_pos basisZero basisZero_trace
  simp only [hz, sub_self, abs_zero, mul_zero, lt_self_iff_false] at hp

private theorem eigenstatesRejected : ¬ eigenstatesArena.Law rejected := by
  intro h
  let minus : Logical := (1 / 2 : ℂ) • !![1, -1; -1, 1]
  have htrace : minus.trace = 1 := by norm_num [minus, Matrix.trace, Fin.sum_univ_two]
  have hp := zeroReadoutTV_pos minus htrace
  have hz := h (m := 1) (by decide) (fun _ => 0)
  change (1 / 2 : ℝ) * ∑ s : Syndrome 1, |0 - bornLaw (fun _ => 0) minus s| =
    |∏ _ : Fin 2, Real.sin 0| at hz
  simp only [hz, sin_zero_product, abs_zero, lt_self_iff_false] at hp

def oddEvidence : Registration oddArena (type_of% (@born_law_odd)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@born_law_odd, rejected, oddRejected⟩
  sensitivity := oneRoleSensitivity (law := oddArena.Law) actual rejected oddRejected
  dependence := dependence

def oddRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@born_law_odd) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.SyndromeContrast.born_law_odd.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeContrast.Born.oddEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨oddArena⟩
  objectArena := .source ⟨oddArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source oddArena ⟨oddEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p ρ => bornLaw p.2 ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.SyndromeContrast
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def evenEvidence : Registration evenArena (type_of% (@born_law_even)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@born_law_even, rejected, evenRejected⟩
  sensitivity := oneRoleSensitivity (law := evenArena.Law) actual rejected evenRejected
  dependence := dependence

def evenRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@born_law_even) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.SyndromeContrast.born_law_even.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeContrast.Born.evenEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨evenArena⟩
  objectArena := .source ⟨evenArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source evenArena ⟨evenEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p ρ => bornLaw p.2 ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.SyndromeContrast
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def tvEvidence : Registration tvArena (type_of% (@born_law_even_tv)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@born_law_even_tv, rejected, tvRejected⟩
  sensitivity := oneRoleSensitivity (law := tvArena.Law) actual rejected tvRejected
  dependence := dependence

def tvRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@born_law_even_tv) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.SyndromeContrast.born_law_even_tv.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeContrast.Born.tvEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨tvArena⟩
  objectArena := .source ⟨tvArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source tvArena ⟨tvEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p ρ => bornLaw p.2 ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.SyndromeContrast
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg",
        "body", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def eigenstatesEvidence : Registration eigenstatesArena (type_of% (@x_eigenstates_even_tv)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@x_eigenstates_even_tv, rejected, eigenstatesRejected⟩
  sensitivity := oneRoleSensitivity (law := eigenstatesArena.Law) actual rejected eigenstatesRejected
  dependence := dependence

def eigenstatesRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@x_eigenstates_even_tv) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.SyndromeContrast.x_eigenstates_even_tv.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeContrast.Born.eigenstatesEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨eigenstatesArena⟩
  objectArena := .source ⟨eigenstatesArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source eigenstatesArena ⟨eigenstatesEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p ρ => bornLaw p.2 ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.SyndromeContrast
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "arg",
        "body", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Born

namespace Sign

/-- At fixed length, observe the two bin masses of the source pushforward. -/
abbrev signature := readoutSignature ℕ (fun m => Syndrome m → ℝ) (fun _ => Bool → ℝ)

def actual : Realization signature :=
  realize signature (fun _ m μ => @chiLaw m μ) (fun e => nomatch e)

/-- Swap the two bin assignments on the selected side of the comparison. -/
def rejected : Realization signature :=
  realize signature (fun _ m μ b => @chiLaw m μ (!b)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (ρ σ : Logical) (_hρ : ρ.trace = 1) (_hσ : σ.trace = 1),
    (1 / 2 : ℝ) * ∑ b, |R.readout () m (bornLaw θ ρ) b - chiLaw (bornLaw θ σ) b| =
      (1 / 2 : ℝ) * ∑ s, |bornLaw θ ρ s - bornLaw θ σ s|

private theorem chiLaw_no_checks (μ : Syndrome 0 → ℝ) :
    chiLaw μ false = μ (fun _ => false) ∧ chiLaw μ true = 0 := by
  classical
  let : Unique (Syndrome 0) :=
    ⟨⟨fun _ => false⟩, fun s => funext fun j => Fin.elim0 j⟩
  constructor
  · have h : (1 : ℝ) ≠ -1 := by norm_num
    simp only [chiLaw, chi, Nat.reduceAdd, Nat.reduceDiv, Finset.univ_eq_empty,
      Finset.prod_empty, h, decide_false, filter_true, Fintype.sum_unique]
    exact congrArg μ (funext fun j => Fin.elim0 j)
  · norm_num [chiLaw, chi]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, fun _ => 1, fun _ => 0, ?_⟩
  intro h
  have hf := congrFun h false
  change chiLaw (m := 0) (fun _ => 1) false = chiLaw (m := 0) (fun _ => 0) false at hf
  rw [(chiLaw_no_checks _).1, (chiLaw_no_checks _).1] at hf
  norm_num at hf

private theorem signRejected : ¬ arena.Law rejected := by
  intro h
  let θ : Fin 1 → ℝ := fun _ => 0
  let μ := bornLaw (m := 0) θ basisZero
  have hm : μ (fun _ => false) = 1 := by
    rw [show μ (fun _ => false) = baseline θ (fun _ => false) from
      born_law_odd (by decide) θ basisZero basisZero_trace _, baseline_zero]
  have hz := h (m := 0) θ basisZero basisZero basisZero_trace basisZero_trace
  change (1 / 2 : ℝ) * ∑ b, |chiLaw μ (!b) - chiLaw μ b| =
    (1 / 2 : ℝ) * ∑ s, |μ s - μ s| at hz
  rw [Fintype.sum_bool] at hz
  norm_num [(chiLaw_no_checks μ).1, (chiLaw_no_checks μ).2, hm] at hz

def signEvidence : Registration arena (type_of% (@chi_preserves_tv)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@chi_preserves_tv, rejected, signRejected⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected signRejected
  dependence := dependence

def signRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@chi_preserves_tv) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.SyndromeContrast.chi_preserves_tv.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeContrast.Sign.signEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨signEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m μ => @chiLaw m μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.SyndromeContrast
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg",
        "body", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sign


namespace WordBaseline

/-- At fixed length and angles, observe the baseline mass at one syndrome. -/
abbrev signature :=
  readoutSignature (Σ m : ℕ, Fin (m + 1) → ℝ) (fun p => Syndrome p.1) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p s => baseline p.2 s) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (θ : Fin (m + 1) → ℝ) (E : Finset (Fin (m + 1))),
    R.readout () ⟨m, θ⟩ (checks E) =
      weight (fun j => Real.cos (θ j)) E + weight (fun j => Real.cos (θ j)) Eᶜ

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h (m := 0) (fun _ => 0) ∅
  norm_num [rejected, realize, weight] at hz

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, fun _ => 0⟩, checks ∅, checks {0}, ?_⟩
  intro h
  change baseline (fun _ => 0) (checks (m := 1) ∅) =
    baseline (fun _ => 0) (checks (m := 1) {0}) at h
  have hfalse : checks (m := 1) ∅ = fun _ => false := by
    funext j
    simp [checks]
  rw [hfalse, baseline_zero, baseline_at_word] at h
  have zeroWeight (E : Finset (Fin 2)) (hE : E.Nonempty) :
      weight (fun _ => Real.cos 0) E = 0 := by
    obtain ⟨j, hj⟩ := hE
    unfold weight
    exact prod_eq_zero (mem_univ j) (by simp [hj])
  rw [zeroWeight {0} (by decide), zeroWeight ({0}ᶜ) (by decide)] at h
  norm_num at h

def evidence : Registration arena (type_of% (@baseline_at_word)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@baseline_at_word, rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dependence

def baseline_at_wordRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@baseline_at_word) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.SyndromeContrast.baseline_at_word.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeContrast.WordBaseline.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p s => baseline p.2 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.SyndromeContrast
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms baseline_at_wordRegistration

end WordBaseline

namespace WordSign

/-- At fixed length, observe the product of the disjoint check signs. -/
abbrev signature := readoutSignature ℕ Syndrome (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ m s => @chi m s) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (_h : Even (m + 1)) (E : Finset (Fin (m + 1))),
    R.readout () m (checks E) = (-1) ^ E.card

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hs := h (m := 1) (by decide) {0}
  norm_num [rejected, realize] at hs

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, checks ∅, checks {0}, ?_⟩
  intro h
  change chi (checks (m := 1) ∅) = chi (checks (m := 1) {0}) at h
  have he : Even (1 + 1) := by decide
  rw [chi_at_word he, chi_at_word he] at h
  norm_num at h

def evidence : Registration arena (type_of% (@chi_at_word)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@chi_at_word, rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dependence

def chi_at_wordRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@chi_at_word) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.SyndromeContrast.chi_at_word.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeContrast.WordSign.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m s => @chi m s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.SyndromeContrast
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms chi_at_wordRegistration

end WordSign

end
end Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeContrast

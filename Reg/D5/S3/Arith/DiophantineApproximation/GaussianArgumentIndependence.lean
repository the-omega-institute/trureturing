import D5.S3.Arith.DiophantineApproximation.GaussianArgumentIndependence
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

set_option autoImplicit false

open scoped Real

universe u

namespace Reg.D5.S3.Arith.DiophantineApproximation.GaussianArgumentIndependence

open _root_.D5.S3.Arith.DiophantineApproximation.GaussianArgumentIndependence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

/-- A Gaussian integer of prime norm is prime. -/
private theorem prime_of_norm {w : GaussianInt} {p : ℕ} (hp : p.Prime) (hw : w.norm.natAbs = p) :
    Prime w := by
  rw [← irreducible_iff_prime]
  refine ⟨fun h => hp.ne_one (hw ▸ Zsqrtd.norm_eq_one_iff.mpr h), fun a b hab => ?_⟩
  have h : a.norm.natAbs * b.norm.natAbs = p := by
    rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab, hw]
  rcases hp.eq_one_or_self_of_dvd _ ⟨_, h.symm⟩ with ha | ha
  · exact .inl (Zsqrtd.norm_eq_one_iff.mp ha)
  · refine .inr (Zsqrtd.norm_eq_one_iff.mp ?_)
    rw [ha] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [h, mul_one])

private abbrev exponentSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℤ)

private def exponentActual : Realization exponentSignature :=
  realize exponentSignature (fun _ _ m => m) (fun e => nomatch e)

/-- The positive exponents are replaced by `0`. -/
private def exponentConstant : Realization exponentSignature :=
  realize exponentSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem exponent_depends : ObservationalDependence exponentSignature exponentActual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℤ) ≠ 1
  exact zero_ne_one

private abbrev exponentArena : Arena where
  signature := exponentSignature
  Law R := ∀ {ι : Type u} (z : ι → GaussianInt),
    LinearIndependent ℚ (fun o : Option ι => o.elim (1 : ℝ) fun j => Complex.arg (z j) / π) ↔
      ¬ ∃ e : ι →₀ ℤ, e ≠ 0 ∧ ∃ n : ℤ,
        (e.prod fun j m => z j ^ (R.readout () () m).toNat * star (z j) ^ (-m).toNat) ^ 4 = n

/-- Without the positive exponents the vector `e = 1` would be a relation for `2 + i`, whose
argument is not a rational multiple of `π`. -/
private theorem exponent_rejected : ¬ exponentArena.{u}.Law exponentConstant := by
  intro h
  have hi := (linearIndependent_arg_prime_div_pi_iff
    (fun _ : PUnit.{u + 1} => (⟨2, 1⟩ : GaussianInt))
    (fun _ => prime_of_norm Nat.prime_five rfl)).mpr
    ⟨fun _ => ⟨5, Nat.prime_five, rfl, rfl⟩, fun _ _ _ => rfl⟩
  refine (h _).mp hi ⟨Finsupp.single PUnit.unit 1, by simp, 1, ?_⟩
  rw [Finsupp.prod_single_index]
  · change ((⟨2, 1⟩ : GaussianInt) ^ (0 : ℤ).toNat * star (⟨2, 1⟩ : GaussianInt) ^ (-1 : ℤ).toNat) ^ 4
      = ((1 : ℤ) : GaussianInt)
    simp
  · change (⟨2, 1⟩ : GaussianInt) ^ (0 : ℤ).toNat * star (⟨2, 1⟩ : GaussianInt) ^ (-0 : ℤ).toNat = 1
    simp

private abbrev residueSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def residueActual : Realization residueSignature :=
  realize residueSignature (fun _ _ p => p) (fun e => nomatch e)

/-- The congruence modulo `4` is tested on `1` instead of the norm. -/
private def residueConstant : Realization residueSignature :=
  realize residueSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem residue_depends : ObservationalDependence residueSignature residueActual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  exact zero_ne_one

private abbrev residueArena : Arena where
  signature := residueSignature
  Law R := ∀ {ι : Type u} (q : ι → GaussianInt), (∀ j, Prime (q j)) →
    (LinearIndependent ℚ (fun o : Option ι => o.elim (1 : ℝ) fun j => Complex.arg (q j) / π) ↔
      (∀ j, ∃ p : ℕ, p.Prime ∧ R.readout () () p % 4 = 1 ∧ (q j).norm = p) ∧
        Function.Injective fun j => (q j).norm)

/-- Without the congruence the prime `1 + i` of norm `2` would be admitted. -/
private theorem residue_rejected : ¬ residueArena.{u}.Law residueConstant := by
  intro h
  have hq : ∀ _ : PUnit.{u + 1}, Prime (⟨1, 1⟩ : GaussianInt) :=
    fun _ => prime_of_norm Nat.prime_two rfl
  have hi := (h (fun _ => ⟨1, 1⟩) hq).mpr
    ⟨fun _ => ⟨2, Nat.prime_two, rfl, rfl⟩, fun _ _ _ => rfl⟩
  obtain ⟨p, -, hp, hn⟩ := ((linearIndependent_arg_prime_div_pi_iff _ hq).mp hi).1 PUnit.unit
  have hn' : (2 : ℤ) = p := hn
  omega

def exponentFamily : Registration exponentArena.{u}
    (type_of% @linearIndependent_arg_div_pi_iff.{u}) where
  actual := exponentActual
  bridge := Iff.rfl
  variation := ⟨@linearIndependent_arg_div_pi_iff.{u}, exponentConstant, exponent_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ exponent_rejected
  dependence := exponent_depends

def exponentRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@linearIndependent_arg_div_pi_iff.{u}) (Realization exponentSignature) Unit Unit where
  unitName := `D5.S3.Arith.DiophantineApproximation.GaussianArgumentIndependence.linearIndependent_arg_div_pi_iff.__information_unit
  realizationName := `Reg.D5.S3.Arith.DiophantineApproximation.GaussianArgumentIndependence.exponentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exponentArena.{u}⟩
  objectArena := .source ⟨exponentArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exponentArena.{u} ⟨exponentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exponentSignature (fun _ _ m => m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.DiophantineApproximation.GaussianArgumentIndependence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "body", "arg", "arg", "body", "fn", "arg", "fn", "arg", "arg", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def residueFamily : Registration residueArena.{u}
    (type_of% @linearIndependent_arg_prime_div_pi_iff.{u}) where
  actual := residueActual
  bridge := Iff.rfl
  variation := ⟨@linearIndependent_arg_prime_div_pi_iff.{u}, residueConstant, residue_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ residue_rejected
  dependence := residue_depends

def residueRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@linearIndependent_arg_prime_div_pi_iff.{u}) (Realization residueSignature) Unit Unit where
  unitName := `D5.S3.Arith.DiophantineApproximation.GaussianArgumentIndependence.linearIndependent_arg_prime_div_pi_iff.__information_unit
  realizationName := `Reg.D5.S3.Arith.DiophantineApproximation.GaussianArgumentIndependence.residueFamily
  realizationSource := none
  generated := false
  arena := .source ⟨residueArena.{u}⟩
  objectArena := .source ⟨residueArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source residueArena.{u} ⟨residueFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize residueSignature (fun _ _ m => m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.DiophantineApproximation.GaussianArgumentIndependence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.DiophantineApproximation.GaussianArgumentIndependence

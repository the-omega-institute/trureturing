/- GID: D5/S0/Computability/GuardedRules/FractionCommutation
   generality: G
   mirror-B: D5/B/S0/Computability/GuardedRules/FractionCommutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two reduced FRACTRAN fractions commute exactly when they agree or three gcds are one. -/

import D5.S0.Computability.GuardedRules.Commutation
import Mathlib.Data.Nat.Factorization.Basic
import OmegaBuild.Commands
import OmegaMath.Computability.Fractran

/-!
# Commuting FRACTRAN fractions

A FRACTRAN program with the single fraction `A / D` sends `N` to `N A / D` if `D` divides `N` and
fixes every other `N`. On prime exponents this is the guarded rule whose added amounts are the
exponents of `A` and whose guard is given by the exponents of `D`, so the criterion for guarded
rules becomes a condition on three greatest common divisors.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.GuardedRules.FractionCommutation

open D5.S0.Computability.GuardedRules
open Omega.Fractran (advance exactQuotient exactQuotient_spec)

/-- The guarded rule of a fraction, with one register for each natural number. Only prime
registers are ever used. -/
private noncomputable def ofFraction (ρ : Omega.Fractran.Rule) : Commutation.Rule ℕ :=
  ⟨ρ.numerator.factorization, ρ.denominator.factorization⟩

private theorem numerator_pos (ρ : Omega.Fractran.Rule) : 0 < ρ.numerator := Nat.succ_pos _

private theorem denominator_pos (ρ : Omega.Fractran.Rule) : 0 < ρ.denominator := Nat.succ_pos _

private theorem advance_mul (ρ : Omega.Fractran.Rule) (q : ℕ) :
    advance (.cons ρ .nil) (ρ.denominator * q) = q * ρ.numerator := by
  have h := (exactQuotient_spec (ρ.denominator * q) ρ.denominatorPred q).2 rfl
  change Omega.Fractran.Result.rec (motive := fun _ => ℕ) _ (fun m => m)
    (Omega.Fractran.fireOrElse ρ .none (exactQuotient _ ρ.denominatorPred)) = _
  rw [h]
  rfl

private theorem advance_of_not_dvd (ρ : Omega.Fractran.Rule) {N : ℕ} (hN : ¬ ρ.denominator ∣ N) :
    advance (.cons ρ .nil) N = N := by
  change Omega.Fractran.Result.rec (motive := fun _ => ℕ) _ (fun m => m)
    (Omega.Fractran.fireOrElse ρ .none (exactQuotient _ ρ.denominatorPred)) = _
  cases h : exactQuotient N ρ.denominatorPred with
  | none => rfl
  | some q => exact absurd ⟨q, ((exactQuotient_spec N _ q).1 h).symm⟩ hN

private theorem advance_pos (ρ : Omega.Fractran.Rule) {N : ℕ} (hN : 0 < N) :
    0 < advance (.cons ρ .nil) N := by
  by_cases h : ρ.denominator ∣ N
  · obtain ⟨q, rfl⟩ := h
    rw [advance_mul]
    exact Nat.mul_pos (Nat.pos_of_mul_pos_left hN) (numerator_pos ρ)
  · rwa [advance_of_not_dvd ρ h]

private theorem factorization_advance (ρ : Omega.Fractran.Rule) {N : ℕ} (hN : 0 < N) :
    (advance (.cons ρ .nil) N).factorization = (ofFraction ρ).T N.factorization := by
  by_cases h : ρ.denominator ∣ N
  · have hle : (ofFraction ρ).d ≤ N.factorization :=
      (Nat.factorization_le_iff_dvd (denominator_pos ρ).ne' hN.ne').2 h
    obtain ⟨q, rfl⟩ := h
    have hq : 0 < q := Nat.pos_of_mul_pos_left hN
    rw [advance_mul, Nat.factorization_mul hq.ne' (numerator_pos ρ).ne', Commutation.Rule.T,
      ite_eq_left hle, Nat.factorization_mul (denominator_pos ρ).ne' hq.ne']
    simp [ofFraction]
  · rw [advance_of_not_dvd ρ h, Commutation.Rule.T, ite_eq_right]
    exact mt (Nat.factorization_le_iff_dvd (denominator_pos ρ).ne' hN.ne').1 h

private theorem reduced_ofFraction {ρ : Omega.Fractran.Rule}
    (h : ρ.numerator.Coprime ρ.denominator) : (ofFraction ρ).Reduced := by
  intro p
  by_contra hne
  obtain ⟨h1, h2⟩ := not_or.1 (mt Nat.mul_eq_zero.2 hne)
  have hp : p.Prime := by
    by_contra hp
    exact h1 (Nat.factorization_eq_zero_of_not_prime _ hp)
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt
    (Nat.dvd_of_factorization_pos h1) (Nat.dvd_of_factorization_pos h2) h

private theorem ofFraction_injective : Function.Injective ofFraction := by
  intro ρ σ h
  have h1 : ρ.numerator = σ.numerator :=
    Nat.eq_of_factorization_eq (numerator_pos ρ).ne' (numerator_pos σ).ne'
      (DFunLike.congr_fun (congrArg Commutation.Rule.a h))
  have h2 : ρ.denominator = σ.denominator :=
    Nat.eq_of_factorization_eq (denominator_pos ρ).ne' (denominator_pos σ).ne'
      (DFunLike.congr_fun (congrArg Commutation.Rule.d h))
  cases ρ
  cases σ
  exact congrArg₂ _ (Nat.succ_injective h1) (Nat.succ_injective h2)

private theorem mem_conflictSet_ofFraction {ρ σ : Omega.Fractran.Rule} {p : ℕ} :
    p ∈ Commutation.conflictSet (ofFraction ρ) (ofFraction σ) ↔
      p.Prime ∧ p ∣ ρ.denominator.gcd σ.denominator * ρ.numerator.gcd σ.denominator *
        σ.numerator.gcd ρ.denominator := by
  by_cases hp : p.Prime
  · have e : ∀ {n : ℕ}, 0 < n → (n.factorization p ≠ 0 ↔ p ∣ n) := fun {n} hn =>
      ⟨Nat.dvd_of_factorization_pos, fun h => (hp.factorization_pos_of_dvd hn.ne' h).ne'⟩
    simp only [Commutation.conflictSet, ofFraction, Set.mem_union, Set.mem_inter_iff,
      Finset.mem_coe, Finsupp.mem_support_iff, e (numerator_pos _), e (denominator_pos _), hp,
      true_and, hp.dvd_mul, Nat.dvd_gcd_iff]
  · have e : ∀ n : ℕ, n.factorization p = 0 := fun n =>
      Nat.factorization_eq_zero_of_not_prime n hp
    simp [Commutation.conflictSet, ofFraction, hp]

/-- For two reduced fractions `A / D` and `A' / D'`, the one-fraction FRACTRAN programs commute as
maps on the natural numbers iff the fractions are equal or
`gcd (D, D') = gcd (A, D') = gcd (A', D) = 1`; a common factor of `A` and `A'` is harmless.
If the fractions differ, then for every prime `p` dividing one of the three gcds the two orders of
application give different results at the positive integer `D D' / p`. -/
theorem advance_commute_iff {ρ σ : Omega.Fractran.Rule}
    (hρ : ρ.numerator.Coprime ρ.denominator) (hσ : σ.numerator.Coprime σ.denominator) :
    (Function.Commute (advance (.cons ρ .nil)) (advance (.cons σ .nil)) ↔
      ρ = σ ∨ (ρ.denominator.Coprime σ.denominator ∧ ρ.numerator.Coprime σ.denominator ∧
        σ.numerator.Coprime ρ.denominator)) ∧
    (ρ ≠ σ → ∀ p : ℕ, p.Prime →
      p ∣ ρ.denominator.gcd σ.denominator * ρ.numerator.gcd σ.denominator *
        σ.numerator.gcd ρ.denominator →
      advance (.cons ρ .nil) (advance (.cons σ .nil) (ρ.denominator * σ.denominator / p)) ≠
        advance (.cons σ .nil) (advance (.cons ρ .nil) (ρ.denominator * σ.denominator / p))) := by
  have hrule := Commutation.commute_iff_of_reduced (reduced_ofFraction hρ) (reduced_ofFraction hσ)
  have witness : ρ ≠ σ → ∀ p : ℕ, p.Prime →
      p ∣ ρ.denominator.gcd σ.denominator * ρ.numerator.gcd σ.denominator *
        σ.numerator.gcd ρ.denominator →
      advance (.cons ρ .nil) (advance (.cons σ .nil) (ρ.denominator * σ.denominator / p)) ≠
        advance (.cons σ .nil) (advance (.cons ρ .nil) (ρ.denominator * σ.denominator / p)) := by
    intro hne p hp hdvd he
    have hpD : p ∣ ρ.denominator * σ.denominator := by
      rcases (hp.dvd_mul.1 hdvd).imp_left hp.dvd_mul.1 with (h | h) | h
      · exact (h.trans (Nat.gcd_dvd_left _ _)).mul_right _
      · exact (h.trans (Nat.gcd_dvd_right _ _)).mul_left _
      · exact (h.trans (Nat.gcd_dvd_right _ _)).mul_right _
    have hDD := Nat.mul_pos (denominator_pos ρ) (denominator_pos σ)
    have hN : 0 < ρ.denominator * σ.denominator / p :=
      Nat.div_pos (Nat.le_of_dvd hDD hpD) hp.pos
    have hfac : (ρ.denominator * σ.denominator / p).factorization =
        (ofFraction ρ).d + (ofFraction σ).d - Finsupp.single p 1 := by
      rw [Nat.factorization_div hpD,
        Nat.factorization_mul (denominator_pos ρ).ne' (denominator_pos σ).ne', hp.factorization]
      rfl
    have h1 := congrArg Nat.factorization he
    rw [factorization_advance ρ (advance_pos σ hN), factorization_advance σ hN,
      factorization_advance σ (advance_pos ρ hN), factorization_advance ρ hN, hfac] at h1
    exact hrule.2 (ofFraction_injective.ne hne) p (mem_conflictSet_ofFraction.2 ⟨hp, hdvd⟩) h1
  refine ⟨⟨fun hc => ?_, fun hor N => ?_⟩, witness⟩
  · by_contra hcon
    obtain ⟨hne, hg⟩ := not_or.1 hcon
    have hg1 : ρ.denominator.gcd σ.denominator * ρ.numerator.gcd σ.denominator *
        σ.numerator.gcd ρ.denominator ≠ 1 := by
      intro h1
      rw [mul_eq_one, mul_eq_one] at h1
      exact hg ⟨h1.1.1, h1.1.2, h1.2⟩
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hg1
    exact witness hne p hp hdvd (hc _)
  · rcases N.eq_zero_or_pos with rfl | hN
    · have h0 : ∀ τ : Omega.Fractran.Rule, advance (.cons τ .nil) 0 = 0 := fun τ => by
        simpa using advance_mul τ 0
      simp only [h0]
    · have hcomm : Function.Commute (ofFraction ρ).T (ofFraction σ).T := by
        refine hrule.1.2 (hor.imp (congrArg ofFraction) fun ⟨h1, h2, h3⟩ => ?_)
        rw [Set.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hpp, hdvd⟩ := mem_conflictSet_ofFraction.1 hp
        rw [h1, h2, h3] at hdvd
        exact hpp.one_lt.ne' (Nat.dvd_one.1 hdvd)
      refine Nat.eq_of_factorization_eq (advance_pos ρ (advance_pos σ hN)).ne'
        (advance_pos σ (advance_pos ρ hN)).ne' fun p => DFunLike.congr_fun ?_ p
      rw [factorization_advance ρ (advance_pos σ hN), factorization_advance σ hN,
        factorization_advance σ (advance_pos ρ hN), factorization_advance ρ hN]
      exact hcomm _

end D5.S0.Computability.GuardedRules.FractionCommutation

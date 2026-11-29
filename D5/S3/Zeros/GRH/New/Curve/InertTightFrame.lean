/- GID: D5/S3/Zeros/GRH/New/Curve/InertTightFrame
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/New/Curve/InertTightFrame
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integrality and Frobenius pairing of tight-frame rows at inert primes. -/

import D5.S3.Zeros.GRH.New.Data.InertCyclotomicFrobenius
import D5.S3.Zeros.GRH.Lib.General.Algebra.JetChainRule
import OmegaBuild.Commands

/-! Tight-frame rows in the standard adelic lattice and their pairing after inert Frobenius. -/

compile_only_with_mathlib

open ComplexConjugate Finset NumberField Polynomial IsCyclotomicExtension cyclotomic
  RingOfIntegers

namespace InertTightFrame

noncomputable section

variable {E : Type} [Field E]

private lemma derivative_dvd_conductor {N : ℕ} (hN : 0 < N) {z : 𝓞 E} (hz : IsPrimitiveRoot z N) :
    (cyclotomic N (𝓞 E)).derivative.eval z ∣ (N : 𝓞 E) := by
  have hz0 : (cyclotomic N (𝓞 E)).eval z = 0 := hz.isRoot_cyclotomic hN
  have hd := congr($((cyclotomic.dvd_X_pow_sub_one N _).choose_spec).derivative.eval z * z)
  simp [hz0, derivative_pow, mul_assoc] at hd
  rw [← pow_succ, Nat.sub_add_cancel hN, hz.pow_eq_one, mul_one] at hd
  exact ⟨_, by simpa [mul_assoc] using hd⟩

private lemma conductor_mul_integral {N : ℕ} {a : 𝓞 E} (hdiv : a ∣ (N : 𝓞 E))
    [NumberField E] (S : Set (FinPlace E)) (w : E)
    (hw : (algebraMap E (𝔸f E) a.val * idem S + (1 - idem S)) * algebraMap E (𝔸f E) w ∈ Ô E) :
    IsIntegral ℤ ((N : E) * w) := by
  obtain ⟨c, hc⟩ := hdiv
  let f := algebraMap E (𝔸f E)
  let A := f a.val
  let C := f c.val
  let I := idem S
  have hN : (N : 𝔸f E) = A * C := by
    simpa [A, C, f] using congrArg (fun x : 𝓞 E ↦ f x.val) hc
  have hI : I * I = I := idem_mul_self S
  have ha' : (A * I + (1 - I)) * (C * I + (N : 𝔸f E) * (1 - I)) = N := by
    rw [hN]
    linear_combination (A * C - A * A * C - C + A * C) * hI
  apply algebraMap_mem_Ô.mp
  simp only [map_mul, map_natCast]
  rw [← ha']
  have hfactor : C * I + (N : 𝔸f E) * (1 - I) ∈ Ô E :=
    add_mem (mul_mem (coe_mem_Ô c) (idem_mem_Ô S))
      (mul_mem (natCast_mem _ _) (sub_mem (one_mem _) (idem_mem_Ô S)))
  rw [mul_right_comm]
  exact mul_mem hw hfactor

end

set_option maxHeartbeats 1800000

noncomputable section

variable {d N p : ℕ} [PrimeSevenModEight d] [NeZero N] [Fact p.Prime] [PadicPlace p]
local notation "K" => QuadField d
local notation "E" => CyclotomicField N K
local notation "V" => valRingCp p
local notation "zetaE" => zeta N K (E)

/-- The inverse of the standard lattice idele has component Φ_N′(ζ_N) at finite places
containing the quadratic integer (1 + √−d)/2 and component 1 elsewhere. -/
def latticeInverse : 𝔸f (E) :=
  let S : Set (FinPlace (E)) :=
    {v | algebraMap (𝓞 K) (𝓞 (E)) (QuadField.c₀ d) ∈ v.1}
  let derivative := (cyclotomic N (𝓞 (E))).derivative.eval (zeta_spec N K (E)).toInteger
  algebraMap E (𝔸f (E)) derivative.val * idem S + (1 - idem S)

/-- The conductor clears the denominators of a tight frame in the standard lattice.
At every odd inert prime coprime to the conductor, all scaled conjugate rows are integral.
An odd Frobenius iterate pairs each row with the row obtained by precomposing its CM
embedding with the cyclotomic automorphism of exponent −p^e. -/
theorem exists_rows_frobenius {J : Type} [Fintype J] {w : J → E} {m : J → ℕ} {M : ℕ}
    (hNd : N.Coprime d) (hpN : p.Coprime N) (hp2 : p ≠ 2) (hinert : chiK d p = -1)
    (hw : ∀ i, latticeInverse (d := d) (N := N) *
      algebraMap E (𝔸f (E)) (w i) ∈ Ô (E))
    (hgram : ∀ u v : E →ₐ[K] ℂ, ∑ i, (m i : ℂ) * (u (w i) * conj (v (w i))) =
      if u = v then (M : ℂ) else 0) (β : V) :
    ∃ z : (E →ₐ[K] ℂ) → J → V,
      (∀ v i, (z v i : ℂ_[p]) = (β : ℂ_[p]) * ιₚ (conj (v (w i)))) ∧
      ∀ e : ℕ, Odd e → ∃ σ : E ≃ₐ[K] E,
        σ zetaE = zetaE ^ (-(p : ℤ) ^ e) ∧
        ∀ (R : Type) [CommRing R] [CharP R p] (g : V →+* R) (u v : E →ₐ[K] ℂ),
          ∑ i, (m i : R) * (g (z u i) ^ p ^ e * g (z v i)) =
          if u.comp σ.toAlgHom = v then g β ^ (p ^ e + 1) * (M : R) else 0 := by
  classical
  have hdiv := derivative_dvd_conductor (NeZero.pos N)
    (zeta_spec N K (E)).toInteger_isPrimitiveRoot
  let x (i : J) : 𝓞 (E) :=
    ⟨(N : E) * w i, conductor_mul_integral hdiv _ _ (by simpa only [latticeInverse] using hw i)⟩
  let f (v : E →ₐ[K] ℂ) : 𝓞 (E) →+* V :=
    (((ιₚ.comp v.toRingHom).comp (algebraMap (𝓞 (E)) (E))).codRestrict (V)
      (norm_ringOfIntegers_le (ιₚ.comp v.toRingHom)))
  have hunit : IsUnit (N : V) := isUnit_integer_iff_norm_eq_one.2 (by
    change ‖(N : ℂ_[p])‖ = 1
    exact hpN.norm_natCast_eq_one ℂ_[p])
  obtain ⟨n, hn⟩ := hunit
  let b : V := β * ↑n⁻¹
  have hb : b * (N : V) = β := by rw [← hn]; simp [b, mul_assoc]
  have hf (v : E →ₐ[K] ℂ) (i : J) :
      (f v (x i) : ℂ_[p]) = (N : ℂ_[p]) * ιₚ (v (w i)) := by
    change ιₚ (v ((N : E) * w i)) = _
    simp
  have hfstar (v : E →ₐ[K] ℂ) (i : J) :
      (f v (star (x i)) : ℂ_[p]) = (N : ℂ_[p]) * ιₚ (conj (v (w i))) := by
    change ιₚ (v.toRingHom (star ((N : E) * w i))) = _
    rw [map_star_complex]
    simp
  refine ⟨fun v i ↦ b * f v (star (x i)), ?_, ?_⟩
  · intro v i
    change (b : ℂ_[p]) * (f v (star (x i)) : ℂ_[p]) = _
    rw [hfstar, ← mul_assoc]
    exact congrArg (fun t : V ↦ (t : ℂ_[p])) hb ▸ rfl
  intro e he
  obtain ⟨σ, hσ, hF⟩ := InertCyclotomicFrobenius.exists_partner_frobenius hNd hpN hp2 hinert he
  refine ⟨σ, hσ, ?_⟩
  intro R _ _ g u v
  have hF' (i : J) : g (f u (star (x i))) ^ p ^ e = g (f (u.comp σ.toAlgHom) (x i)) := by
    have h := (hF R (g.comp (f u)) (star (x i))).symm
    change g (f u (star (x i))) ^ p ^ e =
      g (f u (RingOfIntegers.mapRingHom σ.toRingHom
        (star (star (x i))))) at h
    rw [star_star] at h
    exact h
  have hG : ∑ i, (m i : V) * (f (u.comp σ.toAlgHom) (x i) * f v (star (x i))) =
      if u.comp σ.toAlgHom = v then (N : V) * (N : V) * (M : V) else 0 := by
    apply Subtype.ext
    change (valRingCp p).subtype _ = (valRingCp p).subtype _
    simp only [map_sum, map_natCast, map_mul]
    simp_rw [show ∀ y : V, (valRingCp p).subtype y = (y : ℂ_[p]) from fun _ ↦ rfl, hf, hfstar]
    have hc := congrArg (fun t : ℂ ↦ (N : ℂ_[p]) * (N : ℂ_[p]) * ιₚ t)
      (hgram (u.comp σ.toAlgHom) v)
    by_cases h : u.comp σ.toAlgHom = v
    all_goals
      simp only [h, if_true, if_false, map_sum, map_natCast, map_mul, map_zero, mul_zero, mul_sum]
        at hc ⊢
      refine Eq.trans (Finset.sum_congr rfl (fun i _ ↦ ?_)) hc
      ring
  have hR : ∑ i, (m i : R) * (g (f (u.comp σ.toAlgHom) (x i)) * g (f v (star (x i)))) =
      if u.comp σ.toAlgHom = v then (N : R) * (N : R) * (M : R) else 0 := by
    have h := congrArg g hG
    by_cases hv : u.comp σ.toAlgHom = v <;>
      simpa only [hv, if_true, if_false, map_sum, map_mul, map_natCast, map_zero] using h
  have hnR : (N : R) ^ p ^ e = (N : R) := map_natCast (iterateFrobenius R p e) N
  have hbR : g b * (N : R) = g β := by simpa using congrArg g hb
  simp only [map_mul, mul_pow, hF']
  rw [show (∑ i, (m i : R) * ((g b ^ p ^ e * g (f (u.comp σ.toAlgHom) (x i))) *
      (g b * g (f v (star (x i)))))) =
      (g b ^ p ^ e * g b) * ∑ i, (m i : R) *
        (g (f (u.comp σ.toAlgHom) (x i)) * g (f v (star (x i)))) by
    rw [mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring]
  rw [hR, mul_ite, mul_zero]
  congr 1
  rw [pow_succ, ← hbR, mul_pow, hnR]
  ring

end

end InertTightFrame

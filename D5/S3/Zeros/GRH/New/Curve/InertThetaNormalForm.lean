/- GID: D5/S3/Zeros/GRH/New/Curve/InertThetaNormalForm
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/New/Curve/InertThetaNormalForm
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Translated multivariate theta products at inert primes coprime to the conductor. -/

-- The power-series argument adapts New.Curve.ThetaProducts in the compact Dirichlet GRH proof.
-- Source: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/ThetaProducts.lean
-- Apache 2.0 license, notice and attribution: docs/reports/third-party/grh-lean/
import D5.S3.Zeros.GRH.New.Curve.FormalParameterInertNormalForm
import D5.S3.Zeros.GRH.New.Curve.InertTightFrame
import D5.S3.Zeros.GRH.New.Curve.ThetaProducts
import OmegaBuild.Commands

/-! Translated theta products on the coprime-conductor inert lattice. The power-series
argument is adapted from the compact `ThetaProducts.lean` of Levent Alpöge. -/

compile_only_with_mathlib

open MvPowerSeries Finset ComplexConjugate NumberField IsLocalRing CharP
  IsCyclotomicExtension MvPowerSeries.LinearTopology

noncomputable section

namespace InertThetaNormalForm

attribute [local simp] subst_comp_subst_apply subst_mul subst_smul constantCoeff_subst_eq_zero
  sum_pow_char_pow smul_sum pderiv_X sum_pow_char smul_pow Real.rpow_neg norm_p_eq_inv

variable {d N p : ℕ} [PrimeSevenModEight d] [NeZero N] [Fact p.Prime] [PadicPlace p]

local notation "K" => QuadField d
local notation "E" => CyclotomicField N K
local notation "V" => valRingCp p
local notation "Emb" => (E →ₐ[K] ℂ)
local notation "ζ" => zeta N K (E)

omit [PrimeSevenModEight d] in
private lemma same_cyclotomic_automorphism {σ τ : E ≃ₐ[K] E} (h : σ ζ = τ ζ) : σ = τ := by
  apply algEquiv_eq_of_apply_eq (S := {N})
  intro n hn _
  have hn' : n = N := by simpa using hn
  subst n
  exact ⟨ζ, zeta_spec N K E, h⟩

set_option maxHeartbeats 4000000 in
open Classical in
theorem translated_products (curve : CMLattice d) (hp5 : 5 ≤ p) (hinert : chiK d p = -1)
    (hNd : N.Coprime d) (hpN : p.Coprime N) :
    ∃ (ϖ : ℂ_[p]) (π : V) (partner : ℕ → Emb → Emb),
      ‖ϖ‖ = p ^ (-nonsplitWeight d p) ∧ ‖π.1‖ = (p : ℝ)⁻¹ ∧
      (∀ j, Odd j → ∃ σ : E ≃ₐ[K] E, σ ζ = ζ ^ (-(p : ℤ) ^ j) ∧
        ∀ u, partner j u = u.comp σ.toAlgHom) ∧
      ∀ {J I : Type} [Fintype J] [Fintype I] (w : J → E) (m : J → ℕ) (M n : ℕ)
        (b : ℂ) (y : J × I → ℂ),
        p.Coprime M → p.Coprime n → ‖ιₚ b‖ ≤ 1 →
        (∀ i, n * y i ∈ curve.Λ) →
        (∀ i, InertTightFrame.latticeInverse (d := d) (N := N) *
          algebraMap E (𝔸f E) (w i) ∈ Ô E) →
        (∀ u v : Emb, ∑ i, (m i : ℂ) * (u (w i) * conj (v (w i))) =
          if u = v then (M : ℂ) else 0) →
        let Θ : MvPowerSeries (Emb × I) ℂ_[p] := ∏ i : J × I,
          ((taylorVia ιₚ (curve.twistedTranslate 1 (y i) curve.θ)).subst
            (linearSeries fun (u, k) ↦ if k = i.2 then ιₚ (b * conj (u (w i.1))) else 0)) ^ m i.1
        (∀ B, IsIntegralOnNullCone partner {j ≤ p.log B | Odd j} ϖ π B Θ) ∧
        (‖ιₚ b‖ = 1 → ∃ (κ : ℂ_[p]) (Ψ U : MvPowerSeries (Emb × I) V),
          ‖κ‖ = p ^ (1 - 1 / (p - 1) : ℝ) ∧ constantCoeff Ψ = 0 ∧
          Θ.rescale (fun _ ↦ ϖ) = expSubst (κ • seriesToCp Ψ) * seriesToCp U ∧
          ∀ x a, (pderiv x (Ψ.map (residue _))).coeff a ≠ 0 ↔
            ∃ (j : ℕ) (v : Emb × I), Odd j ∧ (partner j v.1, v.2) = x ∧ a = .single v (p ^ j)) := by
  have primeP : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  obtain ⟨e, ϖ, π, S, A, ⟨_, hϖ, hπle, hπlt, S0, ε, _⟩, hnormal⟩ :=
    curve.exists_formal_parameter_inert hp5 hinert
  obtain ⟨u₀, u₁, u₂, R, ψ, hπ, ⟨rfl, rfl, hu₁⟩, rfl, ψ0, hV⟩ := hnormal
  have hπ' : ‖π.1‖ = (p : ℝ)⁻¹ := by
    simpa [hinert, show (-(1 : ℝ) - 1) / 2 = -1 by norm_num] using hπ
  have hpartner (j : ℕ) (hj : Odd j) :=
    InertCyclotomicFrobenius.exists_partner_frobenius.{0} hNd hpN hp2 hinert hj
  let σ (j : ℕ) (hj : Odd j) := (hpartner j hj).choose
  let partner (j : ℕ) (u : Emb) : Emb := if hj : Odd j then u.comp (σ j hj).toAlgHom else u
  refine ⟨ϖ, π, partner, hϖ, hπ', fun j hj ↦ ⟨σ j hj, (hpartner j hj).choose_spec.1,
    fun u ↦ dite_eq_left hj⟩, ?_⟩
  intro J I _ _ w m M n b y hM hn hb hy hw hG Θ
  let W := Σ i : J, Fin (m i)
  let G (i : W × I) : MvPowerSeries (Emb × I) ℂ_[p] :=
    (taylorVia ιₚ (curve.twistedTranslate 1 (y (i.1.1, i.2)) curve.θ)).subst
      (linearSeries fun (u, k) ↦ if k = i.2 then ιₚ (b * conj (u (w i.1.1))) else 0)
  have hΘ : Θ = ∏ i : W × I, G i := by
    simp [Θ, G, W, Fintype.prod_prod_type, Fintype.prod_sigma, ← Finset.prod_pow]
  let seed := u₁ • S ^ (p + 1) + u₂ • S ^ (p + p ^ 2) + π • R
  have seed0 : (seriesToCp seed).constantCoeff = 0 := by simpa [seed] using ψ0
  obtain ⟨scale, κ, ⟨hscale, hκ⟩, hv⟩ := hV n hn
  have hκ' : ‖κ‖ = p ^ (1 - 1 / (p - 1) : ℝ) := by simpa [hinert] using hκ
  choose U hU using fun i : W × I ↦ hv (y (i.1.1, i.2)) (hy (i.1.1, i.2))
  let β : V := ⟨scale * ιₚ b, by
    change ‖scale * ιₚ b‖ ≤ 1
    simpa [norm_mul, hscale] using hb⟩
  obtain ⟨z, hz, frame⟩ := InertTightFrame.exists_rows_frobenius hNd hpN hp2 hinert
    (J := W) (w := fun i ↦ w i.1) (m := fun _ ↦ 1) (M := M) (fun i ↦ hw i.1)
    (by
      intro u v
      simpa [W, Fintype.sum_sigma, nsmul_eq_mul] using hG u v) β
  have hF (Q : Type) [CommRing Q] [CharP Q p] (g : V →+* Q) (j : ℕ) (hj : Odd j)
      (u v : Emb) : ∑ i : W, g (z u i) ^ p ^ j * g (z v i) =
        if partner j u = v then g β ^ p ^ j * g β * (M : Q) else 0 := by
    obtain ⟨τ, hτ, hτF⟩ := frame j hj
    have hσ : τ = σ j hj := same_cyclotomic_automorphism (hτ.trans (hpartner j hj).choose_spec.1.symm)
    simpa [hσ, partner, hj, pow_succ, mul_assoc] using hτF Q g u v
  let L (i : W × I) : MvPowerSeries (Emb × I) V := ∑ u : Emb, z u i.1 • X (u, i.2)
  have hL (i : W × I) : constantCoeff (L i) = 0 := by simp [L]
  let c (i : W × I) := @PowerSeries.substAlgHom V _ _ V _ _ (L i) (by simp [hL])
  let Ψ := ∑ i, c i seed
  have cX i : c i .X = _ := substAlgHom_X ..
  have S0' : PowerSeries.constantCoeff S = 0 := by simpa [constantCoeff_map, PowerSeries.constantCoeff_eq] using S0
  have hseed0 : PowerSeries.constantCoeff seed = 0 := by
    simpa [constantCoeff_map, PowerSeries.constantCoeff_eq] using seed0
  have constant_subst (i : W × I) (f : PowerSeries V) (hf : f.constantCoeff = 0) :
      constantCoeff (c i f) = 0 := by
    have hc := congrFun (PowerSeries.coe_substAlgHom
      (PowerSeries.HasSubst.of_constantCoeff_zero (hL i))) f
    rw [show c i f = f.subst (L i) from hc]
    exact PowerSeries.constantCoeff_subst_eq_zero (hL i) f hf
  have cS (i : W × I) : constantCoeff (c i S) = 0 := constant_subst i S S0'
  have hΨ0 : constantCoeff Ψ = 0 := by
    simp [Ψ, constant_subst _ _ hseed0]
  let U' := ∏ i, c i (U i)
  have productFactor : Θ.rescale (fun _ ↦ ϖ) = expSubst (κ • seriesToCp Ψ) * seriesToCp U' := by
    rw [hΘ]
    simp only [map_prod, G, rescale_subst_linearSeries, hU]
    simp (disch := simp [*]) [c, Ψ, U', map_subst, expSubst_sum, *, PowerSeries.substAlgHom, -map_mul]
    simp [seed, L, linearSeries, *, PowerSeries.subst, Fintype.sum_prod_type, mul_smul, β, mul_assoc]
    left
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [← smul_add]
    have hA : PowerSeries.HasSubst (κ • seriesToCp seed) := .of_constantCoeff_zero (by simp [seed0])
    have hB : PowerSeries.HasSubst (seriesToCp (L i)) := .of_constantCoeff_zero (by simp [hL])
    simpa [L, seed, β, hz, mul_smul, mul_assoc, PowerSeries.subst] using
      (PowerSeries.subst_comp_subst_apply hA hB (PowerSeries.exp ℂ_[p])).trans
        (congrArg (fun t ↦ PowerSeries.subst t (PowerSeries.exp ℂ_[p]))
          (PowerSeries.subst_smul hB κ (seriesToCp seed)))
  constructor
  · intro B τ Z Z0 hq a ha
    let ρ := substAlgHom (R := V) (hasSubst_of_constantCoeff_zero Z0)
    have ⟨Q, φ, Qker⟩ : ∃ Q : CommRingCat, ∃ φ : _ →+* Q, RingHom.ker φ = (basis τ V
      ((Valuation.leIdeal _ ‖π.1‖₊).toTwoSided, a)).asIdeal := ⟨.of _, _, Ideal.mk_ker⟩
    simp [Ideal.ext_iff, basis, ← NNReal.coe_le_coe] at Qker
    have hT := (Qker (ρ Ψ)).1 (by
      nontriviality Q
      have Q0 x := by simpa [coeff_C, apply_ite, ite_apply, @forall_comm (_ ≤ a)] using (Qker (C x)).2
      have := of_eq_zero primeP (by simpa [hπle] using Q0 p)
      have t0 f e j hj := (Qker (f ^ p ^ j)).2 fun l hl ↦ by
        rw [coeff_eq_zero_of_constantCoeff_nilpotent e (Nat.one_add_le_iff.2 (((l.degree_mono
          hl).trans ha).trans_lt (p.lt_pow_of_log_lt primeP.one_lt hj)))]; simp
      have row (i : W × I) := congr(φ <| ρ <| c i $ε)
      have hcouple := hq φ (Q0 π le_rfl)
      simp [cX, L, Q0, @smul_eq_C_mul τ, -Prod.forall, Fintype.sum_prod_type_right] at row t0 hcouple
      obtain ⟨vzero⟩ := (iff_self_and.2 (sum_pow_eq_zero_of_null (ρ := False) (Or.inr rfl) row fun _ ↦
        t0 _ (by simp [ρ, cS, Z0]))).1 fun j hj ↦ by
        have hj' : Odd j := hj.resolve_right id
        simp [ρ, ↓substAlgHom_X, mul_pow, sum_mul_sum, by simpa using hF _ (φ.comp C) j hj',
          mul_mul_mul_comm _ (φ _ ^ _), @sum_comm _ _ W, ← sum_mul, ← mul_sum, Fintype.sum_prod_type]
        by_cases! j ≤ p.log B <;> simp [*]
      simp [seed, Ψ, *, ← mul_sum, @smul_eq_C_mul τ])
    apply_fun subst (seriesToCp <| Z ·) at productFactor
    simp [ρ, ← map_subst, hΨ0, Z0, rescale_eq_subst, PowerSeries.subst] at productFactor hT
    refine productFactor ▸ sum_mem fun l hl ↦ mul_mem ((PowerSeries.coeff_subst (by simp [*]) ..).symm.subst
      (finsum_induction _ (by simp) @(valRingCp p).add_mem fun k ↦ ?_)) (by simp)
    simp [coeff_pow, mul_sum]; refine sum_mem fun i hi ↦ (?_ : ‖_‖ ≤ 1)
    simp at hl hi ⊢; grw [← rpow_le_norm_factorial, hT] <;> (try simp [*, primeP.pos, ← Real.rpow_add,
              ← Real.rpow_mul_natCast]); ring_nf; simp
    grw [← hl, ← hi.1, ← single_le_sum _ ‹_›] <;> simp
  · intro hb1
    refine ⟨κ, Ψ, U', hκ', hΨ0, productFactor, ?_⟩
    intro x a
    have Q0 (t : V) h := (residue_eq_zero_iff t).2 (hπlt.not_ge <|
      isUnit_integer_iff_norm_eq_one.1 · ▸ h)
    have row i := congr((fun f ↦ (f, pderiv x f)) (map (residue _) (c i $ε)))
    simp [cX, L, @smul_eq_C_mul (_ × I), Q0, ← map_natCast C, cast_eq_zero] at row
    have hβ : IsUnit β := isUnit_integer_iff_norm_eq_one.2 (by simp [β, norm_mul, hscale, hb1])
    have hβr : residue V β ≠ 0 := (hβ.map (residue V)).ne_zero
    have hpair (k : ℕ) (u v : Emb) :=
      hF _ (residue V) (2 * k + 1) ⟨k, rfl⟩ u v
    have hMnd : ¬p ∣ M := primeP.coprime_iff_not_dvd.mp hM
    simpa [seed, cast_eq_zero, Ψ, *, ← mul_sum, @smul_eq_C_mul (_ × I), ← map_natCast C, Odd, ite_and,
      Fintype.sum_prod_type, Prod.ext_iff, cast_eq_zero_iff, hpair] using
      coeff_sum_frob_ne_zero_iff (by simp [cS]) x.1 (row · x.2 |>.1) a

end InertThetaNormalForm

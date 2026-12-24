/- GID: D5/S3/Combinatorics/Riordan/Exponential/Averaging
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Riordan/Exponential/Averaging
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite averaging for a shared power-series substitution and block multipliers. -/

import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

open scoped BigOperators
open PowerSeries

namespace RiordanAverage

variable {H : Type*} [Group H] [Fintype H] {ℓ : ℕ}

private noncomputable def average (f : H → PowerSeries ℂ) : PowerSeries ℂ :=
  (Fintype.card H : ℂ)⁻¹ • ∑ h, f h

noncomputable def P (F : H → PowerSeries ℂ) : PowerSeries ℂ :=
  average fun h => ((F h).coeff 1)⁻¹ • F h

noncomputable def B (A : Fin ℓ → H → PowerSeries ℂ) (r : Fin ℓ) : PowerSeries ℂ :=
  average fun h => ((A r h).constantCoeff)⁻¹ • A r h

private theorem average_left (f : H → PowerSeries ℂ) (a : H) :
    average (fun h => f (a * h)) = average f := by
  unfold average
  rw [show (∑ h, f (a * h)) = ∑ h, f h from Equiv.sum_comp (Equiv.mulLeft a) f]

private theorem average_subst {g : PowerSeries ℂ} (hg : HasSubst g)
    (f : H → PowerSeries ℂ) :
    (average f).subst g = average (fun h => (f h).subst g) := by
  unfold average
  rw [subst_smul hg]
  simp only [← coe_substAlgHom hg, map_sum]

private theorem smul_average (c : ℂ) (f : H → PowerSeries ℂ) :
    c • average f = average (fun h => c • f h) := by
  unfold average
  rw [smul_comm c, Finset.smul_sum]

private theorem mul_average (p : PowerSeries ℂ) (f : H → PowerSeries ℂ) :
    p * average f = average (fun h => p * f h) := by
  unfold average
  rw [mul_smul_comm, Finset.mul_sum]

private theorem subst_preserves_constantCoeff (f g : PowerSeries ℂ) (hg : g.constantCoeff = 0) :
    PowerSeries.constantCoeff (f.subst g) = f.constantCoeff :=
  constantCoeff_subst_of_constantCoeff_zero (R := ℂ) hg f

private theorem coeff_one_subst (f g : PowerSeries ℂ) (hg : g.constantCoeff = 0) :
    PowerSeries.coeff 1 (f.subst g) = f.coeff 1 * g.coeff 1 := by
  have dc (p : PowerSeries ℂ) : constantCoeff (derivative p) = p.coeff 1 := by
    simp [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
  rw [← dc (f.subst g), derivative_subst (HasSubst.of_constantCoeff_zero' hg),
    map_mul, subst_preserves_constantCoeff _ _ hg, dc, dc]

theorem subst_average_identity (F : H → PowerSeries ℂ)
    (hF₀ : ∀ h, (F h).constantCoeff = 0) (hF₁ : ∀ h, (F h).coeff 1 ≠ 0)
    (hFmul : ∀ a h, F (a * h) = (F h).subst (F a)) (a : H) :
    (P F).subst (F a) = (F a).coeff 1 • P F := by
  have ha := HasSubst.of_constantCoeff_zero' (hF₀ a)
  have hterm (h : H) :
      (((F h).coeff 1)⁻¹ • F h).subst (F a) =
        (F a).coeff 1 • (((F (a * h)).coeff 1)⁻¹ • F (a * h)) := by
    rw [subst_smul ha, smul_smul]
    have hscalar : ((F h).coeff 1)⁻¹ =
        (F a).coeff 1 * ((F (a * h)).coeff 1)⁻¹ := by
      rw [hFmul, coeff_one_subst _ _ (hF₀ a), mul_inv_rev, ← mul_assoc,
        mul_inv_cancel₀ (hF₁ a), one_mul]
    rw [← hscalar, hFmul]
  unfold P
  simp only [average_subst ha, hterm]
  rw [← smul_average, average_left (fun h => ((F h).coeff 1)⁻¹ • F h) a]

private theorem multiplier_average_identity (F : H → PowerSeries ℂ)
    (A : Fin ℓ → H → PowerSeries ℂ)
    (hF₀ : ∀ h, (F h).constantCoeff = 0)
    (hA₀ : ∀ r h, (A r h).constantCoeff ≠ 0)
    (hAmul : ∀ r a h, A r (a * h) = A r a * (A r h).subst (F a))
    (r : Fin ℓ) (a : H) :
    A r a * (B A r).subst (F a) = (A r a).constantCoeff • B A r := by
  have ha := HasSubst.of_constantCoeff_zero' (hF₀ a)
  have hterm (h : H) :
      A r a * (((A r h).constantCoeff)⁻¹ • A r h).subst (F a) =
        (A r a).constantCoeff • (((A r (a * h)).constantCoeff)⁻¹ • A r (a * h)) := by
    rw [subst_smul ha, mul_smul_comm, smul_smul, ← hAmul]
    have hscalar : ((A r h).constantCoeff)⁻¹ =
        (A r a).constantCoeff * ((A r (a * h)).constantCoeff)⁻¹ := by
      rw [hAmul, map_mul, subst_preserves_constantCoeff _ _ (hF₀ a), mul_inv_rev, mul_left_comm,
        mul_inv_cancel₀ (hA₀ r a), mul_one]
    rw [hscalar]
  unfold B
  simp only [average_subst ha, mul_average, hterm]
  rw [← smul_average, average_left (fun h => ((A r h).constantCoeff)⁻¹ • A r h) a]
private theorem card_ne_zero : (Fintype.card H : ℂ) ≠ 0 := by
  letI : Nonempty H := ⟨1⟩
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem P_constantCoeff (F : H → PowerSeries ℂ) (hF₀ : ∀ h, (F h).constantCoeff = 0) :
    (P F).constantCoeff = 0 := by
  simp [P, average, map_sum, hF₀]

theorem P_coeff_one (F : H → PowerSeries ℂ) (hF₁ : ∀ h, (F h).coeff 1 ≠ 0) :
    (P F).coeff 1 = 1 := by
  simp [P, average, map_sum, smul_eq_mul, hF₁, card_ne_zero (H := H)]

theorem B_constantCoeff (A : Fin ℓ → H → PowerSeries ℂ)
    (hA₀ : ∀ r h, (A r h).constantCoeff ≠ 0) (r : Fin ℓ) :
    (B A r).constantCoeff = 1 := by
  simp [B, average, map_sum, smul_eq_mul, hA₀, card_ne_zero (H := H)]

/-- The action of a common substitution and block multipliers on a tuple of series. -/
noncomputable def act (U : Fin ℓ → PowerSeries ℂ) (F : PowerSeries ℂ)
    (q : Fin ℓ → PowerSeries ℂ) : Fin ℓ → PowerSeries ℂ :=
  fun r => U r * (q r).subst F

theorem act_comp (U V : Fin ℓ → PowerSeries ℂ) (F G : PowerSeries ℂ)
    (hF : F.constantCoeff = 0) (hG : G.constantCoeff = 0) (q : Fin ℓ → PowerSeries ℂ) :
    act U F (act V G q) = act (fun r => U r * (V r).subst F) (G.subst F) q := by
  have hF' := HasSubst.of_constantCoeff_zero' hF
  have hG' := HasSubst.of_constantCoeff_zero' hG
  funext r
  simp only [act, subst_mul hF', subst_comp_subst_apply hG' hF', mul_assoc]

theorem average_intertwines (F : H → PowerSeries ℂ) (A : Fin ℓ → H → PowerSeries ℂ)
    (hF₀ : ∀ h, (F h).constantCoeff = 0) (hF₁ : ∀ h, (F h).coeff 1 ≠ 0)
    (hA₀ : ∀ r h, (A r h).constantCoeff ≠ 0)
    (hFmul : ∀ a h, F (a * h) = (F h).subst (F a))
    (hAmul : ∀ r a h, A r (a * h) = A r a * (A r h).subst (F a))
    (a : H) (q : Fin ℓ → PowerSeries ℂ) :
    act (fun r => A r a) (F a) (act (B A) (P F) q) =
      act (B A) (P F)
        (act (fun r => C (A r a).constantCoeff) ((F a).coeff 1 • X) q) := by
  have hP := P_constantCoeff F hF₀
  have hP' := HasSubst.of_constantCoeff_zero' hP
  have hlinear : (((F a).coeff 1 : ℂ) • (X : PowerSeries ℂ)).constantCoeff = 0 := by simp
  rw [act_comp _ _ _ _ (hF₀ a) hP, act_comp _ _ _ _ hP hlinear,
    subst_average_identity F hF₀ hF₁ hFmul a, subst_smul hP', subst_X hP']
  funext r
  simp only [act, multiplier_average_identity F A hF₀ hA₀ hAmul, subst_C, smul_eq_C_mul]
  rw [mul_comm (B A r)]
  rfl

end RiordanAverage

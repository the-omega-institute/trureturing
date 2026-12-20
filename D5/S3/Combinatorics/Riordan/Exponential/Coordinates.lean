/- GID: D5/S3/Combinatorics/Riordan/Exponential/Coordinates
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Riordan/Exponential/Coordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The shared-substitution coordinate group and its simultaneous diagonalization. -/

import D5.S3.Combinatorics.Riordan.Exponential.Averaging
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Fin.Tuple.Basic

open PowerSeries

namespace RiordanAverage

/-- Shared-substitution coordinates with one multiplier per block. -/
structure Coordinates (ℓ : ℕ) where
  substitution : PowerSeries ℂ
  multiplier : Fin ℓ → PowerSeries ℂ
  substitution_zero : substitution.constantCoeff = 0
  substitution_linear : substitution.coeff 1 ≠ 0
  multiplier_unit : ∀ r, (multiplier r).constantCoeff ≠ 0

namespace Coordinates

variable {ℓ : ℕ}

@[ext] theorem ext {x y : Coordinates ℓ}
    (hF : x.substitution = y.substitution) (hU : x.multiplier = y.multiplier) : x = y := by
  cases x
  cases y
  cases hF
  cases hU
  rfl

private theorem hasSubst (x : Coordinates ℓ) : HasSubst x.substitution :=
  HasSubst.of_constantCoeff_zero' x.substitution_zero

private theorem constantCoeff_subst_same (f g : PowerSeries ℂ) (hg : g.constantCoeff = 0) :
    PowerSeries.constantCoeff (f.subst g) = f.constantCoeff :=
  constantCoeff_subst_of_constantCoeff_zero (R := ℂ) hg f

private theorem coeff_one_subst (f g : PowerSeries ℂ) (hg : g.constantCoeff = 0) :
    PowerSeries.coeff 1 (f.subst g) = f.coeff 1 * g.coeff 1 := by
  have dc (p : PowerSeries ℂ) : constantCoeff (derivative p) = p.coeff 1 := by
    simp [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
  rw [← dc (f.subst g), derivative_subst (HasSubst.of_constantCoeff_zero' hg),
    map_mul, constantCoeff_subst_same _ _ hg, dc, dc]

noncomputable instance : One (Coordinates ℓ) where
  one := ⟨X, fun _ => 1, by simp, by simp, by simp⟩

noncomputable instance : Mul (Coordinates ℓ) where
  mul x y :=
    ⟨y.substitution.subst x.substitution,
      fun r => x.multiplier r * (y.multiplier r).subst x.substitution,
      by rw [constantCoeff_subst_same _ _ x.substitution_zero, y.substitution_zero],
      by rw [coeff_one_subst _ _ x.substitution_zero]
         exact mul_ne_zero y.substitution_linear x.substitution_linear,
      by intro r
         rw [map_mul, constantCoeff_subst_same _ _ x.substitution_zero]
         exact mul_ne_zero (x.multiplier_unit r) (y.multiplier_unit r)⟩

@[simp] private theorem substitution_one : (1 : Coordinates ℓ).substitution = X := rfl
@[simp] private theorem multiplier_one (r : Fin ℓ) : (1 : Coordinates ℓ).multiplier r = 1 := rfl

@[simp] theorem substitution_mul (x y : Coordinates ℓ) :
    (x * y).substitution = y.substitution.subst x.substitution := rfl

@[simp] private theorem multiplier_mul (x y : Coordinates ℓ) (r : Fin ℓ) :
    (x * y).multiplier r = x.multiplier r * (y.multiplier r).subst x.substitution := rfl

private noncomputable def inverseSubstitution (x : Coordinates ℓ) : PowerSeries ℂ :=
  x.substitution.substInvOfIsUnit (isUnit_iff_ne_zero.mpr x.substitution_linear)

private theorem inverseSubstitution_zero (x : Coordinates ℓ) :
    x.inverseSubstitution.constantCoeff = 0 :=
  constantCoeff_substInvOfIsUnit _ _

private theorem substitution_subst_inverse (x : Coordinates ℓ) :
    x.substitution.subst x.inverseSubstitution = X :=
  subst_substInvOfIsUnit_right _ x.substitution_zero _

private theorem inverse_subst_substitution (x : Coordinates ℓ) :
    x.inverseSubstitution.subst x.substitution = X :=
  subst_substInvOfIsUnit_left _ x.substitution_zero _

noncomputable instance : Inv (Coordinates ℓ) where
  inv x :=
    ⟨x.inverseSubstitution, fun r => ((x.multiplier r)⁻¹).subst x.inverseSubstitution,
      x.inverseSubstitution_zero,
      by have h := congrArg (coeff 1 : PowerSeries ℂ → ℂ) x.inverse_subst_substitution
         rw [coeff_one_subst _ _ x.substitution_zero, coeff_one_X] at h
         intro hzero
         rw [hzero, zero_mul] at h
         exact zero_ne_one h,
      by intro r
         rw [constantCoeff_subst_same _ _ x.inverseSubstitution_zero,
           constantCoeff_inv]
         exact inv_ne_zero (x.multiplier_unit r)⟩

@[simp] private theorem substitution_inv (x : Coordinates ℓ) :
    x⁻¹.substitution = x.inverseSubstitution := rfl

@[simp] private theorem multiplier_inv (x : Coordinates ℓ) (r : Fin ℓ) :
    x⁻¹.multiplier r = ((x.multiplier r)⁻¹).subst x.inverseSubstitution := rfl

noncomputable instance : Group (Coordinates ℓ) where
  mul_assoc x y z := by
    apply ext
    · simp only [substitution_mul, subst_comp_subst_apply y.hasSubst x.hasSubst]
    · funext r
      simp only [multiplier_mul, substitution_mul, subst_mul x.hasSubst,
        subst_comp_subst_apply y.hasSubst x.hasSubst, mul_assoc]
  one_mul x := by
    apply ext
    · simp
    · funext r
      simp
  mul_one x := by
    apply ext
    · simp [subst_X x.hasSubst]
    · funext r
      simp [show (1 : PowerSeries ℂ).subst x.substitution = 1 by
        rw [← coe_substAlgHom x.hasSubst, map_one]]
  inv_mul_cancel x := by
    have hQ := HasSubst.of_constantCoeff_zero' x.inverseSubstitution_zero
    apply ext
    · exact x.substitution_subst_inverse
    · funext r
      simp only [multiplier_mul, substitution_inv, multiplier_inv, multiplier_one]
      rw [← subst_mul hQ, PowerSeries.inv_mul_cancel _ (x.multiplier_unit r),
        ← coe_substAlgHom hQ, map_one]

/-- The slope is coordinate zero. The multiplier constants occupy the successor coordinates. -/
noncomputable def parameters : Coordinates ℓ →* (Fin (ℓ + 1) → Units ℂ) where
  toFun x := Fin.cons
    (Units.mk0 _ x.substitution_linear)
    (fun r => Units.mk0 _ (x.multiplier_unit r))
  map_one' := by
    funext i
    refine Fin.cases ?_ (fun r => ?_) i
    · apply Units.ext
      simp
    · apply Units.ext
      simp
  map_mul' x y := by
    funext i
    refine Fin.cases ?_ (fun r => ?_) i
    · apply Units.ext
      simp [coeff_one_subst _ _ x.substitution_zero, mul_comm]
    · apply Units.ext
      simp [constantCoeff_subst_same _ _ x.substitution_zero]

@[simp] theorem parameters_zero (x : Coordinates ℓ) :
    (parameters x 0 : ℂ) = x.substitution.coeff 1 := by
  simp [parameters]

@[simp] theorem parameters_succ (x : Coordinates ℓ) (r : Fin ℓ) :
    (parameters x r.succ : ℂ) = (x.multiplier r).constantCoeff := by
  simp [parameters]

/-- Linear substitutions with constant block multipliers give a section of the parameters. -/
noncomputable def diagonal : (Fin (ℓ + 1) → Units ℂ) →* Coordinates ℓ where
  toFun u :=
    ⟨(u 0 : ℂ) • X, fun r => C (u r.succ : ℂ),
      by simp,
      by simp,
      by simp⟩
  map_one' := by
    apply ext
    · simp
    · funext r
      simp
  map_mul' u v := by
    have h : HasSubst ((u 0 : ℂ) • (X : PowerSeries ℂ)) :=
      HasSubst.of_constantCoeff_zero' (by simp)
    apply ext
    · change ((u * v) 0 : ℂ) • X = ((v 0 : ℂ) • X).subst ((u 0 : ℂ) • X)
      rw [subst_smul h, subst_X h, smul_smul]
      simp [mul_comm]
    · funext r
      change C ((u * v) r.succ : ℂ) = C (u r.succ : ℂ) *
        (C (v r.succ : ℂ)).subst ((u 0 : ℂ) • X)
      rw [subst_C]
      exact map_mul C _ _

@[simp] theorem substitution_diagonal (u : Fin (ℓ + 1) → Units ℂ) :
    (diagonal u).substitution = (u 0 : ℂ) • X := rfl

@[simp] theorem multiplier_diagonal (u : Fin (ℓ + 1) → Units ℂ) (r : Fin ℓ) :
    (diagonal u).multiplier r = C (u r.succ : ℂ) := rfl

@[simp] theorem parameters_diagonal (u : Fin (ℓ + 1) → Units ℂ) :
    parameters (diagonal u) = u := by
  funext i
  refine Fin.cases ?_ (fun r => ?_) i
  · apply Units.ext
    simp
  · apply Units.ext
    simp

theorem diagonal_injective : Function.Injective (diagonal (ℓ := ℓ)) :=
  Function.LeftInverse.injective parameters_diagonal

/-- The operator of a product is the composite in coordinate multiplication order. -/
private theorem act_mul (x y : Coordinates ℓ) (q : Fin ℓ → PowerSeries ℂ) :
    act (x * y).multiplier (x * y).substitution q =
      act x.multiplier x.substitution (act y.multiplier y.substitution q) :=
  (act_comp _ _ _ _ x.substitution_zero y.substitution_zero q).symm

private theorem act_on_one (x : Coordinates ℓ) (r : Fin ℓ) :
    act x.multiplier x.substitution (fun _ => 1) r = x.multiplier r := by
  have h : (1 : PowerSeries ℂ).subst x.substitution = 1 := by
    rw [← coe_substAlgHom x.hasSubst, map_one]
  simp [act, h]

/-- The checked averages simultaneously conjugate a finite representation to its parameters. -/
theorem exists_conjugator {H : Type*} [Group H] [Finite H] (f : H →* Coordinates ℓ) :
    ∃ c : Coordinates ℓ, parameters c = 1 ∧
      ∀ a : H, c⁻¹ * f a * c = diagonal (parameters (f a)) := by
  classical
  let := Fintype.ofFinite H
  let F (a : H) := (f a).substitution
  let A (r : Fin ℓ) (a : H) := (f a).multiplier r
  have hF₀ (a : H) : (F a).constantCoeff = 0 := (f a).substitution_zero
  have hF₁ (a : H) : (F a).coeff 1 ≠ 0 := (f a).substitution_linear
  have hA₀ (r : Fin ℓ) (a : H) : (A r a).constantCoeff ≠ 0 := (f a).multiplier_unit r
  have hFmul (a h : H) : F (a * h) = (F h).subst (F a) :=
    congrArg Coordinates.substitution (map_mul f a h)
  have hAmul (r : Fin ℓ) (a h : H) : A r (a * h) = A r a * (A r h).subst (F a) :=
    congrArg (fun x : Coordinates ℓ => x.multiplier r) (map_mul f a h)
  let c : Coordinates ℓ := ⟨P F, B A, P_constantCoeff F hF₀,
    by rw [P_coeff_one F hF₁]; exact one_ne_zero,
    fun r => by rw [B_constantCoeff A hA₀]; exact one_ne_zero⟩
  refine ⟨c, ?_, ?_⟩
  · funext i
    refine Fin.cases ?_ (fun r => ?_) i
    · apply Units.ext
      simpa [c] using P_coeff_one F hF₁
    · apply Units.ext
      simpa [c] using B_constantCoeff A hA₀ r
  · intro a
    let d : Coordinates ℓ := diagonal (parameters (f a))
    have hdF : d.substitution = (F a).coeff 1 • X := by simp [d, F]
    have hdA : d.multiplier = fun r => C (A r a).constantCoeff := by
      funext r
      simp [d, A]
    have intertwines : f a * c = c * d := by
      apply ext
      -- The substitution identity also applies when the tuple has zero blocks.
      · rw [substitution_mul, substitution_mul, hdF]
        change (P F).subst (F a) = (((F a).coeff 1 : ℂ) • (X : PowerSeries ℂ)).subst (P F)
        have hP := c.hasSubst
        change HasSubst (P F) at hP
        rw [subst_smul hP, subst_X hP]
        exact subst_average_identity F hF₀ hF₁ hFmul a
      · funext r
        have h : act (f a).multiplier (f a).substitution
              (act c.multiplier c.substitution (fun _ => 1)) =
              act c.multiplier c.substitution (act d.multiplier d.substitution (fun _ => 1)) := by
          rw [hdF, hdA]
          exact average_intertwines F A hF₀ hF₁ hA₀ hFmul hAmul a _
        rw [← act_mul, ← act_mul] at h
        simpa only [act_on_one] using congrFun h r
    calc
      c⁻¹ * f a * c = c⁻¹ * (f a * c) := mul_assoc _ _ _
      _ = d := by rw [intertwines, ← mul_assoc, inv_mul_cancel, one_mul]
/-- The parameter character is faithful on every faithfully represented finite group. -/
private theorem parameters_comp_injective {H : Type*} [Group H] [Finite H]
    (f : H →* Coordinates ℓ) (hf : Function.Injective f) :
    Function.Injective (parameters.comp f) := by
  obtain ⟨c, _, hconj⟩ := exists_conjugator f
  intro a b hab
  change parameters (f a) = parameters (f b) at hab
  apply hf
  apply (MulAut.conj c⁻¹).injective
  simpa only [MulAut.conj_apply, inv_inv, hconj] using congrArg diagonal hab

/-- The coordinate embedding problem reduces to the complex-unit parameter group. -/
theorem exists_embedding_iff_parameters {H : Type*} [Group H] [Finite H] :
    (∃ f : H →* Coordinates ℓ, Function.Injective f) ↔
      (∃ f : H →* (Fin (ℓ + 1) → Units ℂ), Function.Injective f) :=
  ⟨fun ⟨f, hf⟩ => ⟨parameters.comp f, parameters_comp_injective f hf⟩,
    fun ⟨f, hf⟩ => ⟨diagonal.comp f, diagonal_injective.comp hf⟩⟩
end Coordinates
end RiordanAverage

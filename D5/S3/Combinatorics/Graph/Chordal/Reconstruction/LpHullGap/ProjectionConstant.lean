/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionConstant
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionConstant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coordinatewise Hahn–Banach identifies the canonical absolute projection constant. -/
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! # Canonical absolute projection constants

The dual unit ball gives a canonical isometric embedding into bounded real functions.
Coordinatewise Hahn–Banach transfers a projection in any such injective superspace to
an arbitrary isometric superspace without increasing its norm. In finite dimension the
projection families are nonempty, so their real infima define relative and absolute
projection constants, including for the zero space.
-/

noncomputable section

namespace SimpleGraph.LpHullGap

open scoped ENNReal

universe u v w

variable {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The closed unit ball in the real continuous dual. -/
abbrev DualBall (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  {f : X →L[ℝ] ℝ // ‖f‖ ≤ 1}

/-- Bounded real functions on the dual unit ball, with the supremum norm. -/
abbrev CanonicalSuperspace (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  lp (fun _ : DualBall X => ℝ) ∞

/-- A uniformly bounded real function as an element of `lp` at infinity. -/
def boundedRealFunction {I : Type w} (f : I → ℝ) (C : ℝ) (h : ∀ i, ‖f i‖ ≤ C) :
    lp (fun _ : I => ℝ) ∞ :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨i, rfl⟩; exact h i⟩⟩

@[simp] theorem boundedRealFunction_apply {I : Type w} (f : I → ℝ) (C : ℝ)
    (h : ∀ i, ‖f i‖ ≤ C) (i : I) : boundedRealFunction f C h i = f i := rfl

/-- Uniform coordinate bounds give the supremum norm bound, also for an empty index set. -/
theorem boundedRealFunction_norm_le {I : Type w} (f : I → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) : ‖boundedRealFunction f C h‖ ≤ C :=
  lp.norm_le_of_forall_le hC h

private def dualBallEvaluation : X →ₗ[ℝ] CanonicalSuperspace X where
  toFun x := boundedRealFunction (fun f : DualBall X => f.1 x) ‖x‖ fun f =>
    (f.1.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right f.2 (norm_nonneg x))
  map_add' x y := by ext f; exact map_add f.1 x y
  map_smul' c x := by ext f; exact map_smul f.1 c x

/-- Evaluation on the full dual unit ball is a linear isometry. -/
def canonicalDualBallEmb (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    X →ₗᵢ[ℝ] CanonicalSuperspace X where
  toLinearMap := dualBallEvaluation
  norm_map' x := by
    apply le_antisymm
    · apply lp.norm_le_of_forall_le (norm_nonneg x)
      intro f
      exact (f.1.le_opNorm x).trans
        (by simpa using mul_le_mul_of_nonneg_right f.2 (norm_nonneg x))
    · obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' ℝ x
      calc
        ‖x‖ = ‖f x‖ := by simpa only [norm_algebraMap', norm_norm] using (congrArg norm hfx).symm
        _ ≤ ‖dualBallEvaluation x‖ := lp.norm_apply_le_norm (p := ∞) (by simp) (dualBallEvaluation x) (⟨f, hf⟩ : DualBall X)

@[simp] theorem canonicalDualBallEmb_apply (x : X) (f : DualBall X) :
    canonicalDualBallEmb X x f = f.1 x := rfl

/-- A projection fixes the embedded space and has its image in that space. -/
def IsProjectionOnto (e : X →ₗᵢ[ℝ] Y) (P : Y →L[ℝ] Y) : Prop :=
  (∀ x, P (e x) = e x) ∧ (∀ y, P y ∈ Set.range e)

/-- A projection yields its bounded left inverse with values in the original space. -/
def projectionLeftInverse (e : X →ₗᵢ[ℝ] Y) (P : Y →L[ℝ] Y)
    (hP : IsProjectionOnto e P) : Y →L[ℝ] X :=
  e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (P.codRestrict e.toLinearMap.range fun y => hP.2 y)

@[simp] theorem projectionLeftInverse_embed (e : X →ₗᵢ[ℝ] Y) (P : Y →L[ℝ] Y)
    (hP : IsProjectionOnto e P) (y : Y) : e (projectionLeftInverse e P hP y) = P y := by
  exact congrArg Subtype.val (e.equivRange.apply_symm_apply
    (⟨P y, hP.2 y⟩ : e.toLinearMap.range))

@[simp] theorem projectionLeftInverse_left (e : X →ₗᵢ[ℝ] Y) (P : Y →L[ℝ] Y)
    (hP : IsProjectionOnto e P) (x : X) : projectionLeftInverse e P hP (e x) = x := by
  apply e.injective
  rw [projectionLeftInverse_embed, hP.1]

/-- Extraction of the left inverse preserves the operator norm exactly. -/
theorem projectionLeftInverse_norm (e : X →ₗᵢ[ℝ] Y) (P : Y →L[ℝ] Y)
    (hP : IsProjectionOnto e P) : ‖projectionLeftInverse e P hP‖ = ‖P‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro y
  rw [← e.norm_map, projectionLeftInverse_embed]

/-- Scalar Hahn–Banach along an arbitrary linear isometry. -/
theorem exists_scalar_extension (e : X →ₗᵢ[ℝ] Y) (f : X →L[ℝ] ℝ) :
    ∃ g : Y →L[ℝ] ℝ, (∀ x, g (e x) = f x) ∧ ‖g‖ = ‖f‖ := by
  let f' := f.comp e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq e.toLinearMap.range f'
  refine ⟨g, ?_, ?_⟩
  · intro x
    simpa [f'] using hg (e.equivRange x)
  · rw [hgn]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv f e.equivRange.symm

/-- Coordinatewise Hahn–Banach extends any bounded map into real `lp` at infinity,
with precisely the same operator norm. The index type need not be finite or inhabited. -/
theorem exists_lp_extension {I : Type w} (e : X →ₗᵢ[ℝ] Y)
    (T : X →L[ℝ] lp (fun _ : I => ℝ) ∞) :
    ∃ S : Y →L[ℝ] lp (fun _ : I => ℝ) ∞,
      (∀ x, S (e x) = T x) ∧ ‖S‖ = ‖T‖ := by
  classical
  let f (i : I) : X →L[ℝ] ℝ := (lp.evalCLM ℝ (fun _ : I => ℝ) ∞ i).comp T
  choose g hg hgn using fun i => exists_scalar_extension e (f i)
  have hfn (i : I) : ‖f i‖ ≤ ‖T‖ := by
    apply (f i).opNorm_le_bound (norm_nonneg T)
    intro x
    exact (lp.norm_apply_le_norm (by simp) (T x) i).trans (T.le_opNorm x)
  have hbound (y : Y) (i : I) : ‖g i y‖ ≤ ‖T‖ * ‖y‖ :=
    (g i).le_opNorm y |>.trans (mul_le_mul_of_nonneg_right (by rw [hgn]; exact hfn i)
      (norm_nonneg y))
  let L : Y →ₗ[ℝ] lp (fun _ : I => ℝ) ∞ :=
    { toFun := fun y => boundedRealFunction (fun i => g i y) (‖T‖ * ‖y‖) (hbound y)
      map_add' := by intros; ext i; exact map_add (g i) _ _
      map_smul' := by intros; ext i; exact map_smul (g i) _ _ }
  have hL (y : Y) : ‖L y‖ ≤ ‖T‖ * ‖y‖ :=
    boundedRealFunction_norm_le _ (mul_nonneg (norm_nonneg T) (norm_nonneg y)) (hbound y)
  let S := L.mkContinuous ‖T‖ hL
  have hext (x : X) : S (e x) = T x := by
    ext i
    exact hg i x
  refine ⟨S, hext, le_antisymm (L.mkContinuous_norm_le (norm_nonneg T) hL) ?_⟩
  apply T.opNorm_le_bound (norm_nonneg S)
  intro x
  rw [← hext, ← e.norm_map x]
  exact S.le_opNorm (e x)

/-- A linear isometric embedding into an arbitrary real `lp` at infinity extends
contractively across any isometric superspace. -/
theorem exists_lp_isometry_extension {I : Type w} (e : X →ₗᵢ[ℝ] Y)
    (i : X →ₗᵢ[ℝ] lp (fun _ : I => ℝ) ∞) :
    ∃ S : Y →L[ℝ] lp (fun _ : I => ℝ) ∞,
      (∀ x, S (e x) = i x) ∧ ‖S‖ ≤ 1 := by
  obtain ⟨S, hS, hn⟩ := exists_lp_extension e i.toContinuousLinearMap
  refine ⟨S, hS, hn.le.trans ?_⟩
  apply i.toContinuousLinearMap.opNorm_le_bound zero_le_one
  intro x
  simp only [LinearIsometry.coe_toContinuousLinearMap, i.norm_map, one_mul, le_refl]

/-- Every projection from an injective real `lp` superspace transfers with no norm loss. -/
theorem exists_projection_transfer {I : Type w} (e : X →ₗᵢ[ℝ] Y)
    (i : X →ₗᵢ[ℝ] lp (fun _ : I => ℝ) ∞)
    (P : lp (fun _ : I => ℝ) ∞ →L[ℝ] lp (fun _ : I => ℝ) ∞)
    (hP : IsProjectionOnto i P) :
    ∃ Q : Y →L[ℝ] Y, IsProjectionOnto e Q ∧ ‖Q‖ ≤ ‖P‖ := by
  obtain ⟨S, hS, hSn⟩ := exists_lp_isometry_extension e i
  let T := projectionLeftInverse i P hP
  let Q := e.toContinuousLinearMap.comp (T.comp S)
  have hQ (y : Y) : Q y = e (T (S y)) := rfl
  refine ⟨Q, ⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [hQ, hS, projectionLeftInverse_left]
  · intro y
    exact ⟨T (S y), hQ y |>.symm⟩
  · apply Q.opNorm_le_bound (norm_nonneg P)
    intro y
    calc
      ‖Q y‖ = ‖T (S y)‖ := by rw [hQ, e.norm_map]
      _ ≤ ‖T‖ * ‖S y‖ := T.le_opNorm _
      _ ≤ ‖P‖ * ‖y‖ := by
        rw [show ‖T‖ = ‖P‖ from projectionLeftInverse_norm i P hP]
        exact mul_le_mul_of_nonneg_left
          (by simpa using S.le_of_opNorm_le hSn y) (norm_nonneg P)

/-- The relative projection constant is the infimum of actual projection norms. -/
def relProjConst (e : X →ₗᵢ[ℝ] Y) : ℝ :=
  sInf {c : ℝ | ∃ P : Y →L[ℝ] Y, IsProjectionOnto e P ∧ ‖P‖ = c}

/-- The canonical absolute projection constant, evaluated in the dual-ball superspace. -/
def absProjConst (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : ℝ :=
  relProjConst (canonicalDualBallEmb X)

/-- Finite-dimensional isometric copies admit bounded projections in any superspace. -/
theorem exists_projection [FiniteDimensional ℝ X] (e : X →ₗᵢ[ℝ] Y) :
    ∃ P : Y →L[ℝ] Y, IsProjectionOnto e P := by
  obtain ⟨T, hT⟩ := Submodule.ClosedComplemented.of_finiteDimensional e.toLinearMap.range
  refine ⟨e.toLinearMap.range.subtypeL.comp T, ?_, ?_⟩
  · intro x
    exact congrArg Subtype.val (hT (e.equivRange x))
  · intro y
    exact (T y).property

/-- The family whose infimum defines the relative constant is nonempty. -/
theorem projection_norms_nonempty [FiniteDimensional ℝ X] (e : X →ₗᵢ[ℝ] Y) :
    {c : ℝ | ∃ P : Y →L[ℝ] Y, IsProjectionOnto e P ∧ ‖P‖ = c}.Nonempty := by
  obtain ⟨P, hP⟩ := exists_projection e
  exact ⟨‖P‖, P, hP, rfl⟩

theorem relProjConst_le_norm (e : X →ₗᵢ[ℝ] Y) {P : Y →L[ℝ] Y}
    (hP : IsProjectionOnto e P) : relProjConst e ≤ ‖P‖ := by
  unfold relProjConst
  refine csInf_le ?_ ⟨P, hP, rfl⟩
  exact ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact norm_nonneg Q⟩

theorem le_relProjConst [FiniteDimensional ℝ X] (e : X →ₗᵢ[ℝ] Y) {C : ℝ}
    (h : ∀ P : Y →L[ℝ] Y, IsProjectionOnto e P → C ≤ ‖P‖) : C ≤ relProjConst e := by
  apply le_csInf (projection_norms_nonempty e)
  rintro _ ⟨P, hP, rfl⟩
  exact h P hP

/-- Relative constants in arbitrary superspaces are bounded by those in injective `lp`. -/
theorem relProjConst_le_lp [FiniteDimensional ℝ X] {I : Type w}
    (e : X →ₗᵢ[ℝ] Y) (i : X →ₗᵢ[ℝ] lp (fun _ : I => ℝ) ∞) :
    relProjConst e ≤ relProjConst i := by
  apply le_relProjConst i
  intro P hP
  obtain ⟨Q, hQ, hn⟩ := exists_projection_transfer e i P hP
  exact (relProjConst_le_norm e hQ).trans hn

/-- The dual-ball definition dominates every relative projection constant. -/
theorem relProjConst_le_absProjConst [FiniteDimensional ℝ X] (e : X →ₗᵢ[ℝ] Y) :
    relProjConst e ≤ absProjConst X :=
  relProjConst_le_lp e (canonicalDualBallEmb X)

/-- Any linear isometric embedding into real `lp` at infinity computes the absolute
constant exactly; in particular this applies to a finite sign embedding. -/
theorem absProjConst_eq_relProjConst_lp [FiniteDimensional ℝ X] {I : Type w}
    (i : X →ₗᵢ[ℝ] lp (fun _ : I => ℝ) ∞) : absProjConst X = relProjConst i := by
  apply le_antisymm
  · exact relProjConst_le_lp (canonicalDualBallEmb X) i
  · exact relProjConst_le_absProjConst i

end SimpleGraph.LpHullGap

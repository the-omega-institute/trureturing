/- GID: D5/S3/Geometry/Nijenhuis/SimpleWallRegularization
   generality: G
   mirror-B: D5/B/S3/Geometry/Nijenhuis/SimpleWallRegularization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Companion Hamiltonian separation and canonical regularization of a simple zero wall. -/

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Order.MonotoneContinuity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial
open scoped Matrix

namespace D5.S3.Geometry.Nijenhuis.SimpleWallRegularization

/-- The companion operator in the original coordinates `w,z`. -/
def companion (w z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-w, 1; -z, 0]

/-- The rational matrix potential of §4.3 on the invertible chart. -/
def potential (c : ℝ[X]) (w z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  aeval (companion w z) c * (companion w z)⁻¹

/-- The paper's geodesic Hamiltonian plus the coefficient of the companion. -/
def H (c : ℝ[X]) (w z pw pz : ℝ) : ℝ :=
  pw * pz + w * pz ^ 2 / 2 + potential c w z 0 1

/-- The paper's first integral, with the negative of the scalar coefficient. -/
def F (c : ℝ[X]) (w z pw pz : ℝ) : ℝ :=
  (-pw ^ 2 - 2 * w * pw * pz + (z - w ^ 2) * pz ^ 2) / 2 -
    potential c w z 1 1

/-- One separated energy, used for both eigenvalues. -/
def separatedEnergy (c : ℝ[X]) (x p : ℝ) : ℝ := p ^ 2 / 2 + c.eval x / x

private theorem companion_charpoly (x y : ℝ) :
    (companion (-x-y) (x*y)).charpoly = (X - C x) * (X - C y) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [companion, Polynomial.C_add, Polynomial.C_mul]
  ring

/-- Polynomial interpolation on the two roots computes the evaluated rational matrix
potential in the original chart. -/
theorem potential_eq (c : ℝ[X]) {x y : ℝ} (hxy : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0) :
    let g := (c.eval x / x - c.eval y / y) / (x - y)
    let b := (x * (c.eval y / y) - y * (c.eval x / x)) / (x - y)
    potential c (-x-y) (x*y) = g • companion (-x-y) (x*y) +
      b • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let M := companion (-x-y) (x*y)
  let g := (c.eval x / x - c.eval y / y) / (x-y)
  let b := (x * (c.eval y / y) - y * (c.eval x / x)) / (x-y)
  let q := c - (C g * X + C b) * X
  have hd : x-y ≠ 0 := sub_ne_zero.mpr hxy
  have hxq : IsRoot q x := by
    simp only [IsRoot, q, eval_sub, eval_mul, eval_add, eval_C, eval_X]
    dsimp [g, b]
    field_simp
    ring
  have hyq : IsRoot q y := by
    simp only [IsRoot, q, eval_sub, eval_mul, eval_add, eval_C, eval_X]
    dsimp [g, b]
    field_simp
    ring
  have hcoprime := isCoprime_X_sub_C_of_isUnit_sub hd.isUnit
  have hdiv : M.charpoly ∣ q := by
    change (companion (-x-y) (x*y)).charpoly ∣ q
    rw [companion_charpoly]
    exact hcoprime.mul_dvd (dvd_iff_isRoot.mpr hxq) (dvd_iff_isRoot.mpr hyq)
  have ha := aeval_eq_zero_of_dvd_aeval_eq_zero hdiv (Matrix.aeval_self_charpoly M)
  have hinv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr (by
      simpa [M, companion, Matrix.det_fin_two] using mul_ne_zero hx hy))
  change aeval M c * M⁻¹ = g • M + b • 1
  have he : aeval M c = (g • M + b • 1) * M := by
    dsimp [q] at ha
    simp only [map_sub, map_mul, map_add, aeval_X, aeval_C, sub_eq_zero] at ha
    simpa only [Algebra.smul_def, mul_one] using ha
  rw [he, mul_assoc, hinv, mul_one]

/-- Both original integrals in separated cotangent coordinates. -/
theorem separated_integrals (c : ℝ[X]) {x y : ℝ} (hxy : x ≠ y)
    (hx : x ≠ 0) (hy : y ≠ 0) (p r : ℝ) :
    let pw := (y*r - x*p) / (x-y)
    let pz := (r-p) / (x-y)
    let A := separatedEnergy c x p
    let B := separatedEnergy c y r
    H c (-x-y) (x*y) pw pz = (A-B)/(x-y) ∧
    F c (-x-y) (x*y) pw pz = x * H c (-x-y) (x*y) pw pz - A ∧
    F c (-x-y) (x*y) pw pz = y * H c (-x-y) (x*y) pw pz - B := by
  have hd : x-y ≠ 0 := sub_ne_zero.mpr hxy
  have hpot := potential_eq c hxy hx hy
  dsimp [H, F, separatedEnergy]
  rw [hpot]
  simp [companion]
  constructor
  · field_simp
    ring
  · constructor <;> field_simp <;> ring

/-- The energy-rescaled Hamiltonian in the signed square-root lift. -/
def K (c : ℝ[X]) (E x u p P : ℝ) : ℝ :=
  (u ^ 2 * (separatedEnergy c x p - E * (x + u ^ 2)) + c.eval (-u ^ 2) - P ^ 2 / 8) /
    (x + u ^ 2)

/-- The second integral on the lifted energy surface. -/
def liftedIntegral (c : ℝ[X]) (E x p : ℝ) : ℝ :=
  x * E - separatedEnergy c x p

/-- The cotangent pullback preserves the tautological form and gives the rescaled
original Hamiltonian and the exact transformation of the first integral. -/
theorem canonical_regularization (c : ℝ[X]) (E : ℝ) {x u : ℝ} (hx : x ≠ 0)
    (hu : u ≠ 0) (hd : x + u^2 ≠ 0) (p P : ℝ) :
    let y := -u^2
    let r := P / (-2*u)
    let pw := (y*r - x*p)/(x-y)
    let pz := (r-p)/(x-y)
    (∀ dx du : ℝ, pw * (-dx - (-2*u*du)) + pz * (y*dx + x*(-2*u*du)) =
      p*dx + P*du) ∧
    K c E x u p P = u^2 * (H c (-x-y) (x*y) pw pz - E) ∧
    u^2 * (F c (-x-y) (x*y) pw pz - liftedIntegral c E x p) =
      x * K c E x u p P := by
  have hu2 : (-u^2 : ℝ) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hu)
  have hxy : x ≠ -u^2 := by
    intro h
    exact hd (by linear_combination h)
  obtain ⟨hH, hF, _⟩ := separated_integrals c hxy hx hu2 p (P / (-2*u))
  dsimp only at hH hF ⊢
  have hd' : x - -u^2 ≠ 0 := sub_ne_zero.mpr hxy
  refine ⟨?_, ?_, ?_⟩
  · intro dx du
    field_simp
    ring
  · rw [hH]
    unfold K separatedEnergy
    field_simp
    ring
  · rw [hF, hH]
    unfold K liftedIntegral separatedEnergy
    field_simp
    ring

/-- The common original levels give precisely the two finite lifted equations. -/
theorem folded_levels (c : ℝ[X]) (E J : ℝ) {x u : ℝ} (hx : x ≠ 0) (hu : u ≠ 0)
    (hd : x + u^2 ≠ 0) (p P : ℝ) :
    let y := -u^2
    let r := P / (-2*u)
    let pw := (y*r - x*p)/(x-y)
    let pz := (r-p)/(x-y)
    (H c (-x-y) (x*y) pw pz = E ∧ F c (-x-y) (x*y) pw pz = J) ↔
    (liftedIntegral c E x p = J ∧ P^2 = 8 * (c.eval (-u^2) - J*u^2 - E*u^4)) := by
  obtain ⟨_, hK, hF⟩ := canonical_regularization c E hx hu hd p P
  dsimp only at hK hF ⊢
  have hu2 := pow_ne_zero 2 hu
  have hk : K c E x u p P = 0 ↔
      H c (-x - -u^2) (x * -u^2) (((-u^2) * (P / (-2*u)) - x*p)/(x - -u^2))
      ((P / (-2*u) - p)/(x - -u^2)) = E := by
    rw [hK, mul_eq_zero, or_iff_right hu2, sub_eq_zero]
  constructor
  · rintro ⟨hE, hJ⟩
    have hzero := hk.mpr hE
    rw [hzero, hJ, mul_zero, mul_eq_zero, or_iff_right hu2, sub_eq_zero] at hF
    refine ⟨hF.symm, ?_⟩
    unfold K at hzero
    rw [div_eq_zero_iff, or_iff_left hd] at hzero
    unfold liftedIntegral at hF
    linear_combination -8 * hzero + 8 * u^2 * hF
  · rintro ⟨hJ, hP⟩
    have hzero : K c E x u p P = 0 := by
      unfold K
      apply div_eq_zero_iff.mpr
      left
      unfold liftedIntegral at hJ
      linear_combination -hP / 8 - u^2 * hJ
    refine ⟨hk.mp hzero, ?_⟩
    rw [hzero, hJ, mul_zero, mul_eq_zero, or_iff_right hu2, sub_eq_zero] at hF
    exact hF

/-- Lifted canonical coordinates, ordered as ((x,u),(p,P)). -/
abbrev Phase := (ℝ × ℝ) × (ℝ × ℝ)

/-- Hamiltonian vector field in canonical coordinates on the trivialized cotangent chart. -/
def hamiltonianField (G : Phase → ℝ) (s : Phase) : Phase :=
  let d := fderiv ℝ G s
  ((d ((0, 0), (1, 0)), d ((0, 0), (0, 1))),
    (-d ((1, 0), (0, 0)), -d ((0, 1), (0, 0))))

/-- The regularized Hamiltonian as a function on its canonical phase space. -/
def liftedHamiltonian (c : ℝ[X]) (E : ℝ) (s : Phase) : ℝ :=
  K c E s.1.1 s.1.2 s.2.1 s.2.2

/-- The rational expression is real analytic wherever both denominators are nonzero,
including the simple wall. -/
theorem analytic_liftedHamiltonian (c : ℝ[X]) (E : ℝ) (s : Phase)
    (hx : s.1.1 ≠ 0) (hd : s.1.1 + s.1.2^2 ≠ 0) :
    AnalyticAt ℝ (liftedHamiltonian c E) s := by
  have hq : AnalyticAt ℝ (fun z : Phase => z.1) s := analyticAt_fst
  have hm : AnalyticAt ℝ (fun z : Phase => z.2) s := analyticAt_snd
  have hx' := (analyticAt_fst (𝕜 := ℝ) (p := s.1)).comp hq
  have hu := ((analyticAt_snd (𝕜 := ℝ) (p := s.1)).comp hq).pow 2
  have hp := ((analyticAt_fst (𝕜 := ℝ) (p := s.2)).comp hm).pow 2
  have hP := ((analyticAt_snd (𝕜 := ℝ) (p := s.2)).comp hm).pow 2
  have hc' : AnalyticOnNhd ℝ (fun z : ℝ => c.eval z) Set.univ := by
    exact AnalyticOnNhd.eval_polynomial c
  have hvx : AnalyticAt ℝ (fun z : Phase => c.eval z.1.1) s :=
    (hc' _ (Set.mem_univ _)).comp hx'
  have hvu : AnalyticAt ℝ (fun z : Phase => c.eval (-z.1.2^2)) s :=
    (hc' _ (Set.mem_univ _)).comp hu.neg
  have hden := hx'.add hu
  have hA := (hp.div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)).add
    (hvx.div hx' hx)
  have hN := ((hu.mul (hA.sub ((analyticAt_const (v := E)).mul hden))).add hvu).sub
    (hP.div analyticAt_const (by norm_num : (8 : ℝ) ≠ 0))
  exact hN.div hden hd

private theorem positive_chart {s : Phase} (hx : 0 < s.1.1) :
    s.1.1 + s.1.2^2 ≠ 0 :=
  (add_pos_of_pos_of_nonneg hx (sq_nonneg _)).ne'

private theorem differentiableAt_liftedIntegral (c : ℝ[X]) (E : ℝ) (s : Phase)
    (hx : s.1.1 ≠ 0) :
    DifferentiableAt ℝ (fun z : Phase => liftedIntegral c E z.1.1 z.2.1) s := by
  have hq : AnalyticAt ℝ (fun z : Phase => z.1) s := analyticAt_fst
  have hm : AnalyticAt ℝ (fun z : Phase => z.2) s := analyticAt_snd
  have hx' := (analyticAt_fst (𝕜 := ℝ) (p := s.1)).comp hq
  have hp := ((analyticAt_fst (𝕜 := ℝ) (p := s.2)).comp hm).pow 2
  have hc : AnalyticOnNhd ℝ (fun z : ℝ => c.eval z) Set.univ :=
    AnalyticOnNhd.eval_polynomial c
  have hv : AnalyticAt ℝ (fun z : Phase => c.eval z.1.1) s :=
    (hc _ (Set.mem_univ _)).comp hx'
  exact ((hx'.mul (analyticAt_const (v := E))).sub
    ((hp.div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)).add
      (hv.div hx' hx))).differentiableAt

private theorem lineDeriv (s v : Phase) :
    HasDerivAt (fun t : ℝ => s + t • v) v 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add s)

private theorem affineDeriv (a b : ℝ) :
    HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a)

private theorem liftedIntegral_derivative (c : ℝ[X]) (E : ℝ) (s v : Phase)
    (hx : s.1.1 ≠ 0) :
    fderiv ℝ (fun z : Phase => liftedIntegral c E z.1.1 z.2.1) s v =
      v.1.1 * (E - (c.derivative.eval s.1.1 * s.1.1 - c.eval s.1.1) / s.1.1^2) -
      s.2.1 * v.2.1 := by
  have h := (differentiableAt_liftedIntegral c E s hx).hasFDerivAt
  have hline := h.comp_hasDerivAt_of_eq 0 (lineDeriv s v) (by simp)
  have hx' := affineDeriv s.1.1 v.1.1
  have hp := affineDeriv s.2.1 v.2.1
  have hpoly := (c.hasDerivAt s.1.1).comp_of_eq (0 : ℝ) hx' (by simp)
  have hV := hpoly.div hx' (by simpa using hx)
  apply hline.unique
  convert (hx'.mul_const E).sub (((hp.pow 2).div_const 2).add hV) using 1
  · funext t
    rfl
  · simp [Function.comp_apply]
    ring

private theorem liftedHamiltonian_derivative (c : ℝ[X]) (E : ℝ) (s v : Phase)
    (hx : s.1.1 ≠ 0) (hd : s.1.1 + s.1.2^2 ≠ 0) :
    fderiv ℝ (liftedHamiltonian c E) s v =
      ((c.derivative.eval (-s.1.2^2) * (-(2*s.1.2*v.1.2)) -
        s.2.2*v.2.2/4 -
        (2*s.1.2*v.1.2 * liftedIntegral c E s.1.1 s.2.1 +
          s.1.2^2 * fderiv ℝ (fun z : Phase => liftedIntegral c E z.1.1 z.2.1) s v) -
        E * (4*s.1.2^3*v.1.2)) -
        liftedHamiltonian c E s * (v.1.1 + 2*s.1.2*v.1.2)) /
      (s.1.1 + s.1.2^2) := by
  have hline := lineDeriv s v
  have hx' := affineDeriv s.1.1 v.1.1
  have hu := affineDeriv s.1.2 v.1.2
  have hP := affineDeriv s.2.2 v.2.2
  have hL := (differentiableAt_liftedIntegral c E s hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hc := (c.hasDerivAt (-s.1.2^2)).comp_of_eq (0 : ℝ) (hu.pow 2).neg (by simp)
  have hN := ((hc.sub ((hP.pow 2).div_const 8)).sub ((hu.pow 2).mul hL)).sub
    ((hu.pow 4).const_mul E)
  have hD := hx'.add (hu.pow 2)
  have hquot := hN.div hD (by simpa using hd)
  have hK := (analytic_liftedHamiltonian c E s hx hd).differentiableAt.hasFDerivAt
  have hcomp := hK.comp_hasDerivAt_of_eq 0 hline (by simp)
  apply hcomp.unique
  convert hquot using 1
  · funext t
    change K c E (s.1.1 + t * v.1.1) (s.1.2 + t * v.1.2)
      (s.2.1 + t * v.2.1) (s.2.2 + t * v.2.2) = _
    simp only [Function.comp_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
      Pi.pow_apply, Pi.neg_apply]
    let x := s.1.1 + t * v.1.1
    let u := s.1.2 + t * v.1.2
    let p := s.2.1 + t * v.2.1
    let P := s.2.2 + t * v.2.2
    change K c E x u p P =
      (c.eval (-u^2) - P^2 / 8 - u^2 * liftedIntegral c E x p - E * u^4) /
        (x + u^2)
    unfold K liftedIntegral
    congr 1
    ring
  · simp [Function.comp_apply]
    unfold liftedHamiltonian K liftedIntegral
    field_simp [hd]
    ring

/-- The change of the second level along the canonical lifted field.
The formula holds on the rational chart, including the wall and both signs of momentum. -/
theorem liftedIntegral_field_derivative (c : ℝ[X]) (E : ℝ) (s : Phase)
    (hx : s.1.1 ≠ 0) (hd : s.1.1 + s.1.2^2 ≠ 0) :
    fderiv ℝ (fun z : Phase => liftedIntegral c E z.1.1 z.2.1) s
      (hamiltonianField (liftedHamiltonian c E) s) =
      -s.2.1 * liftedHamiltonian c E s / (s.1.1 + s.1.2^2) := by
  rw [liftedIntegral_derivative c E s _ hx]
  change fderiv ℝ (liftedHamiltonian c E) s ((0, 0), (1, 0)) * _ -
    s.2.1 * (-fderiv ℝ (liftedHamiltonian c E) s ((1, 0), (0, 0))) = _
  rw [liftedHamiltonian_derivative c E s _ hx hd, liftedHamiltonian_derivative c E s _ hx hd,
    liftedIntegral_derivative c E s _ hx, liftedIntegral_derivative c E s _ hx]
  dsimp only
  ring

private theorem wall_energy (c : ℝ[X]) (E : ℝ) {a : ℝ} (ha : a ≠ 0) (p P : ℝ) :
    K c E a 0 p P = 0 ↔ P^2 = 8 * c.eval 0 := by
  simp only [K, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, add_zero, neg_zero,
    div_eq_zero_iff, or_iff_left ha]
  constructor <;> intro h <;> linarith

/-- The finite wall equations and signed normal velocity for any nonzero wall eigenvalue. -/
theorem wall_data (c : ℝ[X]) (E J : ℝ) {a : ℝ} (ha : a ≠ 0) (p P : ℝ) :
    (K c E a 0 p P = 0 ∧ liftedIntegral c E a p = J ↔
      P^2 = 8 * c.eval 0 ∧ separatedEnergy c a p = a*E - J) ∧
    (hamiltonianField (liftedHamiltonian c E) ((a, 0), (p, P))).1.2 = -P/(4*a) ∧
    ((hamiltonianField (liftedHamiltonian c E) ((a, 0), (p, P))).1.2 ≠ 0 ↔ P ≠ 0) ∧
    (K c E a 0 p P = 0 →
      ((hamiltonianField (liftedHamiltonian c E) ((a, 0), (p, P))).1.2 ≠ 0 ↔ 0 < c.eval 0)) := by
  have hv : (hamiltonianField (liftedHamiltonian c E) ((a, 0), (p, P))).1.2 =
      -P/(4*a) := by
    change fderiv ℝ (liftedHamiltonian c E) ((a, 0), (p, P)) ((0, 0), (0, 1)) = _
    rw [liftedHamiltonian_derivative c E _ _ ha (by simpa using ha)]
    simp only [zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_mul, mul_zero, mul_one, add_zero,
      sub_zero, zero_sub, neg_zero]
    ring
  have hK := wall_energy c E ha p P
  have hn : -P/(4*a) ≠ 0 ↔ P ≠ 0 := by
    rw [ne_eq, div_eq_zero_iff, or_iff_left (mul_ne_zero (by norm_num) ha), neg_eq_zero]
  refine ⟨?_, hv, hv ▸ hn, ?_⟩
  · rw [hK, liftedIntegral]
    constructor
    · rintro ⟨hP, hJ⟩
      exact ⟨hP, by linarith⟩
    · rintro ⟨hP, hJ⟩
      exact ⟨hP, by linarith⟩
  · intro h
    rw [hv, hn]
    have hsq := hK.mp h
    constructor
    · intro hP
      nlinarith [sq_pos_of_ne_zero hP]
    · intro hc hP
      simp [hP] at hsq
      linarith

open Filter Set
open scoped Topology Interval

private theorem contDiffAt_hamiltonianField {G : Phase → ℝ} {s : Phase}
    (h : AnalyticAt ℝ G s) : ContDiffAt ℝ 1 (hamiltonianField G) s := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ G) s := h.fderiv.contDiffAt
  have he (e : Phase) : ContDiffAt ℝ 1 (fun z => fderiv ℝ G z e) s :=
    hd.clm_apply contDiffAt_const
  exact ((he _).prodMk (he _)).prodMk ((he _).neg.prodMk (he _).neg)

private theorem hamiltonian_energy_derivative (G : Phase → ℝ) (s : Phase) :
    fderiv ℝ G s (hamiltonianField G s) = 0 := by
  let d := fderiv ℝ G s
  let ex : Phase := ((1, 0), (0, 0))
  let eu : Phase := ((0, 1), (0, 0))
  let ep : Phase := ((0, 0), (1, 0))
  let eP : Phase := ((0, 0), (0, 1))
  change d (hamiltonianField G s) = 0
  have he : hamiltonianField G s =
      d ep • ex + d eP • eu + (-d ex) • ep + (-d eu) • eP := by
    simp [hamiltonianField, d, ex, eu, ep, eP, Prod.smul_mk, smul_eq_mul]
  rw [he]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- Each finite zero-energy wall state gives a local integral curve of the analytic
lifted Hamiltonian field. The signed square-root coordinate has nonzero crossing
velocity, with the stated punctured slope limit. -/
theorem exists_transverse_lifted_curve (c : ℝ[X]) (E : ℝ) {a : ℝ}
    (ha : 0 < a) (hc : 0 < c.eval 0) (p P : ℝ) (hP : P^2 = 8 * c.eval 0) :
    ∃ γ : ℝ → Phase, γ 0 = ((a, 0), (p, P)) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt γ (hamiltonianField (liftedHamiltonian c E) (γ t)) t ∧
        0 < (γ t).1.1 ∧ liftedHamiltonian c E (γ t) = 0) ∧
      HasDerivAt (fun t => (γ t).1.2) (-P/(4*a)) 0 ∧ -P/(4*a) ≠ 0 ∧
      Tendsto (fun t => (γ t).1.2 / t) (𝓝[≠] (0 : ℝ)) (𝓝 (-P/(4*a))) := by
  let s : Phase := ((a, 0), (p, P))
  have h := contDiffAt_hamiltonianField (analytic_liftedHamiltonian c E s ha.ne' (positive_chart ha))
  obtain ⟨γ, hγ, ε, hε, hsol⟩ := h.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hsol' : ∀ t ∈ Ioo (-ε) ε,
      HasDerivAt γ (hamiltonianField (liftedHamiltonian c E) (γ t)) t := by
    simpa only [zero_sub, zero_add] using hsol
  obtain ⟨_, hv, _, hn⟩ := wall_data c E 0 ha.ne' p P
  have hK := (wall_energy c E ha.ne' p P).mpr hP
  have hf := hsol' 0 ⟨neg_lt_zero.mpr hε, hε⟩
  let pr : Phase →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  have hzero := pr.hasFDerivAt.comp_hasDerivAt 0 hf
  rw [hγ] at hzero
  change HasDerivAt (fun t => (γ t).1.2)
    (hamiltonianField (liftedHamiltonian c E) ((a, 0), (p, P))).1.2 0 at hzero
  rw [hv] at hzero
  have hu0 : (γ 0).1.2 = 0 := congrArg (fun z : Phase => z.1.2) hγ
  have hnv := (hn hK).mpr hc
  rw [hv] at hnv
  have h0ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hxpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (γ t).1.1 := by
    have ht : ContinuousAt (fun t => (γ t).1.1) 0 := (hsol' 0 h0ε).continuousAt.fst.fst
    have hpos : 0 < (γ 0).1.1 := by simpa only [hγ] using ha
    exact ht.eventually (Ioi_mem_nhds hpos)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    (hxpos.and (Ioo_mem_nhds h0ε.1 h0ε.2 : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ)))
  have hbounds : ∀ t ∈ Ioo (-δ) δ, 0 < (γ t).1.1 ∧ t ∈ Ioo (-ε) ε := by
    intro t ht
    apply hd
    simpa only [Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using ht
  let G := liftedHamiltonian c E
  have hderiv : ∀ t ∈ Ioo (-δ) δ, HasDerivAt (G ∘ γ) 0 t := by
    intro t ht
    have ⟨hx, htime⟩ := hbounds t ht
    have hG := (analytic_liftedHamiltonian c E (γ t) hx.ne' (positive_chart hx)).differentiableAt.hasFDerivAt
    simpa only [G, hamiltonian_energy_derivative] using hG.comp_hasDerivAt t (hsol' t htime)
  have hconst : ∀ t ∈ Ioo (-δ) δ, G (γ t) = 0 := by
    intro t ht
    have h00 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
    have hcon := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hderiv t ht).deriv) ht h00
    have hinitial : G (γ 0) = 0 := by simpa only [hγ, G, liftedHamiltonian] using hK
    exact hcon.trans hinitial
  exact ⟨γ, hγ, ⟨δ, hδ, fun t ht => ⟨hsol' t (hbounds t ht).2, (hbounds t ht).1, hconst t ht⟩⟩,
    hzero, hnv, by simpa only [hu0, sub_zero, zero_add, smul_eq_mul, div_eq_inv_mul] using hzero.tendsto_slope_zero⟩

/-- The finite second level is conserved on a zero-energy lifted trajectory. -/
theorem liftedIntegral_constant (c : ℝ[X]) (E : ℝ) {γ : ℝ → Phase} {I : Set ℝ}
    (hopen : IsOpen I) (hconnected : IsPreconnected I)
    (hsol : ∀ t ∈ I, HasDerivAt γ (hamiltonianField (liftedHamiltonian c E) (γ t)) t)
    (hx : ∀ t ∈ I, (γ t).1.1 ≠ 0)
    (hd : ∀ t ∈ I, (γ t).1.1 + (γ t).1.2^2 ≠ 0)
    (hzero : ∀ t ∈ I, liftedHamiltonian c E (γ t) = 0) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) :
    liftedIntegral c E (γ t).1.1 (γ t).2.1 = liftedIntegral c E (γ s).1.1 (γ s).2.1 := by
  have hderiv (v : ℝ) (hv : v ∈ I) :
      HasDerivAt (fun τ => liftedIntegral c E (γ τ).1.1 (γ τ).2.1) 0 v := by
    have hLf := (differentiableAt_liftedIntegral c E (γ v) (hx v hv)).hasFDerivAt
    simpa only [liftedIntegral_field_derivative c E (γ v) (hx v hv) (hd v hv),
      hzero v hv, mul_zero, zero_div, Function.comp_def] using hLf.comp_hasDerivAt v (hsol v hv)
  exact hopen.is_const_of_deriv_eq_zero hconnected
    (fun v hv => (hderiv v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hderiv v hv).deriv) ht hs

/-- A transverse zero-energy trajectory through prescribed wall data preserves the finite
wall levels. Off the wall its projection has the two original Hamiltonian levels. -/
theorem exists_common_level_lifted_curve (c : ℝ[X]) (E J : ℝ) {a : ℝ}
    (ha : 0 < a) (hc : 0 < c.eval 0) (p P : ℝ) (hP : P^2 = 8 * c.eval 0)
    (hp : separatedEnergy c a p = a*E - J) :
    ∃ γ : ℝ → Phase, γ 0 = ((a, 0), (p, P)) ∧
      HasDerivAt (fun t => (γ t).1.2) (-P/(4*a)) 0 ∧ -P/(4*a) ≠ 0 ∧
      ∃ ε > 0, ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt γ (hamiltonianField (liftedHamiltonian c E) (γ t)) t ∧
        let s := γ t
        let x := s.1.1
        let u := s.1.2
        0 < x ∧ liftedHamiltonian c E s = 0 ∧ liftedIntegral c E x s.2.1 = J ∧
        s.2.2^2 = 8 * (c.eval (-u^2) - J*u^2 - E*u^4) ∧
        (u ≠ 0 →
          let y := -u^2
          let r := s.2.2 / (-2*u)
          let pw := (y*r - x*s.2.1)/(x-y)
          let pz := (r-s.2.1)/(x-y)
          H c (-x-y) (x*y) pw pz = E ∧ F c (-x-y) (x*y) pw pz = J) := by
  obtain ⟨γ, hγ, ⟨ε, hε, hsol⟩, hnormal, hne, _⟩ :=
    exists_transverse_lifted_curve c E ha hc p P hP
  refine ⟨γ, hγ, hnormal, hne, ε, hε, ?_⟩
  intro t ht
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hL := liftedIntegral_constant c E isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun v hv => (hsol v hv).1) (fun v hv => (hsol v hv).2.1.ne')
    (fun v hv => positive_chart (hsol v hv).2.1) (fun v hv => (hsol v hv).2.2) h0 ht
  have hJ : liftedIntegral c E (γ t).1.1 (γ t).2.1 = J := by
    rw [hγ] at hL
    exact hL.trans (by dsimp [liftedIntegral]; linarith)
  obtain ⟨hcurve, hx, hk⟩ := hsol t ht
  have hD := positive_chart hx
  have hN : (γ t).2.2^2 = 8 * (c.eval (-(γ t).1.2^2) - J*(γ t).1.2^2 - E*(γ t).1.2^4) := by
    have hnum := hk
    unfold liftedHamiltonian K at hnum
    rw [div_eq_zero_iff, or_iff_left hD] at hnum
    unfold liftedIntegral at hJ
    linear_combination -8 * hnum - 8 * (γ t).1.2^2 * hJ
  exact ⟨hcurve, hx, hk, hJ, hN, fun hu =>
    (folded_levels c E J hx.ne' hu hD (γ t).2.1 (γ t).2.2).mpr ⟨hJ, hN⟩⟩

/-- The physical time of a signed square-root path, centred at the wall. -/
def physicalClock (u : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ v in 0..τ, u v ^ 2

/-- A simple zero yields a strictly increasing local clock, with a differentiable inverse
on each open side. -/
theorem exists_physicalClock_inverse {u : ℝ → ℝ} {ε κ : ℝ} (hε : 0 < ε)
    (hcont : ContinuousOn u (Ioo (-ε) ε)) (hu0 : u 0 = 0)
    (hslope : Tendsto (fun τ => u τ / τ) (𝓝[≠] (0 : ℝ)) (𝓝 κ)) (hκ : κ ≠ 0) :
    ∃ b > 0, b < ε ∧
      let T := physicalClock u
      let I := Ioo (-b) b
      let J := Ioo (T (-b)) (T b)
      T 0 = 0 ∧ HasDerivAt T 0 0 ∧ T (-b) < 0 ∧ 0 < T b ∧ StrictMonoOn T (Icc (-b) b) ∧
      (∀ τ ∈ I, HasDerivAt T (u τ ^ 2) τ) ∧
      ∃ S : ℝ → ℝ, S 0 = 0 ∧ ContinuousOn S J ∧ MapsTo S J I ∧
        (∀ t ∈ J, T (S t) = t) ∧ (∀ τ ∈ I, S (T τ) = τ) ∧
        ∀ t ∈ J, t ≠ 0 → u (S t) ≠ 0 ∧ HasDerivAt S ((u (S t) ^ 2)⁻¹) t := by
  have hn := hslope.eventually (isOpen_ne.mem_nhds hκ)
  have hn' : ∀ᶠ τ in 𝓝 (0 : ℝ), τ ≠ 0 → u τ ≠ 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp hn] with τ h ht
    exact fun hz => (h ht) (by simp [hz])
  obtain ⟨d, hd, hne⟩ := Metric.eventually_nhds_iff.mp hn'
  let b := min d ε / 2
  have hb : 0 < b := half_pos (lt_min hd hε)
  have hbd : b < d := (half_lt_self (lt_min hd hε)).trans_le (min_le_left _ _)
  have hbε : b < ε := (half_lt_self (lt_min hd hε)).trans_le (min_le_right _ _)
  have hb' : -b ≤ b := by linarith
  have hsub : Icc (-b) b ⊆ Ioo (-ε) ε := by
    intro τ hτ
    exact ⟨(neg_lt_neg hbε).trans_le hτ.1, hτ.2.trans_lt hbε⟩
  have hz : ∀ τ ∈ Icc (-b) b, τ ≠ 0 → u τ ≠ 0 := by
    intro τ hτ
    apply hne
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨(neg_lt_neg hbd).trans_le hτ.1, hτ.2.trans_lt hbd⟩
  have h0cc : (0 : ℝ) ∈ Icc (-b) b := ⟨(neg_lt_zero.mpr hb).le, hb.le⟩
  have h0oo : (0 : ℝ) ∈ Ioo (-b) b := ⟨neg_lt_zero.mpr hb, hb⟩
  let U : ℝ → ℝ := IccExtend hb' (fun τ => u τ)
  have hU : Continuous U := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp (hcont.mono hsub))
  have hUeq (τ : ℝ) (hτ : τ ∈ Icc (-b) b) : U τ = u τ :=
    IccExtend_of_mem _ _ hτ
  let T := physicalClock u
  let T' : ℝ → ℝ := fun τ => ∫ v in 0..τ, U v ^ 2
  have hTeq : EqOn T T' (Icc (-b) b) := by
    intro τ hτ
    exact intervalIntegral.integral_congr (fun v hv => by
      rw [hUeq v (uIcc_subset_Icc h0cc hτ hv)])
  have hT' (τ : ℝ) : HasDerivAt T' (U τ^2) τ :=
    ((hU.pow 2).integral_hasStrictDerivAt 0 τ).hasDerivAt
  have hTc' : ContinuousOn T' (Icc (-b) b) :=
    fun τ _ => (hT' τ).continuousAt.continuousWithinAt
  have hTc : ContinuousOn T (Icc (-b) b) := hTc'.congr hTeq
  have hTd (τ : ℝ) (hτ : τ ∈ Ioo (-b) b) : HasDerivAt T (u τ ^ 2) τ := by
    have hmem : ∀ᶠ v in 𝓝 τ, v ∈ Ioo (-b) b := Ioo_mem_nhds hτ.1 hτ.2
    have h := (hT' τ).congr_of_eventuallyEq
      (hmem.mono fun v hv => hTeq (Ioo_subset_Icc_self hv))
    rwa [hUeq τ (Ioo_subset_Icc_self hτ)] at h
  have hleft : StrictMonoOn T (Icc (-b) 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hTc.mono (Icc_subset_Icc_right hb.le))
    rw [interior_Icc]
    intro τ hτ
    have ht : τ ∈ Ioo (-b) b := ⟨hτ.1, hτ.2.trans hb⟩
    rw [(hTd τ ht).deriv]
    exact sq_pos_of_ne_zero (hz τ (Ioo_subset_Icc_self ht) hτ.2.ne)
  have hright : StrictMonoOn T (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hTc.mono (Icc_subset_Icc_left h0cc.1))
    rw [interior_Icc]
    intro τ hτ
    have ht : τ ∈ Ioo (-b) b := ⟨h0oo.1.trans hτ.1, hτ.2⟩
    rw [(hTd τ ht).deriv]
    exact sq_pos_of_ne_zero (hz τ (Ioo_subset_Icc_self ht) hτ.1.ne')
  have hmono : StrictMonoOn T (Icc (-b) b) := by
    intro τ hτ v hv hτv
    by_cases hv0 : v ≤ 0
    · exact hleft ⟨hτ.1, hτv.le.trans hv0⟩ ⟨hv.1, hv0⟩ hτv
    by_cases hτ0 : 0 ≤ τ
    · exact hright ⟨hτ0, hτ.2⟩ ⟨hτ0.trans hτv.le, hv.2⟩ hτv
    exact (hleft ⟨hτ.1, le_of_not_ge hτ0⟩ ⟨h0cc.1, le_rfl⟩ (lt_of_not_ge hτ0)).trans
      (hright ⟨le_rfl, hb.le⟩ ⟨le_of_not_ge hv0, hv.2⟩ (lt_of_not_ge hv0))
  have hT0 : T 0 = 0 := intervalIntegral.integral_same
  have hTl : T (-b) < 0 := hT0 ▸ hmono (left_mem_Icc.mpr hb') h0cc h0oo.1
  have hTr : 0 < T b := hT0 ▸ hmono h0cc (right_mem_Icc.mpr hb') h0oo.2
  let I := Ioo (-b) b
  let J := Ioo (T (-b)) (T b)
  have hmap : MapsTo T I J := fun τ hτ =>
    ⟨hmono (left_mem_Icc.mpr hb') (Ioo_subset_Icc_self hτ) hτ.1,
      hmono (Ioo_subset_Icc_self hτ) (right_mem_Icc.mpr hb') hτ.2⟩
  let f : I → J := fun τ => ⟨T τ, hmap τ.2⟩
  have hfmono : StrictMono f := fun τ v h =>
    hmono (Ioo_subset_Icc_self τ.2) (Ioo_subset_Icc_self v.2) h
  have hsurj : Function.Surjective f := by
    intro t
    have ht := t.2
    change t.val ∈ Ioo (T (-b)) (T b) at ht
    rw [← hTc.image_Ioo_of_strictMonoOn hb' hmono] at ht
    obtain ⟨τ, hτ, heq⟩ := ht
    exact ⟨⟨τ, hτ⟩, Subtype.ext heq⟩
  let e := hfmono.orderIsoOfSurjective f hsurj
  let S : ℝ → ℝ := fun t => if ht : t ∈ J then (e.symm ⟨t, ht⟩).val else 0
  have hS (t : ℝ) (ht : t ∈ J) : S t = (e.symm ⟨t, ht⟩).val := dite_eq_left ht
  have hSt (t : ℝ) (ht : t ∈ J) : T (S t) = t := by
    rw [hS t ht]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
  have hTt (τ : ℝ) (hτ : τ ∈ I) : S (T τ) = τ := by
    rw [hS _ (hmap hτ)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨τ, hτ⟩)
  have hSc : ContinuousOn S J := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp e.symm.continuous).congr fun t => (hS t t.2).symm)
  have hSm : MapsTo S J I := fun t ht => hS t ht ▸ (e.symm ⟨t, ht⟩).property
  have hS0 : S 0 = 0 := by simpa only [hT0] using hTt 0 h0oo
  have hTd0 : HasDerivAt T 0 0 := by simpa [hu0] using hTd 0 h0oo
  refine ⟨b, hb, hbε, hT0, hTd0, hTl, hTr, hmono, hTd, S, hS0, hSc, hSm, hSt, hTt, ?_⟩
  intro t ht ht0
  have hSt0 : S t ≠ 0 := fun h => ht0 ((hSt t ht).symm.trans (h ▸ hT0))
  have hne' := hz (S t) (Ioo_subset_Icc_self (hSm ht)) hSt0
  have hmem : ∀ᶠ v in 𝓝 t, v ∈ J := isOpen_Ioo.mem_nhds ht
  exact ⟨hne', HasDerivAt.of_local_left_inverse (hSc.continuousAt hmem)
    (hTd _ (hSm ht)) (pow_ne_zero 2 hne')
    (hmem.mono fun v hv => hSt v hv)⟩

/-- The signed square-root chart projected into separated cotangent coordinates. -/
def foldPhase (s : Phase) : Phase :=
  ((s.1.1, -s.1.2^2), (s.2.1, s.2.2 / (-2*s.1.2)))

/-- The separated cotangent coordinates projected into the original companion chart. -/
def companionPhase (s : Phase) : Phase :=
  let x := s.1.1
  let y := s.1.2
  let p := s.2.1
  let r := s.2.2
  ((-x-y, x*y), ((y*r-x*p)/(x-y), (r-p)/(x-y)))

/-- The paper's Hamiltonian in canonical companion coordinates. -/
def originalHamiltonian (c : ℝ[X]) (s : Phase) : ℝ :=
  H c s.1.1 s.1.2 s.2.1 s.2.2

private def ω (v w : Phase) : ℝ :=
  v.1.1*w.2.1 + v.1.2*w.2.2 - v.2.1*w.1.1 - v.2.2*w.1.2

private theorem symplecticField (G : Phase → ℝ) (s v : Phase) :
    ω (hamiltonianField G s) v = fderiv ℝ G s v := by
  let d := fderiv ℝ G s
  have hv : v =
    v.1.1 • (((1,0),(0,0)) : Phase) + v.1.2 • (((0,1),(0,0)) : Phase) +
    v.2.1 • (((0,0),(1,0)) : Phase) + v.2.2 • (((0,0),(0,1)) : Phase) := by
    rcases v with ⟨⟨a,b⟩,c,e⟩
    simp [Prod.smul_mk, smul_eq_mul]
  trans d (v.1.1 • (((1,0),(0,0)) : Phase) + v.1.2 • (((0,1),(0,0)) : Phase) +
    v.2.1 • (((0,0),(1,0)) : Phase) + v.2.2 • (((0,0),(0,1)) : Phase))
  · simp only [map_add, map_smul, smul_eq_mul]
    unfold ω hamiltonianField
    dsimp [d]
    ring
  · rw [← hv]

private theorem ω_right_injective {v w : Phase} (h : ∀ z, ω v z = ω w z) : v = w := by
  have h1 := h ((0,0),(1,0))
  have h2 := h ((0,0),(0,1))
  have h3 := h ((1,0),(0,0))
  have h4 := h ((0,1),(0,0))
  simp [ω] at h1 h2 h3 h4
  exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)

private theorem symplectic_surjective (A : Phase →L[ℝ] Phase)
    (hA : ∀ v w, ω (A v) (A w) = ω v w) : Function.Surjective A := by
  apply (LinearMap.injective_iff_surjective (f := (A : Phase →ₗ[ℝ] Phase))).mp
  intro v w h
  apply ω_right_injective
  intro z
  rw [← hA v z, ← hA w z]
  exact congrArg (fun x => ω x (A z)) h

private theorem foldDiff (s : Phase) (hu : s.1.2 ≠ 0) :
    DifferentiableAt ℝ foldPhase s := by
  unfold foldPhase
  have hne : -2 * s.1.2 ≠ 0 := mul_ne_zero (by norm_num) hu
  fun_prop (disch := exact hne)

private theorem companionDiff (s : Phase) (hd : s.1.1 - s.1.2 ≠ 0) :
    DifferentiableAt ℝ companionPhase s := by
  unfold companionPhase
  dsimp only
  fun_prop (disch := exact hd)

private theorem derivative_fold (s v : Phase) (hu : s.1.2 ≠ 0) :
    fderiv ℝ foldPhase s v =
      ((v.1.1, -(2*s.1.2*v.1.2)),
        (v.2.1, (v.2.2*(-2*s.1.2) - s.2.2*(-2*v.1.2)) / (-2*s.1.2)^2)) := by
  have hline := lineDeriv s v
  have hx := affineDeriv s.1.1 v.1.1
  have hU := affineDeriv s.1.2 v.1.2
  have hp := affineDeriv s.2.1 v.2.1
  have hP := affineDeriv s.2.2 v.2.2
  have hr := hP.div (hU.const_mul (-2)) (by
    simpa using mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hu)
  have hf := (foldDiff s hu).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  apply hf.unique
  convert (hx.prodMk (hU.pow 2).neg).prodMk (hp.prodMk hr) using 1
  · funext t
    rfl
  · norm_num

private theorem derivative_companion (s v : Phase) (hd : s.1.1 - s.1.2 ≠ 0) :
    fderiv ℝ companionPhase s v =
      let x := s.1.1
      let y := s.1.2
      let p := s.2.1
      let r := s.2.2
      let dx := v.1.1
      let dy := v.1.2
      let dp := v.2.1
      let dr := v.2.2
      ((-dx-dy, dx*y+x*dy),
        (((dy*r+y*dr-dx*p-x*dp)*(x-y)-(y*r-x*p)*(dx-dy))/(x-y)^2,
         ((dr-dp)*(x-y)-(r-p)*(dx-dy))/(x-y)^2)) := by
  have hline := lineDeriv s v
  have hx := affineDeriv s.1.1 v.1.1
  have hy := affineDeriv s.1.2 v.1.2
  have hp := affineDeriv s.2.1 v.2.1
  have hr := affineDeriv s.2.2 v.2.2
  have hD := hx.sub hy
  have hne : ((fun t : ℝ => s.1.1 + t*v.1.1) - fun t => s.1.2 + t*v.1.2) 0 ≠ 0 := by
    simpa using hd
  have hf := (companionDiff s hd).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  apply hf.unique
  convert ((hx.neg.sub hy).prodMk (hx.mul hy)).prodMk
    ((((hy.mul hr).sub (hx.mul hp)).div hD hne).prodMk ((hr.sub hp).div hD hne)) using 1
  · funext t
    rfl
  · norm_num [Pi.sub_apply, Pi.mul_apply]
    congr 2
    ring

private theorem fold_symplectic (s : Phase) (hu : s.1.2 ≠ 0) (v w : Phase) :
    ω (fderiv ℝ foldPhase s v) (fderiv ℝ foldPhase s w) = ω v w := by
  rw [derivative_fold s v hu, derivative_fold s w hu]
  unfold ω
  dsimp only
  field_simp [hu]
  ring

private theorem companion_symplectic (s : Phase) (hd : s.1.1 - s.1.2 ≠ 0) (v w : Phase) :
    ω (fderiv ℝ companionPhase s v) (fderiv ℝ companionPhase s w) = ω v w := by
  rw [derivative_companion s v hd, derivative_companion s w hd]
  unfold ω
  dsimp only
  field_simp [hd]
  ring

private theorem originalDiff (c : ℝ[X]) (s : Phase) (hs : s.1.2 ≠ 0) :
    DifferentiableAt ℝ (originalHamiltonian c) s := by
  let M : Phase → Matrix (Fin 2) (Fin 2) ℝ := fun z => companion z.1.1 z.1.2
  have hM : ∀ i j, DifferentiableAt ℝ (fun z => M z i j) s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M, companion]
  have hmul {U V : Phase → Matrix (Fin 2) (Fin 2) ℝ}
      (hU : ∀ i j, DifferentiableAt ℝ (fun z => U z i j) s)
      (hV : ∀ i j, DifferentiableAt ℝ (fun z => V z i j) s) (i j : Fin 2) :
      DifferentiableAt ℝ (fun z => (U z * V z) i j) s := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hU i 0).mul (hV 0 j)).add ((hU i 1).mul (hV 1 j))
  have hpow (n : ℕ) : ∀ i j, DifferentiableAt ℝ (fun z => (M z ^ n) i j) s := by
    induction n with
    | zero => simpa only [pow_zero] using fun (i j : Fin 2) =>
        differentiableAt_const (c := (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    | succ n ih =>
        simpa only [pow_succ] using hmul ih hM
  have hval : ∀ i j, DifferentiableAt ℝ (fun z => aeval (M z) c i j) s := by
    induction c using Polynomial.induction_on' with
    | add p q hp hq =>
        intro i j
        simp only [map_add, Matrix.add_apply]
        exact (hp i j).add (hq i j)
    | monomial n a =>
        intro i j
        simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          one_mul, Matrix.smul_apply, smul_eq_mul]
        exact (hpow n i j).const_mul a
  have hinv (i j : Fin 2) : DifferentiableAt ℝ (fun z => (M z)⁻¹ i j) s := by
    have heq (z : Phase) : (M z)⁻¹ =
        z.1.2⁻¹ • !![0, -(1 : ℝ); z.1.2, -z.1.1] := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
      simp [M, companion, Matrix.det_fin_two]
    simp only [heq, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := exact hs)
  have hpot := hmul hval hinv 0 1
  have hkin : DifferentiableAt ℝ (fun z : Phase =>
      z.2.1*z.2.2 + z.1.1*z.2.2^2/2) s := by fun_prop
  exact hkin.add hpot

/-- Off the wall, the differential of the projection sends the lifted zero-energy field
to the original companion Hamiltonian field multiplied by the clock rate. -/
theorem original_field_transport (c : ℝ[X]) (E : ℝ) (s : Phase) (hx : s.1.1 ≠ 0)
    (hu : s.1.2 ≠ 0) (hd : s.1.1 + s.1.2^2 ≠ 0) (hk : liftedHamiltonian c E s = 0) :
    fderiv ℝ (companionPhase ∘ foldPhase) s (hamiltonianField (liftedHamiltonian c E) s) =
      s.1.2^2 • hamiltonianField (originalHamiltonian c) (companionPhase (foldPhase s)) := by
  let Φ := companionPhase ∘ foldPhase
  let A := fderiv ℝ Φ s
  let G := originalHamiltonian c
  let K₀ := liftedHamiltonian c E
  have hd' : (foldPhase s).1.1 - (foldPhase s).1.2 ≠ 0 := by
    simpa [foldPhase] using hd
  have hΦ := (companionDiff (foldPhase s) hd').comp s (foldDiff s hu)
  have hG : DifferentiableAt ℝ G (Φ s) := by
    apply originalDiff
    exact mul_ne_zero hx (neg_ne_zero.mpr (pow_ne_zero 2 hu))
  have hA (v w : Phase) : ω (A v) (A w) = ω v w := by
    dsimp [A, Φ]
    rw [fderiv_comp s (companionDiff (foldPhase s) hd') (foldDiff s hu)]
    exact (companion_symplectic (foldPhase s) hd' _ _).trans (fold_symplectic s hu v w)
  have hEq : K₀ =ᶠ[𝓝 s] (fun z => z.1.2^2 * (G (Φ z) - E)) := by
    have hx' : ContinuousAt (fun z : Phase => z.1.1) s := by fun_prop
    have hu' : ContinuousAt (fun z : Phase => z.1.2) s := by fun_prop
    have hd' : ContinuousAt (fun z : Phase => z.1.1 + z.1.2^2) s := by fun_prop
    filter_upwards [hx'.eventually (isOpen_ne.mem_nhds hx),
      hu'.eventually (isOpen_ne.mem_nhds hu), hd'.eventually (isOpen_ne.mem_nhds hd)]
      with z hzx hzu hzd
    exact (canonical_regularization c E hzx hzu hzd z.2.1 z.2.2).2.1
  have hlevel : G (Φ s) - E = 0 := by
    have h := hEq.eq_of_nhds
    change liftedHamiltonian c E s = _ at h
    rw [hk] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hu)
  have huDiff : DifferentiableAt ℝ (fun z : Phase => z.1.2^2) s := by fun_prop
  have hcomp := hG.hasFDerivAt.comp s hΦ.hasFDerivAt
  have hprod := huDiff.hasFDerivAt.mul (hcomp.sub_const E)
  have hDeriv (v : Phase) : fderiv ℝ K₀ s v = s.1.2^2 * fderiv ℝ G (Φ s) (A v) := by
    have hka := (hprod.congr_of_eventuallyEq hEq).fderiv
    rw [hka]
    change (s.1.2^2 • (fderiv ℝ G (Φ s)).comp A +
      (G (Φ s) - E) • fderiv ℝ (fun z : Phase => z.1.2^2) s) v = _
    simp [hlevel]
  change A (hamiltonianField K₀ s) = s.1.2^2 • hamiltonianField G (Φ s)
  apply ω_right_injective
  intro w
  obtain ⟨v, rfl⟩ := symplectic_surjective A hA w
  rw [hA, symplecticField, hDeriv, ← symplecticField]
  rcases hamiltonianField G (Φ s) with ⟨⟨a,b⟩,d,e⟩
  simp [ω, Prod.smul_mk, smul_eq_mul]
  ring

private theorem finite_companion_momentum (x u p P : ℝ) (hu : u ≠ 0)
    (hd : x+u^2 ≠ 0) :
    -p + (u*P/2+u^2*p)/(x+u^2) =
      ((-u^2)*(P/(-2*u))-x*p)/(x+u^2) := by
  apply (eq_div_iff hd).2
  rw [add_mul, div_mul_cancel₀ _ hd]
  have hr : -u^2*(P/(-2*u)) = u*P/2 := by
    field_simp [hu]
  rw [hr]
  ring

/-- At the prescribed simple wall data the lifted trajectory projects on both open sides
to a solution of the original companion Hamilton equations in physical time. -/
theorem exists_original_physical_branches (c : ℝ[X]) (E J : ℝ) {a : ℝ}
    (ha : 0 < a) (hc : 0 < c.eval 0) (p P : ℝ) (hP : P^2 = 8 * c.eval 0)
    (hp : separatedEnergy c a p = a*E - J) :
    ∃ γ : ℝ → Phase, γ 0 = ((a, 0), (p, P)) ∧
      HasDerivAt (fun τ => (γ τ).1.2) (-P/(4*a)) 0 ∧ -P/(4*a) ≠ 0 ∧
      ∃ b > 0, ∃ S : ℝ → ℝ,
        let u := fun τ => (γ τ).1.2
        let T := physicalClock u
        let I := Ioo (-b) b
        let Jtime := Ioo (T (-b)) (T b)
        let η := companionPhase ∘ foldPhase ∘ γ ∘ S
        T 0 = 0 ∧ T (-b) < 0 ∧ 0 < T b ∧ StrictMonoOn T (Icc (-b) b) ∧
        (∀ τ ∈ I, HasDerivAt T (u τ ^ 2) τ ∧
          HasDerivAt γ (hamiltonianField (liftedHamiltonian c E) (γ τ)) τ ∧
          0 < (γ τ).1.1 ∧ liftedHamiltonian c E (γ τ) = 0 ∧
          liftedIntegral c E (γ τ).1.1 (γ τ).2.1 = J) ∧
        S 0 = 0 ∧ ContinuousOn S Jtime ∧ MapsTo S Jtime I ∧
        (∀ t ∈ Jtime, T (S t) = t) ∧ (∀ τ ∈ I, S (T τ) = τ) ∧
        (∀ t ∈ Jtime, t ≠ 0 →
          HasDerivAt η (hamiltonianField (originalHamiltonian c) (η t)) t ∧
          originalHamiltonian c (η t) = E ∧
          F c (η t).1.1 (η t).1.2 (η t).2.1 (η t).2.2 = J) ∧
        Tendsto (fun t => ((η t).1, (η t).2.1)) (𝓝[≠] (0 : ℝ)) (𝓝 ((-a, 0), -p)) ∧
        Tendsto (fun t => u (S t) * (η t).2.2) (𝓝[≠] (0 : ℝ)) (𝓝 (-P/(2*a))) := by
  obtain ⟨γ, hγ, hnormal, hne, ε, hε, hsol⟩ :=
    exists_common_level_lifted_curve c E J ha hc p P hP hp
  have hu0 : (γ 0).1.2 = 0 := congrArg (fun s : Phase => s.1.2) hγ
  have hslope : Tendsto (fun τ => (γ τ).1.2 / τ) (𝓝[≠] (0 : ℝ)) (𝓝 (-P/(4*a))) := by
    simpa only [hu0, sub_zero, zero_add, smul_eq_mul, div_eq_inv_mul] using
      hnormal.tendsto_slope_zero
  have hcont : ContinuousOn (fun τ => (γ τ).1.2) (Ioo (-ε) ε) :=
    fun τ hτ => (hsol τ hτ).1.continuousAt.fst.snd.continuousWithinAt
  obtain ⟨b, hb, hbε, hT0, _, hTl, hTr, hmono, hTd, S, hS0, hSc, hmaps, hSt, hTt, hSd⟩ :=
    exists_physicalClock_inverse hε hcont hu0 hslope hne
  have hnear {τ : ℝ} (hτ : τ ∈ Ioo (-b) b) : τ ∈ Ioo (-ε) ε :=
    ⟨(neg_lt_neg hbε).trans hτ.1, hτ.2.trans hbε⟩
  refine ⟨γ, hγ, hnormal, hne, b, hb, S, hT0, hTl, hTr, hmono, ?_, hS0, hSc,
    hmaps, hSt, hTt, ?_, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨hcurve, hx, hk, hL, _, _⟩ := hsol τ (hnear hτ)
    exact ⟨hTd τ hτ, hcurve, hx, hk, hL⟩
  · intro t ht ht0
    obtain ⟨hu, hS⟩ := hSd t ht ht0
    obtain ⟨hcurve, hx, hk, _, _, hlevels⟩ := hsol (S t) (hnear (hmaps ht))
    have hd := positive_chart hx
    let Φ := companionPhase ∘ foldPhase
    have hΦ : DifferentiableAt ℝ Φ (γ (S t)) :=
      (companionDiff (foldPhase (γ (S t))) (by simpa [foldPhase] using hd)).comp _
        (foldDiff _ hu)
    have hproj := hΦ.hasFDerivAt.comp_hasDerivAt (S t) hcurve
    have htransport := original_field_transport c E (γ (S t)) hx.ne' hu hd hk
    change fderiv ℝ Φ (γ (S t)) _ = _ at htransport
    rw [htransport] at hproj
    have hphys := hproj.scomp t hS
    rw [← mul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hu), one_smul] at hphys
    exact ⟨hphys, hlevels hu⟩

  all_goals
    let Jtime := Ioo (physicalClock (fun τ => (γ τ).1.2) (-b))
      (physicalClock (fun τ => (γ τ).1.2) b)
    have htime : Jtime ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds hTl hTr
    have hScont : ContinuousAt S 0 := hSc.continuousAt htime
    have hγcont : ContinuousAt (γ ∘ S) 0 := by
      have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
      apply ContinuousAt.comp_of_eq (hsol 0 h0).1.continuousAt hScont hS0
    have hγ0 : (γ ∘ S) 0 = ((a, 0), (p, P)) := by simpa only [Function.comp_apply, hS0]
    have hstate : Tendsto (γ ∘ S) (𝓝[≠] (0 : ℝ)) (𝓝 ((a, 0), (p, P))) := by
      rw [← hγ0]
      exact hγcont.tendsto.mono_left nhdsWithin_le_nhds
    have htimes : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ Jtime ∧ t ≠ 0 := by
      have hmem : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ Jtime := mem_nhdsWithin_of_mem_nhds htime
      exact hmem.and self_mem_nhdsWithin
  · let extended : Phase → (ℝ × ℝ) × ℝ := fun s =>
      ((-s.1.1+s.1.2^2, -s.1.1*s.1.2^2),
        -s.2.1+(s.1.2*s.2.2/2+s.1.2^2*s.2.1)/(s.1.1+s.1.2^2))
    have hext : ContinuousAt extended ((a, 0), (p, P)) := by
      have hd : a + (0 : ℝ)^2 ≠ 0 := by simpa using ha.ne'
      unfold extended
      fun_prop (disch := exact hd)
    have hlim : Tendsto (extended ∘ γ ∘ S) (𝓝[≠] (0 : ℝ)) (𝓝 ((-a, 0), -p)) := by
      simpa [extended] using hext.tendsto.comp hstate
    apply hlim.congr'
    filter_upwards [htimes] with t ht
    have hu := (hSd t ht.1 ht.2).1
    have hd := positive_chart (hsol (S t) (hnear (hmaps ht.1))).2.1
    simp only [extended, Function.comp_apply, companionPhase, foldPhase, sub_neg_eq_add]
    apply Prod.ext
    · rw [neg_mul, mul_neg]
    · exact finite_companion_momentum _ _ _ _ hu hd
  · let extended : Phase → ℝ := fun s =>
      (-s.2.2/2-s.1.2*s.2.1)/(s.1.1+s.1.2^2)
    have hext : ContinuousAt extended ((a, 0), (p, P)) := by
      have hd : a + (0 : ℝ)^2 ≠ 0 := by simpa using ha.ne'
      unfold extended
      fun_prop (disch := exact hd)
    have hlim : Tendsto (extended ∘ γ ∘ S) (𝓝[≠] (0 : ℝ)) (𝓝 (-P/(2*a))) := by
      simpa [extended, div_div] using hext.tendsto.comp hstate
    apply hlim.congr'
    filter_upwards [htimes] with t ht
    have hu := (hSd t ht.1 ht.2).1
    have hd := positive_chart (hsol (S t) (hnear (hmaps ht.1))).2.1
    simp only [extended, Function.comp_apply, companionPhase, foldPhase, sub_neg_eq_add]
    field_simp [hu, hd]

end D5.S3.Geometry.Nijenhuis.SimpleWallRegularization

/- GID: D5/S3/Geometry/Nijenhuis/SimpleWallRegularization
   generality: G
   mirror-B: D5/B/S3/Geometry/Nijenhuis/SimpleWallRegularization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Companion Hamiltonian separation and canonical regularization of a simple zero wall. -/

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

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
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hxq
  have hys : IsRoot s y := by
    have h := hyq
    rw [hs, IsRoot, eval_mul, eval_sub, eval_X, eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy.symm)
  obtain ⟨t, ht⟩ := dvd_iff_isRoot.mpr hys
  have hdiv : M.charpoly ∣ q := by
    refine ⟨t, ?_⟩
    change q = (companion (-x-y) (x*y)).charpoly * t
    rw [hs, ht, ← mul_assoc, companion_charpoly]
  have ha : aeval M q = 0 := by
    obtain ⟨f, hf⟩ := hdiv
    rw [hf, map_mul, Matrix.aeval_self_charpoly, zero_mul]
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

/-- The rational expression is real analytic throughout the positive-x chart,
including every lifted point over u = 0. -/
theorem analytic_liftedHamiltonian (c : ℝ[X]) (E : ℝ) (s : Phase) (hx : 0 < s.1.1) :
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
    (hvx.div hx' hx.ne')
  have hN := ((hu.mul (hA.sub ((analyticAt_const (v := E)).mul hden))).add hvu).sub
    (hP.div analyticAt_const (by norm_num : (8 : ℝ) ≠ 0))
  have hd : (s.1.1 + s.1.2 ^ 2) ≠ 0 :=
    (add_pos_of_pos_of_nonneg hx (sq_nonneg _)).ne'
  exact hN.div hden hd

private theorem hasDerivAt_wall_momentum (c : ℝ[X]) (E a p P : ℝ) :
    HasDerivAt (fun Q : ℝ => K c E a 0 p Q) (-P / (4*a)) P := by
  have h := ((hasDerivAt_const P (c.eval 0)).sub
    (((hasDerivAt_id P).pow 2).div_const 8)).div_const a
  convert h using 1
  · ext Q
    simp [K]
  · simp only [id_eq]
    ring

/-- At a lifted wall point the common levels are exactly the finite wall equations.
On this fibre the normal component of the Hamiltonian field is nonzero. -/
theorem wall_data (c : ℝ[X]) (E J : ℝ) {a : ℝ} (ha : 0 < a) (hc : 0 < c.eval 0)
    (p P : ℝ) :
    (K c E a 0 p P = 0 ∧ liftedIntegral c E a p = J ↔
      P^2 = 8 * c.eval 0 ∧ separatedEnergy c a p = a*E - J) ∧
    (hamiltonianField (liftedHamiltonian c E) ((a, 0), (p, P))).1.2 = -P/(4*a) ∧
    (K c E a 0 p P = 0 →
      (hamiltonianField (liftedHamiltonian c E) ((a, 0), (p, P))).1.2 ≠ 0) := by
  have hv : (hamiltonianField (liftedHamiltonian c E) ((a, 0), (p, P))).1.2 =
      -P/(4*a) := by
    have hg := (analytic_liftedHamiltonian c E ((a, 0), (p, P)) ha).differentiableAt.hasFDerivAt
    have hl : HasDerivAt (fun Q : ℝ => (((a, 0), (p, Q)) : Phase)) ((0, 0), (0, 1)) P :=
      ((hasDerivAt_const P a).prodMk (hasDerivAt_const P (0 : ℝ))).prodMk
        ((hasDerivAt_const P p).prodMk (hasDerivAt_id P))
    have hcomp := hg.comp_hasDerivAt P hl
    exact hcomp.unique (by exact hasDerivAt_wall_momentum c E a p P)
  have hK : K c E a 0 p P = 0 ↔ P^2 = 8 * c.eval 0 := by
    simp only [K, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, add_zero, neg_zero,
      div_eq_zero_iff, or_iff_left ha.ne']
    constructor <;> intro h <;> linarith
  refine ⟨?_, hv, ?_⟩
  · rw [hK, liftedIntegral]
    constructor
    · rintro ⟨hP, hJ⟩
      exact ⟨hP, by linarith⟩
    · rintro ⟨hP, hJ⟩
      exact ⟨hP, by linarith⟩
  · intro h
    rw [hv]
    apply div_ne_zero _ (mul_ne_zero (by norm_num) ha.ne')
    intro hP
    have hP0 := neg_eq_zero.mp hP
    have hsq := hK.mp h
    rw [hP0, zero_pow (by decide : 2 ≠ 0)] at hsq
    linarith

open Filter Set
open scoped Topology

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

/-- Each finite common-level wall state gives a local integral curve of the analytic
lifted Hamiltonian field. The signed square-root coordinate has nonzero crossing
velocity, with the stated punctured slope limit. -/
theorem exists_transverse_lifted_curve (c : ℝ[X]) (E J : ℝ) {a : ℝ}
    (ha : 0 < a) (hc : 0 < c.eval 0) (p P : ℝ)
    (hP : P^2 = 8 * c.eval 0) (hp : separatedEnergy c a p = a*E - J) :
    ∃ γ : ℝ → Phase, γ 0 = ((a, 0), (p, P)) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt γ (hamiltonianField (liftedHamiltonian c E) (γ t)) t ∧
        liftedHamiltonian c E (γ t) = 0) ∧
      -P/(4*a) ≠ 0 ∧
      Tendsto (fun t => (γ t).1.2 / t) (𝓝[≠] (0 : ℝ)) (𝓝 (-P/(4*a))) := by
  let s : Phase := ((a, 0), (p, P))
  have h := contDiffAt_hamiltonianField (analytic_liftedHamiltonian c E s ha)
  obtain ⟨γ, hγ, ε, hε, hsol⟩ := h.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hsol' : ∀ t ∈ Ioo (-ε) ε,
      HasDerivAt γ (hamiltonianField (liftedHamiltonian c E) (γ t)) t := by
    simpa only [zero_sub, zero_add] using hsol
  obtain ⟨hlevels, hv, hn⟩ := wall_data c E J ha hc p P
  have hK := (hlevels.mpr ⟨hP, hp⟩).1
  have hf := hsol' 0 ⟨neg_lt_zero.mpr hε, hε⟩
  let pr : Phase →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  have hzero := pr.hasFDerivAt.comp_hasDerivAt 0 hf
  rw [hγ] at hzero
  change HasDerivAt (fun t => (γ t).1.2)
    (hamiltonianField (liftedHamiltonian c E) ((a, 0), (p, P))).1.2 0 at hzero
  rw [hv] at hzero
  have hu0 : (γ 0).1.2 = 0 := congrArg (fun z : Phase => z.1.2) hγ
  have hnv := hn hK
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
    have hG := (analytic_liftedHamiltonian c E (γ t) hx).differentiableAt.hasFDerivAt
    simpa only [G, hamiltonian_energy_derivative] using hG.comp_hasDerivAt t (hsol' t htime)
  have hconst : ∀ t ∈ Ioo (-δ) δ, G (γ t) = 0 := by
    intro t ht
    have h00 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
    have hcon := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hderiv t ht).deriv) ht h00
    have hinitial : G (γ 0) = 0 := by simpa only [hγ, G, liftedHamiltonian] using hK
    exact hcon.trans hinitial
  exact ⟨γ, hγ, ⟨δ, hδ, fun t ht => ⟨hsol' t (hbounds t ht).2, hconst t ht⟩⟩,
    hnv, by simpa only [hu0, sub_zero, zero_add, smul_eq_mul, div_eq_inv_mul] using hzero.tendsto_slope_zero⟩

end D5.S3.Geometry.Nijenhuis.SimpleWallRegularization

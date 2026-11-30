/- GID: D5/S3/Geometry/Poisson/PaisPoissonCenter
   generality: G
   mirror-B: D5/B/S3/Geometry/Poisson/PaisPoissonCenter
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The full real polynomial Poisson center of the signed resonant Pais quotient. -/

import D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism

/-! The full Poisson center in affine energy coordinates for the signed Pais brackets. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace D5.S3.Geometry.Poisson.PaisPoissonCenter

open Omega.PaisPoisson Polynomial
open PaisPoissonNonisomorphism

variable {n m : ℕ}

/-- An element killed by the rotation Hamiltonian is a polynomial in the two energies. -/
private theorem rotation_kernel {b : SkewBiderivation (A n m)} {Ω : ℝ}
    (hΩ : Ω ≠ 0) (huv : b.ham u v = 0) (hux : b.ham u x = Ω • y)
    (huy : b.ham u y = -(Ω • x)) {a : A n m} (ha : b.ham u a = 0) :
    ∃ p : UV, a = inclV p := by
  let D := b.ham u
  have hc : D (u - v) = 0 := by
    change b.ham u (u - v) = 0
    rw [map_sub (b.ham u), b.self_zero, huv]
    simp
  have hv : D v = 0 := huv
  have hd : D a = 0 := ha
  have hformula : D a = Ω • (incl (derivative a.re) * y +
      incl ((rad n m) * derivative a.im - xb * a.im)) := by
    conv_lhs => rw [normal a]
    rw [map_add D, leibniz_mul (S := A n m) D (incl a.im) y,
      deriv_formula_X D hc hv a.re, deriv_formula_X D hc hv a.im,
      show D x = Ω • y from hux, show D y = -(Ω • x) from huy]
    have hs (z : A n m) : Ω • z = algebraMap ℝ (A n m) Ω * z := Algebra.smul_def Ω z
    simp only [hs]
    rw [map_sub (incl (n := n) (m := m)), map_mul (incl (n := n) (m := m)),
      map_mul (incl (n := n) (m := m)), ← y_sq]
    change _ = algebraMap ℝ (A n m) Ω *
      (incl (derivative a.re) * y + (y ^ 2 * incl (derivative a.im) - x * incl a.im))
    ring
  have hcoords : incl (derivative a.re) * y +
      incl (rad n m * derivative a.im - xb * a.im) = (0 : A n m) := by
    rw [hformula] at hd
    exact (smul_eq_zero_iff_right hΩ).mp hd
  have hp : derivative a.re = 0 := by
    have him := congrArg (fun z : A n m => z.im) hcoords
    simpa only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, incl,
      IsScalarTower.toAlgHom_apply, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
      y, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, mul_one, mul_zero, zero_mul, zero_add,
      add_zero, QuadraticAlgebra.im_zero] using him
  have hq : a.im = 0 := by
    apply no_poly_ode (uu ^ n * vv ^ m)
    have hre := congrArg (fun z : A n m => z.re) hcoords
    simpa only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, incl,
      IsScalarTower.toAlgHom_apply, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
      y, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, mul_zero, zero_mul, zero_add,
      QuadraticAlgebra.re_zero] using hre
  let p := a.re.coeff 0
  have he : a.re = C p := eq_C_of_derivative_eq_zero hp
  exact ⟨p, by rw [normal a, he, incl_C, hq]; simp⟩

/-- Substitute w = v - s u, t = u for the two nested polynomial variables. -/
private def signedCoords (s : ℝ) : UV →ₐ[ℝ] UV :=
  aevalTower (aeval (vv - s • uu)) uu

/-- In the new coordinates the old variables are c = t - (w + s t), v = w + s t. -/
private def oldCoords (s : ℝ) : UV →ₐ[ℝ] UV :=
  aevalTower (aeval (X - (C cx + s • X))) (C cx + s • X)

private theorem signedCoords_inverse (s : ℝ) :
    (signedCoords s).comp (oldCoords s) = AlgHom.id ℝ UV := by
  apply algHom_ext'
  · apply algHom_ext
    change signedCoords s (oldCoords s (C X)) = C X
    simp only [oldCoords, aevalTower_C, aeval_X, map_sub, map_add, map_smul,
      signedCoords, aevalTower_X, aevalTower_C]
    change (C cx + vv) - ((vv - s • (C cx + vv)) + s • (C cx + vv)) = C X
    abel
  · change signedCoords s (oldCoords s X) = X
    simp only [oldCoords, aevalTower_X, map_add, map_smul, signedCoords, aevalTower_C, aeval_X]
    change (vv - s • uu) + s • uu = vv
    abel

private theorem oldCoords_inverse (s : ℝ) :
    (oldCoords s).comp (signedCoords s) = AlgHom.id ℝ UV := by
  apply algHom_ext'
  · apply algHom_ext
    change oldCoords s (signedCoords s (C X)) = C X
    simp only [signedCoords, aevalTower_C, aeval_X, map_sub, map_smul, uu, vv,
      map_add, oldCoords, aevalTower_X, aevalTower_C]
    rw [show (X - (C cx + s • X) + (C cx + s • X) : UV) = X by abel]
    abel
  · change oldCoords s (signedCoords s X) = X
    simp only [signedCoords, aevalTower_X, uu, vv, map_add, oldCoords, aevalTower_C, aeval_X]
    abel

private theorem signedCoords_injective (s : ℝ) : Function.Injective (signedCoords s) := by
  have hinv : Function.LeftInverse (oldCoords s) (signedCoords s) :=
    fun p => AlgHom.congr_fun (oldCoords_inverse s) p
  exact hinv.injective

private theorem model_center {b : SkewBiderivation (A n m)} {Ω s : ℝ}
    (h : GeneratorTable (n := n) (m := m) b u v x y Ω s) (hΩ : Ω ≠ 0) (a : A n m) :
    (∀ z, b.ham a z = 0) ↔ a ∈ Set.range (aeval (v - s • u) : ℝ[X] →ₐ[ℝ] A n m) := by
  let w : A n m := v - s • u
  have hw (z : A n m) : b.ham z w = 0 := by
    have hz : ∀ z' : A n m, b.ham w z' = 0 := by
      apply deriv_vanish (b.ham w)
      · rw [b.skew w u, show w = v - s • u from rfl, map_sub, Derivation.map_smul, h.uv, b.self_zero]
        simp
      · rw [b.skew w v, show w = v - s • u from rfl, map_sub, Derivation.map_smul, b.self_zero,
          b.skew v u, h.uv]
        simp
      · rw [b.skew w x, show w = v - s • u from rfl, map_sub, Derivation.map_smul, b.skew x v,
          b.skew x u, h.vx, h.ux]
        simp only [smul_neg, smul_comm Ω s, sub_self, neg_zero]
      · rw [b.skew w y, show w = v - s • u from rfl, map_sub, Derivation.map_smul, b.skew y v,
          b.skew y u, h.vy, h.uy]
        simp only [neg_neg, smul_comm Ω s, sub_self, neg_zero]
    rw [b.skew z w, hz z]
    simp
  have hpoly (z : A n m) (p : CPoly) : b.ham z (aeval w p) = 0 := by
    rw [(b.ham z).map_aeval, hw z, smul_zero]
  constructor
  · intro ha
    have hu : b.ham u a = 0 := by rw [b.skew u a, ha u, neg_zero]
    obtain ⟨p, hp⟩ := rotation_kernel hΩ h.uv h.ux h.uy hu
    let q := oldCoords s p
    have hpq : signedCoords s q = p := AlgHom.congr_fun (signedCoords_inverse s) p
    let F : UV →ₐ[ℝ] A n m := inclV.comp (signedCoords s)
    have hFC (r : CPoly) : F (C r) = aeval w r := by
      have hF : F.comp CAlgHom = aeval w := by
        apply algHom_ext
        change inclV (signedCoords s (C X)) = aeval w X
        simp only [signedCoords, aevalTower_C, aeval_X, map_sub, map_smul]
        rfl
      exact AlgHom.congr_fun hF r
    have hFX : F X = u := by
      change inclV (signedCoords s X) = u
      rw [signedCoords, aevalTower_X]
      rfl
    have haF : a = F q := by
      change a = inclV (signedCoords s q)
      rw [hpq, hp]
    have hx : b.ham x a = 0 := by rw [b.skew x a, ha x, neg_zero]
    rw [haF, deriv_poly F (b.ham x) (fun r => by rw [hFC, hpoly]),
      hFX, b.skew x u, h.ux, mul_neg, neg_eq_zero] at hx
    rw [Algebra.mul_smul_comm] at hx
    have hprod := (smul_eq_zero_iff_right hΩ).mp hx
    have him := congrArg (fun z : A n m => z.im) hprod
    have hC : (C (signedCoords s (derivative q)) : B) = 0 := by
      change (incl (C (signedCoords s (derivative q))) * y).im = (0 : A n m).im at him
      simpa only [QuadraticAlgebra.im_mul, incl, IsScalarTower.toAlgHom_apply,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, y, QuadraticAlgebra.re_omega,
        QuadraticAlgebra.im_omega, mul_one, mul_zero, zero_mul, zero_add, add_zero, QuadraticAlgebra.im_zero]
        using him
    have hd : derivative q = 0 := signedCoords_injective s
      ((C_injective (hC.trans C_0.symm)).trans (map_zero (signedCoords s)).symm)
    exact ⟨q.coeff 0,
      (haF.trans ((congrArg F (eq_C_of_derivative_eq_zero hd)).trans (hFC (q.coeff 0)))).symm⟩
  · rintro ⟨p, rfl⟩ z
    rw [b.skew, hpoly z p, neg_zero]

/-- For every real sign parameter and nonzero frequency the entire center of the
full real quotient is the image of the polynomial algebra in v - s u. -/
theorem result (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (Ω s : ℝ) (hΩ : Ω ≠ 0)
    (a : Paper n m) :
    (∀ z : Paper n m, (paperPoisson n m hn hm Ω s).bracket.ham a z = 0) ↔
      a ∈ Set.range (aeval (qv n m - s • qu n m) : ℝ[X] →ₐ[ℝ] Paper n m) := by
  let b := (paperPoisson n m hn hm Ω s).bracket
  let e := paperEquiv n m
  have h := generatorTable_conjugate
    (quotientBracket_table n m hn hm Ω s) e
  change GeneratorTable (n := n) (m := m) (conjugate e b) (e (qu n m)) (e (qv n m))
    (e (qx n m)) (e (qy n m)) Ω s at h
  simp only [e, paperEquiv_qu, paperEquiv_qv, paperEquiv_qx, paperEquiv_qy] at h
  have hcenter : (∀ z : Paper n m, b.ham a z = 0) ↔
      (∀ z : A n m, (conjugate e b).ham (e a) z = 0) := by
    constructor
    · intro ha z
      obtain ⟨z, rfl⟩ := e.surjective z
      rw [conjugate_apply, ha z, map_zero]
    · intro ha z
      apply e.injective
      rw [← conjugate_apply, ha, map_zero]
  have heval (p : CPoly) :
      e (aeval (qv n m - s • qu n m) p) = aeval (v - s • u) p := by
    rw [← aeval_algHom_apply e]
    simp [e]
  change (∀ z : Paper n m, b.ham a z = 0) ↔ _
  rw [hcenter, model_center h hΩ]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, e.injective ((heval p).trans hp)⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, (heval p).symm.trans (congrArg e hp)⟩

#print axioms result

end D5.S3.Geometry.Poisson.PaisPoissonCenter

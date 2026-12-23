/- GID: D5/S3/Geometry/Nijenhuis/Conservation
   generality: G
   mirror-B: D5/B/S3/Geometry/Nijenhuis/Conservation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Conservation and the closed-real separation identity for the companion Hamiltonian. -/

import D5.S3.Geometry.Nijenhuis.WallReflection

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The original companion equations preserve both integrals and yield the lower-root level identity. -/

open Polynomial Set
open scoped Matrix Topology
open D5.S3.Geometry.Nijenhuis.SimpleWallRegularization
open D5.S3.Geometry.Nijenhuis.ReverseAttachment
open D5.S3.Geometry.Nijenhuis.OrderedEndpoint
open D5.S3.Geometry.Nijenhuis.WallReflection

namespace D5.S3.Geometry.Nijenhuis.Conservation

noncomputable section

def quintic (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) : ℝ[X] :=
  C a₀ + C a₁ * X + C a₂ * X^2 + C a₃ * X^3 + C a₄ * X^4 + C a₅ * X^5

variable (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ)

private def g₁ (w z : ℝ) : ℝ :=
  -a₀/z + a₂ - a₃*w + a₄*(w^2-z) + a₅*(2*w*z-w^3)

private def g₂ (w z : ℝ) : ℝ :=
  -a₀*w/z + a₁ - a₃*z + a₄*w*z + a₅*(z^2-w^2*z)

private def A (w z : ℝ) : ℝ := -a₃ + 2*a₄*w + a₅*(2*z-3*w^2)
private def B (w z : ℝ) : ℝ := a₀/z^2 - a₄ + 2*a₅*w

private theorem potential_quintic (w z : ℝ) (hz : z ≠ 0) :
    potential (quintic a₀ a₁ a₂ a₃ a₄ a₅) w z =
      g₁ a₀ a₂ a₃ a₄ a₅ w z • companion w z +
        g₂ a₀ a₁ a₃ a₄ a₅ w z • 1 := by
  let M := companion w z
  have hinv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr (by
      simpa [M, companion, Matrix.det_fin_two] using hz))
  have he : aeval M (quintic a₀ a₁ a₂ a₃ a₄ a₅) =
      (g₁ a₀ a₂ a₃ a₄ a₅ w z • M + g₂ a₀ a₁ a₃ a₄ a₅ w z • 1) * M := by
    simp only [quintic, map_add, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      one_mul, add_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, companion, pow_succ, g₁, g₂] <;>
      field_simp <;> ring
  change aeval M _ * M⁻¹ = _
  rw [he, mul_assoc, hinv, mul_one]

private theorem g₁_deriv {w z : ℝ → ℝ} {dw dz t : ℝ}
    (hw : HasDerivAt w dw t) (hz : HasDerivAt z dz t) (hn : z t ≠ 0) :
    HasDerivAt (fun t => g₁ a₀ a₂ a₃ a₄ a₅ (w t) (z t))
      (A a₃ a₄ a₅ (w t) (z t)*dw + B a₀ a₄ a₅ (w t) (z t)*dz) t := by
  unfold g₁ A B
  convert ((((hasDerivAt_const t (-a₀)).div hz hn).add_const a₂).sub
    (hw.const_mul a₃)).add
    (((hw.pow 2).sub hz).const_mul a₄) |>.add
      (((((hw.const_mul 2).mul hz).sub (hw.pow 3))).const_mul a₅) using 1
  field_simp
  ring

private theorem g₂_deriv {w z : ℝ → ℝ} {dw dz t : ℝ}
    (hw : HasDerivAt w dw t) (hz : HasDerivAt z dz t) (hn : z t ≠ 0) :
    HasDerivAt (fun t => g₂ a₀ a₁ a₃ a₄ a₅ (w t) (z t))
      (-(z t)*B a₀ a₄ a₅ (w t) (z t)*dw +
        (A a₃ a₄ a₅ (w t) (z t) + w t*B a₀ a₄ a₅ (w t) (z t))*dz) t := by
  unfold g₂ A B
  convert (((((hw.const_mul (-a₀)).div hz hn).add_const a₁).sub
    (hz.const_mul a₃)).add ((hw.mul hz).const_mul a₄)).add
    (((hz.pow 2).sub ((hw.pow 2).mul hz)).const_mul a₅) using 1
  · ext q
    simp
    ring
  · simp
    field_simp
    ring

private abbrev originalF (c : ℝ[X]) (s : Phase) : ℝ :=
  F c s.1.1 s.1.2 s.2.1 s.2.2

private theorem H_eq (s : Phase) (hz : s.1.2 ≠ 0) :
    originalHamiltonian (quintic a₀ a₁ a₂ a₃ a₄ a₅) s =
      s.2.1*s.2.2 + s.1.1*s.2.2^2/2 + g₁ a₀ a₂ a₃ a₄ a₅ s.1.1 s.1.2 := by
  unfold originalHamiltonian H
  rw [potential_quintic _ _ _ _ _ _ _ _ hz]
  simp [companion]

private theorem F_eq (s : Phase) (hz : s.1.2 ≠ 0) :
    originalF (quintic a₀ a₁ a₂ a₃ a₄ a₅) s =
      (-s.2.1^2 - 2*s.1.1*s.2.1*s.2.2 + (s.1.2-s.1.1^2)*s.2.2^2)/2 -
        g₂ a₀ a₁ a₃ a₄ a₅ s.1.1 s.1.2 := by
  unfold originalF F
  rw [potential_quintic _ _ _ _ _ _ _ _ hz]
  simp [companion]

private theorem H_deriv {η : ℝ → Phase} {v : Phase} {t : ℝ}
    (hη : HasDerivAt η v t) (hz : (η t).1.2 ≠ 0) :
    let w := (η t).1.1
    let z := (η t).1.2
    let l := (η t).2.1
    let r := (η t).2.2
    HasDerivAt (originalHamiltonian (quintic a₀ a₁ a₂ a₃ a₄ a₅) ∘ η)
      ((r^2/2 + A a₃ a₄ a₅ w z)*v.1.1 + B a₀ a₄ a₅ w z*v.1.2 +
        r*v.2.1 + (l+w*r)*v.2.2) t := by
  dsimp only
  have hw : HasDerivAt (fun q => (η q).1.1) v.1.1 t := hη.fst.fst
  have hz' : HasDerivAt (fun q => (η q).1.2) v.1.2 t := hη.fst.snd
  have hl : HasDerivAt (fun q => (η q).2.1) v.2.1 t := hη.snd.fst
  have hr : HasDerivAt (fun q => (η q).2.2) v.2.2 t := hη.snd.snd
  have hg := g₁_deriv a₀ a₂ a₃ a₄ a₅ hw hz' hz
  have he := ((hl.mul hr).add ((hw.mul (hr.pow 2)).div_const 2)).add hg
  have heq : (originalHamiltonian (quintic a₀ a₁ a₂ a₃ a₄ a₅) ∘ η) =ᶠ[𝓝 t]
      (fun s => (η s).2.1*(η s).2.2 + (η s).1.1*(η s).2.2^2/2 +
        g₁ a₀ a₂ a₃ a₄ a₅ (η s).1.1 (η s).1.2) := by
    filter_upwards [(hη.continuousAt.fst.snd).eventually_ne hz] with s hs
    exact H_eq a₀ a₁ a₂ a₃ a₄ a₅ (η s) hs
  convert he.congr_of_eventuallyEq heq using 1
  simp
  ring

private theorem F_deriv {η : ℝ → Phase} {v : Phase} {t : ℝ}
    (hη : HasDerivAt η v t) (hz : (η t).1.2 ≠ 0) :
    let w := (η t).1.1
    let z := (η t).1.2
    let l := (η t).2.1
    let r := (η t).2.2
    let a := A a₃ a₄ a₅ w z
    let b := B a₀ a₄ a₅ w z
    HasDerivAt (originalF (quintic a₀ a₁ a₂ a₃ a₄ a₅) ∘ η)
      ((-l*r-w*r^2+z*b)*v.1.1 + (r^2/2-a-w*b)*v.1.2 +
        (-l-w*r)*v.2.1 + (-w*l+(z-w^2)*r)*v.2.2) t := by
  dsimp only
  have hw : HasDerivAt (fun q => (η q).1.1) v.1.1 t := hη.fst.fst
  have hz' : HasDerivAt (fun q => (η q).1.2) v.1.2 t := hη.fst.snd
  have hl : HasDerivAt (fun q => (η q).2.1) v.2.1 t := hη.snd.fst
  have hr : HasDerivAt (fun q => (η q).2.2) v.2.2 t := hη.snd.snd
  have hg := g₂_deriv a₀ a₁ a₃ a₄ a₅ hw hz' hz
  have hkin := ((hl.pow 2).neg.sub (((hw.const_mul 2).mul hl).mul hr)).add
    ((hz'.sub (hw.pow 2)).mul (hr.pow 2))
  have he := (hkin.div_const 2).sub hg
  have heq : (originalF (quintic a₀ a₁ a₂ a₃ a₄ a₅) ∘ η) =ᶠ[𝓝 t]
      (fun s => (-(η s).2.1^2 - 2*(η s).1.1*(η s).2.1*(η s).2.2 +
        ((η s).1.2-(η s).1.1^2)*(η s).2.2^2)/2 -
        g₂ a₀ a₁ a₃ a₄ a₅ (η s).1.1 (η s).1.2) := by
    filter_upwards [(hη.continuousAt.fst.snd).eventually_ne hz] with s hs
    exact F_eq a₀ a₁ a₂ a₃ a₄ a₅ (η s) hs
  convert he.congr_of_eventuallyEq heq using 1
  simp
  ring

private theorem explicit_field (s : Phase) (hz : s.1.2 ≠ 0) :
    hamiltonianField (originalHamiltonian (quintic a₀ a₁ a₂ a₃ a₄ a₅)) s =
      ((s.2.2, s.2.1+s.1.1*s.2.2),
        (-(s.2.2^2/2+A a₃ a₄ a₅ s.1.1 s.1.2), -B a₀ a₄ a₅ s.1.1 s.1.2)) := by
  let G := originalHamiltonian (quintic a₀ a₁ a₂ a₃ a₄ a₅)
  let h := fun q : Phase => q.2.1*q.2.2 + q.1.1*q.2.2^2/2 +
    g₁ a₀ a₂ a₃ a₄ a₅ q.1.1 q.1.2
  have hh : DifferentiableAt ℝ h s := by
    unfold h g₁
    fun_prop
  have hG : DifferentiableAt ℝ G s := hh.congr_of_eventuallyEq (by
    filter_upwards [(continuous_snd.comp continuous_fst).continuousAt.eventually_ne hz] with q hq
    exact H_eq a₀ a₁ a₂ a₃ a₄ a₅ q hq)
  have hline (v : Phase) : HasDerivAt (fun t : ℝ => s + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add s)
  have hv (v : Phase) :
      fderiv ℝ G s v =
        ((s.2.2^2/2 + A a₃ a₄ a₅ s.1.1 s.1.2)*v.1.1 +
          B a₀ a₄ a₅ s.1.1 s.1.2*v.1.2 +
          s.2.2*v.2.1 + (s.2.1+s.1.1*s.2.2)*v.2.2) := by
    have hu := hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline v) (by simp)
    have hd := H_deriv a₀ a₁ a₂ a₃ a₄ a₅ (hline v) (by simpa using hz)
    exact hu.unique (by simpa [G] using hd)
  simp [hamiltonianField, ← show G = originalHamiltonian _ from rfl, hv]

/-- Both original levels are constant on an oriented solution in the invertible chart.
The discriminant and the ordering of the eigenvalues are unrestricted. -/
theorem levels_of_hamiltonian_equation {I : Set ℝ} (ho : IsOpen I) (hI : IsPreconnected I)
    {η : ℝ → Phase} {σ : ℝ}
    (hη : ∀ t ∈ I, (η t).1.2 ≠ 0 ∧ HasDerivAt η
      (σ • hamiltonianField (originalHamiltonian (quintic a₀ a₁ a₂ a₃ a₄ a₅)) (η t)) t)
    {s : ℝ} (hs : s ∈ I) :
    ∀ t ∈ I, originalHamiltonian (quintic a₀ a₁ a₂ a₃ a₄ a₅) (η t) =
      originalHamiltonian (quintic a₀ a₁ a₂ a₃ a₄ a₅) (η s) ∧
      F (quintic a₀ a₁ a₂ a₃ a₄ a₅) (η t).1.1 (η t).1.2 (η t).2.1 (η t).2.2 =
      F (quintic a₀ a₁ a₂ a₃ a₄ a₅) (η s).1.1 (η s).1.2 (η s).2.1 (η s).2.2 := by
  let c := quintic a₀ a₁ a₂ a₃ a₄ a₅
  have hh (t) (ht : t ∈ I) : HasDerivAt (originalHamiltonian c ∘ η) 0 t := by
    obtain ⟨hz, hd⟩ := hη t ht
    convert H_deriv a₀ a₁ a₂ a₃ a₄ a₅ hd hz using 1
    rw [explicit_field _ _ _ _ _ _ _ hz]
    simp only [Prod.smul_mk, smul_eq_mul]
    ring
  have hf (t) (ht : t ∈ I) : HasDerivAt (originalF c ∘ η) 0 t := by
    obtain ⟨hz, hd⟩ := hη t ht
    convert F_deriv a₀ a₁ a₂ a₃ a₄ a₅ hd hz using 1
    rw [explicit_field _ _ _ _ _ _ _ hz]
    simp only [Prod.smul_mk, smul_eq_mul]
    ring
  intro t ht
  exact ⟨ho.is_const_of_deriv_eq_zero hI
    (fun u hu => (hh u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hh u hu).deriv) ht hs,
    ho.is_const_of_deriv_eq_zero hI
    (fun u hu => (hf u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hf u hu).deriv) ht hs⟩

/-- The lower separation identity throughout the closed real spectrum, including
the repeated-eigenvalue parabola, in the original momenta. -/
theorem lower_root_level (s : Phase) (hd : 0 ≤ s.1.1^2 - 4 * s.1.2)
    (hz : s.1.2 ≠ 0) :
    let c := quintic a₀ a₁ a₂ a₃ a₄ a₅
    let y := (orderedRoots s).1.2
    let r := (orderedRoots s).2.2
    (-y * r^2 = 2 * (c.eval y + originalF c s * y - originalHamiltonian c s * y^2)) := by
  dsimp only
  let x := (orderedRoots s).1.1
  let y := (orderedRoots s).1.2
  have hsum : s.1.1 = -x-y := by dsimp [x, y, orderedRoots]; ring
  have hprod : s.1.2 = x*y := by
    have h := Real.sq_sqrt hd
    dsimp [x, y, orderedRoots]
    nlinarith only [h]
  have hn : x*y ≠ 0 := hprod ▸ hz
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hn
  rw [H_eq _ _ _ _ _ _ _ hz, F_eq _ _ _ _ _ _ _ hz]
  change -y * (-s.2.1 + x*s.2.2)^2 =
    2 * ((quintic a₀ a₁ a₂ a₃ a₄ a₅).eval y +
      ((-s.2.1^2 - 2*s.1.1*s.2.1*s.2.2 + (s.1.2-s.1.1^2)*s.2.2^2)/2 -
        g₂ a₀ a₁ a₃ a₄ a₅ s.1.1 s.1.2)*y -
      (s.2.1*s.2.2 + s.1.1*s.2.2^2/2 + g₁ a₀ a₂ a₃ a₄ a₅ s.1.1 s.1.2)*y^2)
  rw [hsum, hprod]
  simp only [quintic, eval_add, eval_mul, eval_C, eval_pow, eval_X, g₁, g₂]
  field_simp [hx, hy]
  ring

end

end D5.S3.Geometry.Nijenhuis.Conservation

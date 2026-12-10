/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveFifthBorder
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFiveFifthBorder
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Coupled residual and symmetric-border estimates for an aligned singular slice of a flat real five-by-five product Gram. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators RealInnerProductSpace Kronecker

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthBorder

open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal
  (bessel_slice diag_on_basis energy exists_aligned_fifth_border_data flat_norm_lp gramSlice
    quadratic_symmetricPart slice_pairing squared_slice_pairing symmetricPart
    symmetricPart_hermitian)

section

variable {κ : Type*} [Fintype κ]

open scoped InnerProductSpace in
private theorem rayleigh_residual_sq_of_two_eigenvectors
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗ[ℝ] E) (u v : E) (upper lower : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hAu : A u = upper • u) (hAv : A v = lower • v)
    (α β : ℝ) (hunit : α ^ 2 + β ^ 2 = 1) :
    let w := α • u + β • v
    let m := ⟪w, A w⟫_ℝ
    ‖A w - m • w‖ ^ 2 = (upper - m) * (m - lower) := by
  dsimp only
  let w := α • u + β • v
  let m := ⟪w, A w⟫_ℝ
  change ‖A w - m • w‖ ^ 2 = (upper - m) * (m - lower)
  have hvu : ⟪v, u⟫_ℝ = 0 := (real_inner_comm u v).trans huv
  have huu : ⟪u, u⟫_ℝ = 1 := by simp [hu]
  have hvv : ⟪v, v⟫_ℝ = 1 := by simp [hv]
  have hm : m = α ^ 2 * upper + β ^ 2 * lower := by
    simp only [m, w, map_add, map_smul, hAu, hAv, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, huu, hvv, huv, hvu]
    ring
  have hres : A w - m • w = (α * (upper - m)) • u + (β * (lower - m)) • v := by
    simp only [w, map_add, map_smul, hAu, hAv, smul_add, smul_smul, mul_sub]
    rw [mul_comm α m, mul_comm β m, sub_smul, sub_smul]
    abel
  rw [hres, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    huu, hvv, huv, hvu]
  linear_combination m ^ 2 * hunit + 2 * m * hm - (upper + lower) * hm -
    upper * lower * hunit

/-- Weighted Cauchy–Schwarz after isolating one summand of the actual vector residual.
The remaining summands and the total residual share the same squared-norm budget. -/
private theorem weighted_residual_deficit
    {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ι → ℝ) (z : ι → E) (h r : ℝ) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hz : ∀ j, ‖z j‖ ^ 2 = 1 - d j ^ 2)
    (hres : ‖∑ j, d j • z j‖ ^ 2 ≤ h * r) (i : ι) :
    d i ^ 2 * (1 - d i ^ 2) ≤
      ((∑ j ∈ Finset.univ.erase i, d j ^ 2) + h) *
      ((∑ j ∈ Finset.univ.erase i, (1 - d j ^ 2)) + r) := by
  let R := ∑ j, d j • z j
  let v (j : ι) := if j = i then R else -(d j • z j)
  let f (j : ι) := if j = i then h else d j ^ 2
  let b (j : ι) := if j = i then r else 1 - d j ^ 2
  have hs : (∑ j, v j) = d i • z i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [v, ite_eq_left rfl]
    rw [Finset.sum_congr rfl (fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)),
      Finset.sum_neg_distrib, ← sub_eq_neg_add]
    dsimp only [R]
    rw [← Finset.sum_erase_add _ (fun j => d j • z j) (Finset.mem_univ i)]
    abel
  have hf : (∑ j, f j) = (∑ j ∈ Finset.univ.erase i, d j ^ 2) + h := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [f, ite_eq_left rfl]
    rw [Finset.sum_congr rfl (fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj))]
  have hb : (∑ j, b j) = (∑ j ∈ Finset.univ.erase i, (1 - d j ^ 2)) + r := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [b, ite_eq_left rfl]
    rw [Finset.sum_congr rfl (fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj))]
  have hf0 (j : ι) : 0 ≤ f j := by
    by_cases hj : j = i <;> simp [f, hj, hh, sq_nonneg]
  have hb0 (j : ι) : 0 ≤ b j := by
    by_cases hj : j = i
    · simp [b, hj, hr]
    · simp [b, hj, ← hz j]
  have hnorm (j : ι) : ‖v j‖ ^ 2 ≤ f j * b j := by
    by_cases hj : j = i
    · simpa [v, f, b, hj, R] using hres
    · simp [v, f, b, hj, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hz]
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := fun j => ‖v j‖) (f := f) (g := b) (Finset.univ : Finset ι)
    (fun j _ => hf0 j) (fun j _ => hb0 j) (fun j _ => hnorm j)
  have ht := norm_sum_le (Finset.univ : Finset ι) v
  rw [hs] at ht
  have hsq := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg (v j))).2 ht
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hz] at hsq
  rw [hf, hb] at hc
  exact hsq.trans hc

/-- Four aligned cells. The exact Rayleigh residual implies both a quadratic
deficit bound and a rational bound, with a sharper linear bound before division. -/
private theorem coupled_deficit_four
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Fin 4 → ℝ) (z : Fin 4 → E) (δ g : ℝ)
    (hz : ∀ i, ‖z i‖ ^ 2 = 1 - d i ^ 2)
    (hΔ : (∑ i, (1 - d i ^ 2)) ≤ δ)
    (hg : 0 ≤ g - δ + (∑ i, (1 - d i ^ 2)))
    (hres : ‖∑ i, d i • z i‖ ^ 2 ≤
      (g - δ + (∑ i, (1 - d i ^ 2))) * (δ - (∑ i, (1 - d i ^ 2))))
    (i : Fin 4) :
    let a := 1 - d i ^ 2
    0 ≤ a ∧ a ≤ δ ∧
      a * (4 + g - a) ≤ (3 + g) * δ ∧
      (0 < 4 + g - δ → a ≤ (3 + g) * δ / (4 + g - δ)) ∧
      a * (4 + g - 2 * δ) ≤ δ * (3 + g - δ) ∧
      (0 < 4 + g - 2 * δ → a ≤ δ * (3 + g - δ) / (4 + g - 2 * δ)) := by
  let a := 1 - d i ^ 2
  let Δ := ∑ j : Fin 4, (1 - d j ^ 2)
  change 0 ≤ a ∧ a ≤ δ ∧
      a * (4 + g - a) ≤ (3 + g) * δ ∧
      (0 < 4 + g - δ → a ≤ (3 + g) * δ / (4 + g - δ)) ∧
      a * (4 + g - 2 * δ) ≤ δ * (3 + g - δ) ∧
      (0 < 4 + g - 2 * δ → a ≤ δ * (3 + g - δ) / (4 + g - 2 * δ))
  have ha0 (j : Fin 4) : 0 ≤ 1 - d j ^ 2 := by rw [← hz]; positivity
  have ha : 0 ≤ a := ha0 i
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin 4))
    (fun j => 1 - d j ^ 2) (Finset.mem_univ i)
  change (∑ j ∈ Finset.univ.erase i, (1 - d j ^ 2)) + a = Δ at hsum
  have hΔa : a ≤ Δ := by
    have h := Finset.sum_nonneg (s := Finset.univ.erase i) (fun j _ => ha0 j)
    linarith only [hsum, h]
  have hda : a ≤ δ := hΔa.trans hΔ
  have hd : (∑ j ∈ Finset.univ.erase i, d j ^ 2) = 3 - Δ + a := by
    have hh : (∑ j ∈ Finset.univ.erase i, (1 - d j ^ 2)) =
        3 - (∑ j ∈ Finset.univ.erase i, d j ^ 2) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    linarith only [hsum, hh]
  have hc := weighted_residual_deficit d z (g - δ + Δ) (δ - Δ) hg
    (sub_nonneg.mpr hΔ) hz hres i
  have hsa : (∑ j ∈ Finset.univ.erase i, (1 - d j ^ 2)) = Δ - a := by linarith only [hsum]
  rw [hd, hsa] at hc
  have hstrong : a * (4 + g - 2 * δ) ≤ δ * (3 + g - δ) := by
    dsimp only [a] at *
    nlinarith only [hc]
  have hweak : a * (4 + g - a) ≤ (3 + g) * δ := by
    nlinarith only [hstrong, sq_nonneg (δ - a)]
  refine ⟨ha, hda, hweak, ?_, hstrong, ?_⟩
  · intro hpos
    apply (le_div_iff₀ hpos).2
    nlinarith only [hweak, mul_nonneg ha (sub_nonneg.mpr hda)]
  · intro hpos
    exact (le_div_iff₀ hpos).2 hstrong

open scoped InnerProductSpace in
private theorem aligned_singular_slice_residual [DecidableEq κ]
    (G : Matrix κ (Fin 5 × Fin 5) ℝ) (w : EuclideanSpace ℝ κ) (hw : ‖w‖ = 1)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (d : Fin 5 → ℝ) (hd : d (Fin.last 4) = 0)
    (hD : gramSlice G w = Matrix.diagonal d) :
    let Q (i : Fin 4) : EuclideanSpace ℝ κ :=
      WithLp.toLp 2 (fun l => G l (i.castSucc, i.castSucc))
    let z (i : Fin 4) := Q i - d i.castSucc • w
    let A := (G * Gᵀ).toEuclideanLin
    let m := ∑ i : Fin 4, d i.castSucc ^ 2
    ⟪w, A w⟫_ℝ = m ∧ A w - m • w = (∑ i : Fin 4, d i.castSucc • z i) ∧
      ∀ i : Fin 4, ‖z i‖ ^ 2 = 1 - d i.castSucc ^ 2 := by
  dsimp only
  let Q (i : Fin 5) : EuclideanSpace ℝ κ := WithLp.toLp 2 (fun l => G l (i, i))
  let A := (G * Gᵀ).toEuclideanLin
  let m := ∑ i : Fin 4, d i.castSucc ^ 2
  change ⟪w, A w⟫_ℝ = m ∧
    A w - m • w = (∑ i : Fin 4, d i.castSucc • (Q i.castSucc - d i.castSucc • w)) ∧
    ∀ i : Fin 4, ‖Q i.castSucc - d i.castSucc • w‖ ^ 2 = 1 - d i.castSucc ^ 2
  have hcoeff (ij : Fin 5 × Fin 5) :
      (Gᵀ *ᵥ w.ofLp) ij = if ij.1 = ij.2 then d ij.1 else 0 := by
    have he := congrFun (congrFun hD ij.1) ij.2
    change (∑ l, w l * G l (ij.1, ij.2)) = Matrix.diagonal d ij.1 ij.2 at he
    simpa only [Matrix.diagonal_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
      using he
  have hAw : A w = ∑ i : Fin 4, d i.castSucc • Q i.castSucc := by
    ext l
    change ((G * Gᵀ) *ᵥ w.ofLp) l = (∑ i : Fin 4, d i.castSucc • Q i.castSucc) l
    rw [← Matrix.mulVec_mulVec]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type]
    change (∑ i : Fin 5, ∑ j : Fin 5, G l (i, j) *
      ((Gᵀ *ᵥ w.ofLp) (i, j))) = (∑ i : Fin 4, d i.castSucc • Q i.castSucc) l
    simp only [hcoeff, mul_ite, mul_zero]
    rw [Fin.sum_univ_castSucc]
    have hlast : d 4 = 0 := hd
    simp [Q, hlast, mul_comm]
  have hpair (i : Fin 5) : ⟪w, Q i⟫_ℝ = d i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simpa only [Q, WithLp.ofLp_toLp, mulVec, dotProduct, Matrix.transpose_apply,
      Prod.fst, Prod.snd, eq_self, ite_true]
      using (hcoeff (i, i))
  have hnorm (i : Fin 5) : ‖Q i‖ ^ 2 = 1 := by
    classical
    let e : Fin 5 → ℝ := Pi.single i 1
    have he : G *ᵥ productVector e e = fun l => G l (i, i) := by
      ext l
      simp [e, mulVec, dotProduct, productVector, Fintype.sum_prod_type,
        Pi.single_apply, mul_ite, Finset.sum_ite_eq']
    have hn := flat_norm_lp G hflat e e
    rw [he] at hn
    simpa [Q, e, dotProduct, Pi.single_apply] using hn
  refine ⟨?_, ?_, ?_⟩
  · simp only [hAw, inner_sum, real_inner_smul_right, hpair, m, pow_two]
  · rw [hAw]
    simp only [smul_sub, smul_smul, ← Finset.sum_sub_distrib, m, Finset.sum_smul, pow_two]
  · intro i
    rw [norm_sub_sq_real, hnorm, real_inner_smul_right, real_inner_comm w (Q i.castSucc),
      hpair, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw]
    ring

open scoped InnerProductSpace in
/-- Compose the checked aligned residual with the checked two-eigenvector identity.
This is conditional on an already aligned singular direction in the eigenplane. -/
private theorem aligned_coupled_cell_deficit [DecidableEq κ]
    (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (u v : EuclideanSpace ℝ κ) (upper lower α β : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hAu : (G * Gᵀ).toEuclideanLin u = upper • u)
    (hAv : (G * Gᵀ).toEuclideanLin v = lower • v)
    (horder : lower ≤ upper)
    (hw : ‖α • u + β • v‖ = 1)
    (d : Fin 5 → ℝ) (hd : d (Fin.last 4) = 0)
    (hD : gramSlice G (α • u + β • v) = Matrix.diagonal d)
    (i : Fin 4) :
    let a := 1 - d i.castSucc ^ 2
    let δ := 4 - lower
    let Δ := ∑ j : Fin 4, (1 - d j.castSucc ^ 2)
    0 ≤ a ∧ a ≤ Δ ∧ Δ ≤ δ ∧
      a * (4 + (upper - lower) - a) ≤ (3 + (upper - lower)) * δ ∧
      (0 < upper → a ≤ (3 + (upper - lower)) * δ / upper) ∧
      a * (upper + lower - 4) ≤ δ * (upper - 1) ∧
      (0 < upper + lower - 4 → a ≤ δ * (upper - 1) / (upper + lower - 4)) := by
  let w := α • u + β • v
  let A := (G * Gᵀ).toEuclideanLin
  let D (j : Fin 4) := d j.castSucc
  let z (j : Fin 4) := WithLp.toLp 2 (fun l => G l (j.castSucc, j.castSucc)) - D j • w
  let m := ∑ j, D j ^ 2
  let Δ := ∑ j, (1 - D j ^ 2)
  obtain ⟨hm, hres, hz⟩ := aligned_singular_slice_residual G w hw hflat d hd hD
  change ⟪w, A w⟫_ℝ = m at hm
  change A w - m • w = ∑ j, D j • z j at hres
  change ∀ j, ‖z j‖ ^ 2 = 1 - D j ^ 2 at hz
  have hunit : α ^ 2 + β ^ 2 = 1 := by
    have he := congrArg (fun t : ℝ => t ^ 2) hw
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hu, hv, real_inner_smul_left,
      real_inner_smul_right, huv] at he
    linarith only [he]
  have hmix : m = α ^ 2 * upper + β ^ 2 * lower := by
    rw [← hm]
    have hvu : ⟪v, u⟫_ℝ = 0 := (real_inner_comm u v).trans huv
    have huu : ⟪u, u⟫_ℝ = 1 := by simp [hu]
    have hvv : ⟪v, v⟫_ℝ = 1 := by simp [hv]
    simp only [w, A, map_add, map_smul, hAu, hAv, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, huu, hvv, huv, hvu]
    ring
  have hlo : lower ≤ m := by
    nlinarith only [hmix, mul_nonneg (sq_nonneg α) (sub_nonneg.mpr horder),
      congrArg (fun x : ℝ => x * lower) hunit]
  have hhi : m ≤ upper := by
    nlinarith only [hmix, mul_nonneg (sq_nonneg β) (sub_nonneg.mpr horder),
      congrArg (fun x : ℝ => x * upper) hunit]
  have hmass : Δ = 4 - m := by
    simp [Δ, m, Finset.sum_sub_distrib]
  have hvres := rayleigh_residual_sq_of_two_eigenvectors A u v upper lower hu hv huv
    hAu hAv α β hunit
  change ‖A w - ⟪w, A w⟫_ℝ • w‖ ^ 2 =
    (upper - ⟪w, A w⟫_ℝ) * (⟪w, A w⟫_ℝ - lower) at hvres
  rw [hm, hres] at hvres
  have hΔ : Δ ≤ 4 - lower := by linarith only [hmass, hlo]
  have hgap : 0 ≤ (upper - lower) - (4 - lower) + Δ := by
    linarith only [hmass, hhi]
  have hbudget : ‖∑ j, D j • z j‖ ^ 2 ≤
      ((upper - lower) - (4 - lower) + Δ) * ((4 - lower) - Δ) := by
    rw [hvres, hmass]
    ring_nf
    rfl
  obtain ⟨ha0, _, hpoly, hratio, hstrong, hratio'⟩ :=
    coupled_deficit_four D z (4 - lower) (upper - lower)
      hz hΔ hgap hbudget i
  have hcell : 1 - D i ^ 2 ≤ Δ :=
    Finset.single_le_sum (f := fun j => 1 - D j ^ 2)
      (fun j _ => by rw [← hz]; positivity) (Finset.mem_univ i)
  dsimp only at ha0 hpoly hratio hstrong hratio' ⊢
  refine ⟨ha0, hcell, hΔ, hpoly, ?_, ?_, ?_⟩
  · intro hp
    have hden : 4 + (upper - lower) - (4 - lower) = upper := by ring
    rw [hden] at hratio
    exact hratio hp
  · have hden : 4 + (upper - lower) - 2 * (4 - lower) = upper + lower - 4 := by ring
    have hnum : 3 + (upper - lower) - (4 - lower) = upper - 1 := by ring
    rw [hden, hnum] at hstrong
    exact hstrong
  · intro hp
    have hden : 4 + (upper - lower) - 2 * (4 - lower) = upper + lower - 4 := by ring
    have hnum : 3 + (upper - lower) - (4 - lower) = upper - 1 := by ring
    rw [hden, hnum] at hratio'
    exact hratio' hp

open scoped InnerProductSpace in
private theorem flat_product_polarization
    (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let F := fun x y => WithLp.toLp 2 (G *ᵥ productVector x y)
    (∀ x y t, ⟪F x y, F x t⟫_ℝ = (x ⬝ᵥ x) * (y ⬝ᵥ t)) ∧
    (∀ x z y, ⟪F x y, F z y⟫_ℝ = (x ⬝ᵥ z) * (y ⬝ᵥ y)) ∧
    (∀ x z y t, ⟪F x y, F z t⟫_ℝ + ⟪F z y, F x t⟫_ℝ =
      2 * (x ⬝ᵥ z) * (y ⬝ᵥ t)) := by
  let F := fun x y => WithLp.toLp 2 (G *ᵥ productVector x y)
  have left (x z y : Fin 5 → ℝ) : F (x + z) y = F x y + F z y := by
    have hp : productVector (x + z) y = productVector x y + productVector z y := by
      funext ij
      exact add_mul (x ij.1) (z ij.1) (y ij.2)
    simp only [F, hp, Matrix.mulVec_add, WithLp.toLp_add]
  have right (x y t : Fin 5 → ℝ) : F x (y + t) = F x y + F x t := by
    have hp : productVector x (y + t) = productVector x y + productVector x t := by
      funext ij
      exact mul_add (x ij.1) (y ij.2) (t ij.2)
    simp only [F, hp, Matrix.mulVec_add, WithLp.toLp_add]
  have hn (x y : Fin 5 → ℝ) : ‖F x y‖ ^ 2 = (x ⬝ᵥ x) * (y ⬝ᵥ y) :=
    flat_norm_lp G hflat x y
  have firstRight (x y t : Fin 5 → ℝ) :
      ⟪F x y, F x t⟫_ℝ = (x ⬝ᵥ x) * (y ⬝ᵥ t) := by
    have h := hn x (y + t)
    rw [right, norm_add_sq_real, hn, hn, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm t y] at h
    nlinarith only [h]
  have firstLeft (x z y : Fin 5 → ℝ) :
      ⟪F x y, F z y⟫_ℝ = (x ⬝ᵥ z) * (y ⬝ᵥ y) := by
    have h := hn (x + z) y
    rw [left, norm_add_sq_real, hn, hn, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm z x] at h
    nlinarith only [h]
  change (∀ x y t, ⟪F x y, F x t⟫_ℝ = (x ⬝ᵥ x) * (y ⬝ᵥ t)) ∧
    (∀ x z y, ⟪F x y, F z y⟫_ℝ = (x ⬝ᵥ z) * (y ⬝ᵥ y)) ∧
    (∀ x z y t, ⟪F x y, F z t⟫_ℝ + ⟪F z y, F x t⟫_ℝ =
      2 * (x ⬝ᵥ z) * (y ⬝ᵥ t))
  refine ⟨firstRight, firstLeft, ?_⟩
  intro x z y t
  have h := firstRight (x + z) y t
  rw [left, left, inner_add_left, inner_add_right, inner_add_right,
    firstRight x y t, firstRight z y t, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm z x] at h
  nlinarith only [h]

open scoped InnerProductSpace in
private theorem flat_product_border_rectangle
    (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (x e : Fin 5 → ℝ) (hxe : x ⬝ᵥ e = 0) :
    let F := fun x y => WithLp.toLp 2 (G *ᵥ productVector x y)
    ⟪F x e, F e e⟫_ℝ = 0 ∧ ⟪F e x, F e e⟫_ℝ = 0 ∧
      ⟪F x e, F e x⟫_ℝ = -⟪F x x, F e e⟫_ℝ := by
  obtain ⟨right, left, cross⟩ := flat_product_polarization G hflat
  dsimp only at right left cross ⊢
  refine ⟨by rw [left, hxe, zero_mul], by rw [right, hxe, mul_zero], ?_⟩
  have h := cross x e x e
  simp only [hxe, mul_zero] at h
  rw [real_inner_comm
    (WithLp.toLp 2 (G *ᵥ productVector x e)) (WithLp.toLp 2 (G *ᵥ productVector e x))] at h
  linarith only [h]

/-- The squared pairing with the symmetric border, for any unit vector in
the first four coordinates. The diagonal lower bound is on that same slice. -/
private theorem symmetric_border_pairing_bound
    (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (w v : EuclideanSpace ℝ κ) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (d : Fin 5 → ℝ) (hD : gramSlice G w = diagonal d) (hd : d (Fin.last 4) = 0)
    (a : ℝ) (ha : a ≤ 1) (hmin : ∀ i : Fin 4, Real.sqrt (1 - a) ≤ d i.castSucc)
    (x : Fin 5 → ℝ) (hx : x ⬝ᵥ x = 1) (hxlast : x (Fin.last 4) = 0) :
    let e : Fin 5 → ℝ := Pi.single (Fin.last 4) 1
    let S := symmetricPart (gramSlice G v)
    2 * (x ⬝ᵥ (S *ᵥ e)) ^ 2 ≤ (1 + Real.sqrt a) * (1 - (e ⬝ᵥ (S *ᵥ e)) ^ 2) := by
  let e : Fin 5 → ℝ := Pi.single (Fin.last 4) 1
  let S := symmetricPart (gramSlice G v)
  let F := fun x y => WithLp.toLp 2 (G *ᵥ productVector x y)
  let H := F e e
  let Q := F x x
  let U := F x e
  let V := F e x
  let c := ⟪v,H⟫
  have he : e ⬝ᵥ e = 1 := by simp [e, dotProduct_single]
  have hxe : x ⬝ᵥ e = 0 := by
    change x ⬝ᵥ Pi.single (Fin.last 4) 1 = 0
    rw [dotProduct_single, hxlast, zero_mul]
  have hnH : ‖H‖ ^ 2 = 1 := by simpa only [F, he, mul_one] using flat_norm_lp G hflat e e
  have hnQ : ‖Q‖ ^ 2 = 1 := by simpa only [F, hx, mul_one] using flat_norm_lp G hflat x x
  have hnU : ‖U‖ ^ 2 = 1 := by simpa only [F, hx, he, mul_one] using flat_norm_lp G hflat x e
  have hnV : ‖V‖ ^ 2 = 1 := by simpa only [F, hx, he, mul_one] using flat_norm_lp G hflat e x
  have hH : ‖H‖ = 1 := by nlinarith only [hnH, norm_nonneg H]
  have hwH : ⟪w,H⟫ = 0 := by
    change ⟪w,F e e⟫ = 0
    rw [show ⟪w,F e e⟫ = e ⬝ᵥ (gramSlice G w *ᵥ e) from (slice_pairing G w e e).symm, hD]
    change e ⬝ᵥ (diagonal d *ᵥ Pi.single (Fin.last 4) 1) = 0
    rw [Matrix.diagonal_mulVec_single, dotProduct_single, hd, zero_mul, mul_zero]
  have hwQ : Real.sqrt (1 - a) ≤ ⟪w,Q⟫ := by
    have hsum : (∑ i : Fin 4, (x i.castSucc)^2) = 1 := by
      rw [dotProduct, Fin.sum_univ_castSucc, hxlast, zero_mul, add_zero] at hx
      simpa only [pow_two] using hx
    calc
      Real.sqrt (1 - a) = ∑ i : Fin 4, Real.sqrt (1 - a) * (x i.castSucc)^2 := by
        rw [← Finset.mul_sum, hsum, mul_one]
      _ ≤ ∑ i : Fin 4, d i.castSucc * (x i.castSucc)^2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
      _ = ⟪w,Q⟫ := by
        change _ = ⟪w,F x x⟫
        rw [show ⟪w,F x x⟫ = x ⬝ᵥ (gramSlice G w *ᵥ x) from (slice_pairing G w x x).symm, hD]
        rw [dotProduct, Fin.sum_univ_castSucc (n := 4)]
        simp only [Matrix.mulVec_diagonal, hxlast, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun i _ => by ring
  let pair : Fin 2 → EuclideanSpace ℝ κ := ![w,H]
  have hpair : Orthonormal ℝ pair := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [pair, hw]
    · simpa [pair] using hwH
    · simpa [pair, real_inner_comm] using hwH
    · simp [pair, hH]
  have hbessel := hpair.sum_inner_products_le (s := Finset.univ) Q
  simp only [Fin.sum_univ_two, pair, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, hnQ] at hbessel
  have hwQsq : 1 - a ≤ ⟪w,Q⟫ ^ 2 := by
    simpa only [Real.sq_sqrt (sub_nonneg.mpr ha)] using
      (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hwQ)).mpr hwQ
  have hQH : |⟪Q,H⟫| ≤ Real.sqrt a := by
    apply Real.abs_le_sqrt
    rw [real_inner_comm H Q]
    linarith only [hbessel, hwQsq]
  obtain ⟨hUH, hVH, hUV⟩ : ⟪U,H⟫ = 0 ∧ ⟪V,H⟫ = 0 ∧ ⟪U,V⟫ = -⟪Q,H⟫ :=
    flat_product_border_rectangle G hflat x e hxe
  have hsum : ‖U + V‖ ^ 2 ≤ 2 * (1 + Real.sqrt a) := by
    rw [norm_add_sq_real, hnU, hnV, hUV]
    linarith only [(abs_le.mp hQH).1]
  have hperp : ⟪H,U + V⟫ = 0 := by
    rw [real_inner_comm, inner_add_left, hUH, hVH, zero_add]
  have hproj : ⟪v,U + V⟫ = ⟪v - c • H,U + V⟫ := by
    rw [inner_sub_left, real_inner_smul_left, hperp, mul_zero, sub_zero]
  have hnproj : ‖v - c • H‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_sub_sq_real, hv, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hH,
      mul_one, sq_abs]
    change 1 ^ 2 - 2 * (c * c) + c ^ 2 = _
    ring
  have hcs := abs_real_inner_le_norm (v - c • H) (U + V)
  have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hcs
  rw [sq_abs, mul_pow, hnproj, ← hproj] at hsq
  have hnonneg : 0 ≤ 1 - c ^ 2 := by rw [← hnproj]; positivity
  have htwice : ⟪v,U + V⟫ = 2 * (x ⬝ᵥ (S *ᵥ e)) := by
    change ⟪v,F x e + F e x⟫ = _
    rw [inner_add_right, ← slice_pairing G v x e, ← slice_pairing G v e x]
    simp only [S, symmetricPart, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_transpose_mulVec]
    ring
  have hc : e ⬝ᵥ (S *ᵥ e) = c := by
    exact (quadratic_symmetricPart _ e).trans (slice_pairing G v e e)
  change 2 * (x ⬝ᵥ (S *ᵥ e)) ^ 2 ≤ (1 + Real.sqrt a) * (1 - (e ⬝ᵥ (S *ᵥ e)) ^ 2)
  rw [hc]
  rw [htwice] at hsq
  nlinarith only [hsq.trans (mul_le_mul_of_nonneg_left hsum hnonneg)]

/-- The last column of the aligned symmetric slice obeys the weighted border
bound. The sum is the squared Euclidean norm of the four off-diagonal entries. -/
private theorem symmetric_border_bound
    (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (w v : EuclideanSpace ℝ κ) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (d : Fin 5 → ℝ) (hD : gramSlice G w = diagonal d) (hd : d (Fin.last 4) = 0)
    (a : ℝ) (ha : a ≤ 1) (hmin : ∀ i : Fin 4, Real.sqrt (1 - a) ≤ d i.castSucc) :
    let S := symmetricPart (gramSlice G v)
    let bSq := ∑ i : Fin 4, S i.castSucc (Fin.last 4) ^ 2
    let c := S (Fin.last 4) (Fin.last 4)
    2 * bSq ≤ (1 + Real.sqrt a) * (1 - c ^ 2) ∧ 2 * bSq + c ^ 2 ≤ 1 + Real.sqrt a := by
  let S := symmetricPart (gramSlice G v)
  let e : Fin 5 → ℝ := Pi.single (Fin.last 4) 1
  let bSq := ∑ i : Fin 4, S i.castSucc (Fin.last 4) ^ 2
  let c := S (Fin.last 4) (Fin.last 4)
  have hcol : S *ᵥ e = S.col (Fin.last 4) := Matrix.mulVec_single_one _ _
  have hc : e ⬝ᵥ (S *ᵥ e) = c := by
    rw [hcol, dotProduct_comm e]
    change S.col (Fin.last 4) ⬝ᵥ Pi.single (Fin.last 4) 1 = c
    rw [dotProduct_single, mul_one]
    rfl
  have hcSq : c ^ 2 ≤ 1 := by
    rw [← hc, quadratic_symmetricPart]
    have h := squared_slice_pairing G hflat v hv e e
    simpa [e, dotProduct_single] using h
  have hb : 0 ≤ bSq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hweighted : 2 * bSq ≤ (1 + Real.sqrt a) * (1 - c ^ 2) := by
    by_cases hz : bSq = 0
    · rw [hz, mul_zero]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hcSq)
    · let b := Real.sqrt bSq
      have hbPos : 0 < b := Real.sqrt_pos.2 (lt_of_le_of_ne hb (Ne.symm hz))
      have hbSq : b ^ 2 = bSq := Real.sq_sqrt hb
      let x : Fin 5 → ℝ := Fin.snoc (fun i => S i.castSucc (Fin.last 4) / b) 0
      have hxlast : x (Fin.last 4) = 0 := Fin.snoc_last _ _
      have hx : x ⬝ᵥ x = 1 := by
        rw [dotProduct, Fin.sum_univ_castSucc, hxlast, zero_mul, add_zero]
        simp only [x, Fin.snoc_castSucc, ← pow_two, div_pow, ← Finset.sum_div]
        change bSq / b ^ 2 = 1
        rw [hbSq, div_self hz]
      have hxe : x ⬝ᵥ (S *ᵥ e) = b := by
        rw [hcol, dotProduct, Fin.sum_univ_castSucc]
        simp only [x, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero, Matrix.col, Matrix.transpose_apply,
          div_mul_eq_mul_div, ← pow_two, ← Finset.sum_div]
        change bSq / b = b
        rw [← hbSq, pow_two, mul_div_cancel_right₀ _ hbPos.ne']
      have h := symmetric_border_pairing_bound G hflat w v hw hv d hD hd a ha hmin x hx hxlast
      change 2 * (x ⬝ᵥ (S *ᵥ e)) ^ 2 ≤ (1 + Real.sqrt a) * (1 - (e ⬝ᵥ (S *ᵥ e)) ^ 2) at h
      rwa [hxe, hbSq, hc] at h
  refine ⟨hweighted, ?_⟩
  nlinarith only [hweighted, mul_nonneg (Real.sqrt_nonneg a) (sq_nonneg c)]

/-- Extending a vector by a zero last coordinate preserves its quadratic form
under the corresponding four-coordinate compression. -/
private theorem quadratic_castSucc_submatrix (M : Matrix (Fin 5) (Fin 5) ℝ) (u : Fin 4 → ℝ) :
    let x : Fin 5 → ℝ := Fin.snoc u 0
    x ⬝ᵥ (M *ᵥ x) = u ⬝ᵥ (M.submatrix Fin.castSucc Fin.castSucc *ᵥ u) := by
  dsimp only [dotProduct]
  rw [Fin.sum_univ_castSucc (n := 4)]
  simp only [Fin.snoc_last, zero_mul, add_zero, Fin.snoc_castSucc]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc (n := 4)]
  simp only [Fin.snoc_last, mul_zero, add_zero, Fin.snoc_castSucc]
  rfl

private theorem symmetric_compression_energy_bound
    (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (w : Fin 2 → EuclideanSpace ℝ κ) (hw : Orthonormal ℝ w)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (d : Fin 5 → ℝ) (hD : gramSlice G (w 0) = diagonal d) :
    let S := symmetricPart (gramSlice G (w 1))
    (∑ i : Fin 4, ∑ j : Fin 4, S i.castSucc j.castSucc ^ 2) ≤
      2 * ∑ i : Fin 4, (1 - d i.castSucc) := by
  let B := gramSlice G (w 1)
  let S := symmetricPart B
  let T := S.submatrix Fin.castSucc Fin.castSucc
  let hT : T.IsHermitian := (symmetricPart_hermitian B).submatrix Fin.castSucc
  let P := hT.eigenvectorBasis
  let u (i : Fin 4) := (P i).ofLp
  let x (i : Fin 4) : Fin 5 → ℝ := Fin.snoc (u i) 0
  let d₄ : Fin 4 → ℝ := d ∘ Fin.castSucc
  let A (i : Fin 4) := u i ⬝ᵥ (diagonal d₄ *ᵥ u i)
  have hdiag : (diagonal d).submatrix Fin.castSucc Fin.castSucc = diagonal d₄ := by
    ext i j
    simp [d₄, Matrix.diagonal_apply, Fin.castSucc_inj]
  have hx (i : Fin 4) : x i ⬝ᵥ x i = 1 := by
    rw [dotProduct, Fin.sum_univ_castSucc (n := 4)]
    have h := real_inner_self_eq_norm_sq (P i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, P.orthonormal.1 i, one_pow] at h
    simpa only [x, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero, dotProduct] using h
  have hval (i : Fin 4) : x i ⬝ᵥ (B *ᵥ x i) = hT.eigenvalues i := by
    rw [← quadratic_symmetricPart, quadratic_castSucc_submatrix]
    symm
    simpa only [star_trivial, RCLike.re_to_real] using hT.eigenvalues_eq i
  have hi (i : Fin 4) : hT.eigenvalues i ^ 2 ≤ 2 * (1 - A i) := by
    have h := bessel_slice G w hw hflat (x i) (hx i)
    rw [hD, show gramSlice G (w 1) = B from rfl, hval, quadratic_castSucc_submatrix, hdiag] at h
    change A i ^ 2 + hT.eigenvalues i ^ 2 ≤ 1 at h
    nlinarith only [h, sq_nonneg (1 - A i)]
  have htrace : (∑ i : Fin 4, ∑ j : Fin 4, T i j ^ 2) = (T ^ 2).trace := by
    rw [pow_two]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pow_two]
    congr 1
    funext i
    apply Finset.sum_congr rfl
    intro j _
    rw [show T i j = T j i by simpa only [star_trivial] using hT.apply j i]
  change (∑ i : Fin 4, ∑ j : Fin 4, T i j ^ 2) ≤ _
  rw [htrace, D5.S3.QuantumBounds.SpectralTracePrefix.trace_sq_eq_sum_eigenvalue_sq hT]
  calc
    _ ≤ ∑ i : Fin 4, 2 * (1 - A i) := Finset.sum_le_sum fun i _ => hi i
    _ = 2 * ∑ i : Fin 4, (1 - d i.castSucc) := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_sub_distrib]
      rw [show (∑ i, A i) = ∑ i, d₄ i from diag_on_basis d₄ P]
      rfl

private theorem aligned_fifth_border (H : Matrix κ (Fin 5 × Fin 5) ℝ)
    (w y : EuclideanSpace ℝ κ) (d : Fin 5 → ℝ) (i : Fin 4)
    (hflat : ∀ x y, (H *ᵥ productVector x y) ⬝ᵥ (H *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hw : ‖w‖ = 1) (hy : ‖y‖ = 1) (hwy : ⟪w, y⟫ = 0)
    (hD : gramSlice H w = diagonal d) (hd : d (Fin.last 4) = 0)
    (hnonneg : ∀ j, 0 ≤ d j)
    (hmax : ∀ j : Fin 4, 1 - d j.castSucc ^ 2 ≤ 1 - d i.castSucc ^ 2) :
    energy (symmetricPart (gramSlice H y)) ≤
      1 + Real.sqrt (1 - d i.castSucc ^ 2) +
        2 * (∑ j : Fin 4, (1 - d j.castSucc ^ 2)) /
          (1 + Real.sqrt (1 - (1 - d i.castSucc ^ 2))) := by
  let pair : Fin 2 → EuclideanSpace ℝ κ := ![w, y]
  have hpair : Orthonormal ℝ pair := by
    rw [orthonormal_iff_ite]
    intro j k
    fin_cases j <;> fin_cases k
    · simp [pair, hw]
    · simpa [pair] using hwy
    · simpa [pair, real_inner_comm] using hwy
    · simp [pair, hy]
  let a := 1 - d i.castSucc ^ 2
  let Δ := ∑ j : Fin 4, (1 - d j.castSucc ^ 2)
  have ha : a ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hmin (j : Fin 4) : Real.sqrt (1 - a) ≤ d j.castSucc := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (hnonneg _)).mp
    rw [Real.sq_sqrt (sub_nonneg.mpr ha)]
    linarith only [hmax j]
  have hd1 (j : Fin 4) : d j.castSucc ≤ 1 := by
    have h := squared_slice_pairing H hflat w hw
      (Pi.single j.castSucc 1) (Pi.single j.castSucc 1)
    simpa [hD, abs_of_nonneg (hnonneg j.castSucc)] using h
  have hden : 0 < 1 + Real.sqrt (1 - a) := by positivity
  have hdeficit : (∑ j : Fin 4, (1 - d j.castSucc)) ≤ Δ / (1 + Real.sqrt (1 - a)) := by
    apply (le_div_iff₀ hden).mpr
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => calc
      (1 - d j.castSucc) * (1 + Real.sqrt (1 - a)) ≤
          (1 - d j.castSucc) * (1 + d j.castSucc) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (hmin j) 1) (sub_nonneg.mpr (hd1 j))
      _ = 1 - d j.castSucc ^ 2 := by ring
  let S := symmetricPart (gramSlice H y)
  let bSq := ∑ j : Fin 4, S j.castSucc (Fin.last 4) ^ 2
  let c := S (Fin.last 4) (Fin.last 4)
  have hborder : 2 * bSq + c ^ 2 ≤ 1 + Real.sqrt a :=
    (symmetric_border_bound H hflat w y hw hy d hD hd a ha hmin).2
  have hcomp : (∑ j : Fin 4, ∑ k : Fin 4, S j.castSucc k.castSucc ^ 2) ≤
      2 * ∑ j : Fin 4, (1 - d j.castSucc) :=
    symmetric_compression_energy_bound H pair hpair hflat d (show gramSlice H (pair 0) = _ from hD)
  have hsplit : energy S = (∑ j : Fin 4, ∑ k : Fin 4, S j.castSucc k.castSucc ^ 2) +
      (2 * bSq + c ^ 2) := by
    unfold energy
    rw [Fin.sum_univ_castSucc (n := 4)]
    conv_lhs =>
      congr
      · arg 2
        ext j
        rw [Fin.sum_univ_castSucc (n := 4)]
      · rw [Fin.sum_univ_castSucc (n := 4)]
    have hs (j : Fin 4) : S (Fin.last 4) j.castSucc = S j.castSucc (Fin.last 4) := by
      simpa only [star_trivial] using (symmetricPart_hermitian (gramSlice H y)).apply _ _
    simp only [Finset.sum_add_distrib, hs]
    change _ + bSq + (bSq + c ^ 2) = _
    ring
  change energy S ≤ 1 + Real.sqrt a + 2 * Δ / (1 + Real.sqrt (1 - a))
  rw [hsplit, mul_div_assoc]
  linarith only [hcomp, hborder, hdeficit]

/-- The largest cell deficit and the total deficit from the same aligned
singular slice give both the coupled bound and the fifth eigenvalue bound. -/
theorem exists_fifth_eigenvalue_cell_deficits [DecidableEq κ]
    (G : Matrix κ (Fin 5 × Fin 5) ℝ) (hC : (G * Gᵀ).IsHermitian)
    (hk : 5 ≤ Fintype.card κ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let l₁ := hC.eigenvalues₀ ⟨0, by omega⟩
    let l₂ := hC.eigenvalues₀ ⟨1, by omega⟩
    let l₅ := hC.eigenvalues₀ ⟨4, by omega⟩
    ∃ a D : ℝ, 0 ≤ a ∧ a ≤ D ∧ D ≤ 4 - l₂ ∧
      l₁ * a ≤ (3 + l₁ - l₂) * (4 - l₂) ∧
      l₅ ≤ 3 + Real.sqrt a + 2 * D / (1 + Real.sqrt (1 - a)) := by
  dsimp only
  obtain ⟨H, u, v, y, α, β, d, hHflat, hu, hv, huv, hHu, hHv, hw, hy, hwy,
    hD, hnonneg, hd, hRayleigh⟩ := exists_aligned_fifth_border_data G hC hk hflat
  let deficit (i : Fin 4) := 1 - d i.castSucc ^ 2
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ deficit Finset.univ_nonempty
  have horder : hC.eigenvalues₀ ⟨1, by omega⟩ ≤ hC.eigenvalues₀ ⟨0, by omega⟩ :=
    hC.eigenvalues₀_antitone (by change 0 ≤ 1; decide)
  obtain ⟨ha, haΔ, hΔ, hpoly, _, _, _⟩ := aligned_coupled_cell_deficit H hHflat u v
    _ _ α β hu hv huv hHu hHv horder hw d hd hD i
  refine ⟨deficit i, ∑ j : Fin 4, deficit j, ha, haΔ, hΔ, ?_, ?_⟩
  · have hmul := mul_nonneg ha (sub_nonneg.mpr (haΔ.trans hΔ))
    nlinarith only [hpoly, hmul]
  · have hS := aligned_fifth_border H (α • u + β • v) y d i hHflat hw hy hwy hD hd hnonneg
      (fun j => hi j (Finset.mem_univ j))
    change hC.eigenvalues₀ ⟨4, by omega⟩ ≤ _ at hRayleigh
    linarith only [hRayleigh, hS]

end

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthBorder

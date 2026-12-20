/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFivePrefixBound
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFivePrefixBound
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Upper bounds for the leading spectral sum of real five-by-five product-bounded Grams. -/

import D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
import D5.S3.QuadraticForms.QuadraticPsdCompletion
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix WithLp
open scoped BigOperators MatrixOrder RealInnerProductSpace
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
  (orderedEigenvector ordered_eigenvector_orthonormal ordered_eigenvector_mulVec)
open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal
  (energy symmetricPart symmetricPart_hermitian quadratic_symmetricPart gramSlice slice_pairing
    energy_eq_trace exists_unit_skew_energy_le_two)

open Finset
open D5.S3.QuadraticForms.QuadraticPsdCompletion (fin_five_diagonal_completion_with_factor)

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFivePrefixBound

variable {n : Type*}

section
variable [Fintype n] [DecidableEq n]

private theorem exists_doublyStochastic_ge (A : Matrix n n ℝ)
    (hA : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, ∑ j, A i j ≤ 1) (hc : ∀ j, ∑ i, A i j ≤ 1) :
    ∃ M ∈ doublyStochastic ℝ n, ∀ i j, A i j ≤ M i j := by
  let r (i : n) := 1 - ∑ j, A i j
  let c (j : n) := 1 - ∑ i, A i j
  let s := ∑ i, r i
  have hrc : (∑ j, c j) = s := by simp [s, r, c, sum_sub_distrib, sum_comm (f := A)]
  have hrn (i : n) : 0 ≤ r i := sub_nonneg.mpr (hr i)
  have hcn (j : n) : 0 ≤ c j := sub_nonneg.mpr (hc j)
  by_cases hs : s = 0
  · have hrz : ∀ i, r i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (fun i _ => hrn i)).mp hs i (mem_univ i)
    have hcz : ∀ j, c j = 0 := fun j =>
      (sum_eq_zero_iff_of_nonneg (fun j _ => hcn j)).mp (hrc.trans hs) j (mem_univ j)
    refine ⟨A, mem_doublyStochastic_iff_sum.mpr ⟨hA, ?_, ?_⟩, fun _ _ => le_rfl⟩
    · intro i
      exact (sub_eq_zero.mp (hrz i)).symm
    · intro j
      exact (sub_eq_zero.mp (hcz j)).symm
  · have hs0 : 0 ≤ s := sum_nonneg fun i _ => hrn i
    let M : Matrix n n ℝ := fun i j => A i j + r i * c j / s
    have hM (i j : n) : A i j ≤ M i j :=
      le_add_of_nonneg_right (div_nonneg (mul_nonneg (hrn i) (hcn j)) hs0)
    refine ⟨M, mem_doublyStochastic_iff_sum.mpr ⟨fun i j => (hA i j).trans (hM i j), ?_, ?_⟩, hM⟩
    · intro i
      simp only [M, sum_add_distrib, ← sum_div, ← mul_sum, hrc, mul_div_cancel_right₀ _ hs]
      dsimp [r]
      ring
    · intro j
      simp only [M, sum_add_distrib, ← sum_div, ← sum_mul]
      change (∑ i, A i j) + s * c j / s = 1
      rw [mul_comm, mul_div_cancel_right₀ _ hs]
      dsimp [c]
      ring

private theorem sum_pairWeight_le_of_perm (M W : Matrix n n ℝ)
    (hM : M ∈ doublyStochastic ℝ n) (K : ℝ)
    (hperm : ∀ σ : Equiv.Perm n, ∑ i, W i (σ i) ≤ K) :
    (∑ i, ∑ j, W i j * M i j) ≤ K := by
  obtain ⟨w, hw, hw1, hsum⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  calc
    (∑ i, ∑ j, W i j * M i j) = ∑ σ : Equiv.Perm n, w σ * ∑ i, W i (σ i) := by
      rw [← hsum]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
      conv_lhs => enter [2, i]; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      apply sum_congr rfl
      intro i _
      calc
        (∑ j, W i j * (w σ * σ.permMatrix ℝ i j)) =
            w σ * ∑ j, W i j * σ.permMatrix ℝ i j := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j _
          ring
        _ = _ := by
          simp [Equiv.Perm.permMatrix]
    _ ≤ ∑ σ, w σ * K := sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hperm σ) (hw σ)
    _ = K := by rw [← sum_mul, hw1, one_mul]

end

private noncomputable def deficit (p : n → ℝ) (i : n) : ℝ := 1 - p i ^ 2

private noncomputable def correction (p : n → ℝ) (i j : n) : ℝ :=
  let a := p i * p j
  let c := Real.sqrt (deficit p i * deficit p j)
  (c - a) * (1 - (c + a)) / 2

private theorem correction_diag (p : n → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (i : n) :
    correction p i i = 0 := by
  have hd : 0 ≤ deficit p i := by
    unfold deficit
    nlinarith only [mul_nonneg (h0 i) (sub_nonneg.mpr (h1 i)), h1 i]
  unfold correction
  dsimp only
  rw [← pow_two (deficit p i), Real.sqrt_sq hd]
  change (1 - p i ^ 2 - p i * p i) * (1 - (1 - p i ^ 2 + p i * p i)) / 2 = 0
  ring

private theorem correction_estimates (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    let a := u * v
    let c := Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))
    let z := 1 - u ^ 2 - v ^ 2
    (z ≤ 0 → (c - a) * (1 - (c + a)) / 2 ≤ 0) ∧
    (0 < z → (c - a) * (1 - (c + a)) / 2 ≤ (Real.sqrt z - z) / 2) := by
  dsimp
  let a := u * v
  let c := Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))
  let z := 1 - u ^ 2 - v ^ 2
  change (z ≤ 0 → (c - a) * (1 - (c + a)) / 2 ≤ 0) ∧
    (0 < z → (c - a) * (1 - (c + a)) / 2 ≤ (Real.sqrt z - z) / 2)
  have hu : 0 ≤ 1 - u ^ 2 := by nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1)]
  have hv : 0 ≤ 1 - v ^ 2 := by nlinarith [mul_nonneg hv0 (sub_nonneg.mpr hv1)]
  have ha : 0 ≤ a := mul_nonneg hu0 hv0
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcc : c ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) := Real.sq_sqrt (mul_nonneg hu hv)
  have hca : c ^ 2 - a ^ 2 = z := by rw [hcc]; dsimp [a, z]; ring
  have hsum : c + a ≤ 1 := by
    have hn : 0 ≤ 1 - a := sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hu1 hv0).trans (by simpa using hv1))
    have hsq : c ^ 2 ≤ (1 - a) ^ 2 := by rw [hcc]; dsimp [a]; nlinarith only [sq_nonneg (u-v)]
    linarith only [(sq_le_sq₀ hc hn).mp hsq]
  constructor
  · intro hz
    have hle : c ≤ a := (sq_le_sq₀ hc ha).mp (by linarith only [hca, hz])
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr hsum)) (by norm_num)
  · intro hz
    have haz : c - a ≤ Real.sqrt z := by
      have hle : a ≤ c := (sq_le_sq₀ ha hc).mp (by linarith only [hca, hz])
      apply (sq_le_sq₀ (sub_nonneg.mpr hle) (Real.sqrt_nonneg z)).mp
      rw [Real.sq_sqrt hz.le]
      nlinarith only [hca, mul_nonneg ha (sub_nonneg.mpr hle)]
    nlinarith only [hca, haz]

private theorem correction_le_zero (p : n → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    {i j : n} (h : deficit p i + deficit p j ≤ 1) : correction p i j ≤ 0 :=
  (correction_estimates (p i) (p j) (h0 i) (h1 i) (h0 j) (h1 j)).1
    (by dsimp [deficit] at h; linarith only [h])

private theorem correction_le_of_edge (p : n → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    {i j : n} {x : ℝ} (hx : x ≤ 1 / 5) (hz : 1 < deficit p i + deficit p j)
    (hzx : deficit p i + deficit p j - 1 ≤ x) :
    correction p i j ≤ (Real.sqrt x - x) / 2 := by
  let z := 1 - p i ^ 2 - p j ^ 2
  have hz0 : 0 < z := by dsimp [deficit] at hz; dsimp [z]; linarith only [hz]
  have hxz : z ≤ x := by dsimp [deficit] at hzx; dsimp [z]; linarith only [hzx]
  have hzroot := Real.sqrt_le_sqrt hxz
  have hxroot : Real.sqrt x ≤ 1 / 2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg x) (by norm_num)).mp
    rw [Real.sq_sqrt (hz0.le.trans hxz)]
    linarith only [hx]
  have hmono : (Real.sqrt z - z) / 2 ≤ (Real.sqrt x - x) / 2 := by
    have hfactor := mul_nonneg (sub_nonneg.mpr hzroot)
      (show 0 ≤ 1 - Real.sqrt x - Real.sqrt z by linarith only [hxroot, hzroot])
    nlinarith only [Real.sq_sqrt hz0.le, Real.sq_sqrt (hz0.le.trans hxz), hfactor]
  exact ((correction_estimates (p i) (p j) (h0 i) (h1 i) (h0 j) (h1 j)).2 hz0).trans hmono

private theorem correction_sum_le (p : Fin 5 → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (M : Matrix (Fin 5) (Fin 5) ℝ) (hM : M ∈ doublyStochastic ℝ (Fin 5)) :
    let δ := ∑ i, deficit p i
    (δ ≤ 1 → ∑ i, ∑ j, correction p i j * M i j ≤ 0) ∧
    (1 ≤ δ → δ ≤ 6 / 5 →
      ∑ i, ∑ j, correction p i j * M i j ≤ Real.sqrt (δ - 1) - (δ - 1)) := by
  classical
  dsimp only
  let d := deficit p
  let δ := ∑ i, d i
  change (δ ≤ 1 → _) ∧ (1 ≤ δ → δ ≤ 6 / 5 → _)
  have hd (i : Fin 5) : 0 ≤ d i := by
    change 0 ≤ 1 - p i ^ 2
    nlinarith only [h1 i, mul_nonneg (h0 i) (sub_nonneg.mpr (h1 i))]
  have hpair (i j : Fin 5) (hij : i ≠ j) : d i + d j ≤ δ := by
    have h := sum_le_sum_of_subset_of_nonneg
      (show ({i,j} : Finset (Fin 5)) ⊆ univ from subset_univ _)
      (fun k _ _ => hd k)
    simpa [sum_insert, hij] using h
  have htriple (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      d i + d j + d k ≤ δ := by
    have h := sum_le_sum_of_subset_of_nonneg
      (show ({i,j,k} : Finset (Fin 5)) ⊆ univ from subset_univ _)
      (fun l _ _ => hd l)
    simpa [sum_insert, hij, hik, hjk, add_assoc] using h
  constructor
  · intro hδ
    apply sum_pairWeight_le_of_perm M _ hM
    intro σ
    apply sum_nonpos
    intro i _
    by_cases hi : i = σ i
    · rw [← hi, correction_diag p h0 h1]
    · exact correction_le_zero p h0 h1 ((hpair i (σ i) hi).trans hδ)
  · intro hδ1 hδ2
    let x := δ - 1
    let c := (Real.sqrt x - x) / 2
    have hx0 : 0 ≤ x := sub_nonneg.mpr hδ1
    have hx1 : x ≤ 1 / 5 := by dsimp [x]; linarith only [hδ2]
    have hc : 0 ≤ c := by
      have hxroot : x ≤ Real.sqrt x := by
        apply (sq_le_sq₀ hx0 (Real.sqrt_nonneg x)).mp
        rw [Real.sq_sqrt hx0]
        nlinarith only [mul_nonneg hx0 (show 0 ≤ 1 - x by linarith only [hx1])]
      dsimp [c]
      linarith only [hxroot]
    obtain ⟨k, -, hk⟩ := exists_max_image univ d (show (univ : Finset (Fin 5)).Nonempty from ⟨0, mem_univ _⟩)
    have hstar (i j : Fin 5) (hij : i ≠ j) (hedge : 1 < d i + d j) : i = k ∨ j = k := by
      by_contra! hn
      have hi := hk i (mem_univ i)
      have hj := hk j (mem_univ j)
      linarith only [hedge, hi, hj, htriple i j k hij hn.1 hn.2, hδ2]
    change _ ≤ Real.sqrt x - x
    apply sum_pairWeight_le_of_perm M _ hM
    intro σ
    have hpoint (i : Fin 5) :
        correction p i (σ i) ≤ (if i = k then c else 0) + (if σ i = k then c else 0) := by
      have hnonneg (j : Fin 5) : 0 ≤ if j = k then c else 0 := by split <;> simp [hc]
      by_cases hi : i = σ i
      · rw [← hi, correction_diag p h0 h1]
        exact add_nonneg (hnonneg i) (hnonneg i)
      by_cases hedge : 1 < d i + d (σ i)
      · refine (correction_le_of_edge p h0 h1 hx1 hedge
          (sub_le_sub_right (hpair i (σ i) hi) 1)).trans ?_
        rcases hstar i (σ i) hi hedge with h | h
        · rw [ite_eq_left h]
          exact le_add_of_nonneg_right (hnonneg (σ i))
        · rw [ite_eq_left h]
          exact le_add_of_nonneg_left (hnonneg i)
      · exact (correction_le_zero p h0 h1 (le_of_not_gt hedge)).trans
          (add_nonneg (hnonneg i) (hnonneg (σ i)))
    calc
      (∑ i, correction p i (σ i)) ≤
          ∑ i, ((if i = k then c else 0) + (if σ i = k then c else 0)) :=
        sum_le_sum fun i _ => hpoint i
      _ = Real.sqrt x - x := by
        rw [sum_add_distrib, Equiv.sum_comp σ (fun j => if j = k then c else 0)]
        simp [c]



private abbrev M5 := Matrix (Fin 5) (Fin 5) ℝ
private abbrev Pencil := (Fin 4 → ℝ) →ₗ[ℝ] M5

private def pairContraction (P W : M5) : Prop :=
  ∀ (a b : ℝ) (x y : Fin 5 → ℝ),
    (x ⬝ᵥ ((a • P + b • W) *ᵥ y)) ^ 2 ≤
      (a ^ 2 + b ^ 2) * ((x ⬝ᵥ x) * (y ⬝ᵥ y))

private def quadraticPSD (X H Y : M5) : Prop :=
  ∀ t : ℝ, (X + (2 * t) • H + t ^ 2 • Y).PosSemidef

private theorem quadraticPSD_of_pair {P W : M5} (hP : P.IsHermitian)
    (hpair : pairContraction P W) :
    quadraticPSD (1 - P) (symmetricPart W) (1 + P) := by
  intro t
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have hPt : Pᵀ = P := hP.eq
    have hHt : (symmetricPart W)ᵀ = symmetricPart W := (symmetricPart_hermitian W).eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, hPt, hHt]
  · intro x
    rw [star_trivial]
    have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have hb : 0 ≤ (1 + t ^ 2) * (x ⬝ᵥ x) := mul_nonneg (by positivity) hx
    have hp := hpair (1 - t ^ 2) (-2 * t) x x
    have hscalar : (1 - t ^ 2) ^ 2 + (-2 * t) ^ 2 = (1 + t ^ 2) ^ 2 := by ring
    rw [hscalar, ← pow_two (x ⬝ᵥ x), ← mul_pow] at hp
    rw [← sq_abs (x ⬝ᵥ ((1 - t ^ 2) • P + (-2 * t) • W) *ᵥ x)] at hp
    have hupper := (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) hb).mp hp)
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      quadratic_symmetricPart] at hupper ⊢
    linarith only [hupper]

private theorem exists_unit_completion_input (p : Fin 5 → ℝ) (V : Pencil)
    (hpair : ∀ x : Fin 4 → ℝ, x ⬝ᵥ x = 1 → pairContraction (Matrix.diagonal p) (V x)) :
    ∃ x : Fin 4 → ℝ, x ⬝ᵥ x = 1 ∧
      quadraticPSD (1 - Matrix.diagonal p) (symmetricPart (V x)) (1 + Matrix.diagonal p) ∧
      energy (V x) ≤ 2 + energy (symmetricPart (V x)) := by
  obtain ⟨x, hx, henergy⟩ := exists_unit_skew_energy_le_two V
  have hc := hpair x hx
  refine ⟨x, hx, quadraticPSD_of_pair (Matrix.isHermitian_diagonal p) hc, henergy ?_⟩
  intro u v
  simpa using hc 0 1 u v

private noncomputable def crossScale (p : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
  Real.sqrt ((1 - p i) * (1 + p j))

private noncomputable def completionWeight (p : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
  (crossScale p i j + crossScale p j i) * crossScale p i j / 2

private theorem weighted_energy (p : Fin 5 → ℝ) (H L : M5)
    (hentry : ∀ i j, H i j =
      (crossScale p i j * L i j + crossScale p j i * L j i) / 2) :
    energy H ≤ ∑ i, ∑ j, completionWeight p i j * (L i j) ^ 2 := by
  let f (i j : Fin 5) := completionWeight p i j * (L i j) ^ 2
  have hswap : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  calc
    energy H ≤ ∑ i, ∑ j, (f i j + f j i) / 2 := by
      unfold energy
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [hentry]
      let a := crossScale p i j
      let b := crossScale p j i
      change ((a * L i j + b * L j i) / 2) ^ 2 ≤
        ((a + b) * a / 2 * (L i j) ^ 2 + (b + a) * b / 2 * (L j i) ^ 2) / 2
      have hab : 0 ≤ a * b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hs := mul_nonneg hab (sq_nonneg (L i j - L j i))
      nlinarith only [hs]
    _ = ∑ i, ∑ j, f i j := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, hswap]
      ring

private theorem completionWeight_eq (p : Fin 5 → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ i, p i ≤ 1) (i j : Fin 5) :
    completionWeight p i j =
      (deficit p i + deficit p j + p j - p i) / 2 + correction p i j := by
  let u := p i
  let v := p j
  let a := crossScale p i j
  let b := crossScale p j i
  let c := Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))
  have haa : a ^ 2 = (1 - u) * (1 + v) := Real.sq_sqrt
    (mul_nonneg (sub_nonneg.mpr (h1 i)) (by linarith only [h0 j]))
  have hbb : b ^ 2 = (1 - v) * (1 + u) := Real.sq_sqrt
    (mul_nonneg (sub_nonneg.mpr (h1 j)) (by linarith only [h0 i]))
  have hcc : c ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) := Real.sq_sqrt
    (mul_nonneg (by nlinarith only [h1 i, mul_nonneg (h0 i) (sub_nonneg.mpr (h1 i))])
      (by nlinarith only [h1 j, mul_nonneg (h0 j) (sub_nonneg.mpr (h1 j))]))
  have hab : a * b = c := (sq_eq_sq₀
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp (by
    change (a * b) ^ 2 = c ^ 2
    rw [mul_pow, haa, hbb, hcc]
    ring)
  change (a+b)*a/2 = (1-u^2 + (1-v^2) + v-u)/2 + (c-u*v)*(1-(c+u*v))/2
  have hdiff : c ^ 2 - (u*v)^2 = 1-u^2-v^2 := by rw [hcc]; ring
  nlinarith only [haa, hab, hdiff]

private theorem completionWeight_sum (p : Fin 5 → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ i, p i ≤ 1) (M : M5) (hM : M ∈ doublyStochastic ℝ (Fin 5)) :
    (∑ i, ∑ j, completionWeight p i j * M i j) =
      (∑ i, deficit p i) + ∑ i, ∑ j, correction p i j * M i j := by
  let l (i : Fin 5) := (deficit p i - p i) / 2
  let r (j : Fin 5) := (deficit p j + p j) / 2
  have hsplit (i j : Fin 5) : completionWeight p i j = l i + r j + correction p i j := by
    rw [completionWeight_eq p h0 h1]
    dsimp [l, r]
    ring
  simp only [hsplit, add_mul, Finset.sum_add_distrib]
  have hl : (∑ i, ∑ j, l i * M i j) = ∑ i, l i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, sum_row_of_mem_doublyStochastic hM i, mul_one]
  have hr : (∑ i, ∑ j, r j * M i j) = ∑ j, r j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic hM j, mul_one]
  rw [hl, hr, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp [l, r]
  ring

private theorem symmetric_energy_of_quadraticPSD (p : Fin 5 → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (H : M5)
    (h : quadraticPSD (1 - diagonal p) H (1 + diagonal p)) :
    let δ := ∑ i, deficit p i
    (δ ≤ 1 → energy H ≤ δ) ∧
    (1 ≤ δ → δ ≤ 6/5 → energy H ≤ 1 + Real.sqrt (δ - 1)) := by
  obtain ⟨Z, L, ⟨hz, _⟩, hL, hr, hc⟩ := fin_five_diagonal_completion_with_factor p H hp0 h
  have hentry (i j : Fin 5) :
      H i j = (crossScale p i j * L i j + crossScale p j i * L j i) / 2 := by
    have hij := congrArg (fun A : M5 => A i j) hz
    change (1 / 2 : ℝ) * (Z i j + Z j i) = H i j at hij
    rw [hL i j, hL j i] at hij
    change H i j = (Real.sqrt ((1-p i)*(1+p j)) * L i j +
      Real.sqrt ((1-p j)*(1+p i)) * L j i) / 2
    linarith only [hij]
  let LS : M5 := fun i j => (L i j)^2
  obtain ⟨M, hM, hg⟩ := exists_doublyStochastic_ge LS (fun i j => sq_nonneg (L i j)) hr hc
  have hw (i j : Fin 5) : 0 ≤ completionWeight p i j := by
    unfold completionWeight
    exact div_nonneg (mul_nonneg (add_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (by norm_num)
  have hE := (weighted_energy p H L hentry).trans
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hg i j) (hw i j))
  rw [completionWeight_sum p hp0 hp1 M hM] at hE
  have hcorr := correction_sum_le p hp0 hp1 M hM
  exact ⟨fun hd => by linarith only [hE, hcorr.1 hd],
    fun h1 h2 => by linarith only [hE, hcorr.2 h1 h2]⟩

private theorem exists_unit_deficit_energy (p : Fin 5 → ℝ) (V : Pencil)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hpair : ∀ x : Fin 4 → ℝ, x ⬝ᵥ x = 1 → pairContraction (diagonal p) (V x)) :
    ∃ x : Fin 4 → ℝ, x ⬝ᵥ x = 1 ∧
      let δ := ∑ i, deficit p i
      (δ ≤ 1 → energy (V x) ≤ 2 + δ) ∧
      (1 ≤ δ → δ ≤ 6/5 → energy (V x) ≤ 3 + Real.sqrt (δ - 1)) := by
  obtain ⟨x, hx, hquad, henergy⟩ := exists_unit_completion_input p V hpair
  have h := symmetric_energy_of_quadraticPSD p hp0 hp1 (symmetricPart (V x)) hquad
  exact ⟨x, hx, fun h1 => by linarith only [henergy, h.1 h1],
    fun h1 h2 => by linarith only [henergy, h.2 h1 h2]⟩


open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum (rayleigh_of_eigenfamily dot_self_of_norm_one)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal (rectangularGramSlice exists_real_orthogonal_diagonalization contraction_of_squared_pairing)
open D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.Internal (slice_trace le_of_contracting_slice_plane norm_sq_of_orthonormal_sum)
private abbrev ProductIndex := Fin 5 × Fin 5
private abbrev ProductGram := Matrix ProductIndex ProductIndex ℝ
private theorem prefix_le_305_div_16 (a b c d e : ℝ)
    (hlead : b ≤ a ∧ c ≤ a ∧ d ≤ a ∧ e ≤ a)
    (htail : b ≤ 4 ∧ c ≤ 4 ∧ d ≤ 4)
    (hlarge : 4 ≤ a → e ≤ 7 - a)
    (hmiddle : 19 / 5 < a → a < 4 → e ≤ 3 + Real.sqrt (4 - a)) :
    a + b + c + d + e ≤ 305 / 16 := by
  obtain ⟨hb, hc, hd, he⟩ := hlead
  obtain ⟨hb₄, hc₄, hd₄⟩ := htail
  by_cases hlow : a ≤ 19 / 5
  · linarith only [hb, hc, hd, he, hlow]
  by_cases hhigh : 4 ≤ a
  · linarith only [hb₄, hc₄, hd₄, hlarge hhigh]
  have hsmall := hmiddle (lt_of_not_ge hlow) (lt_of_not_ge hhigh)
  have hs := Real.sq_sqrt (sub_nonneg.mpr (le_of_not_ge hhigh))
  have hsquare := sq_nonneg (Real.sqrt (4 - a) - 1 / 8)
  nlinarith only [hb, hc, hd, hsmall, hs, hsquare]

private theorem squared_pairing_homogeneous
    (A : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] M5)
    (hA : ∀ z, ‖z‖ = 1 → ∀ u v : Fin 5 → ℝ,
      (u ⬝ᵥ (A z *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v))
    (z : EuclideanSpace ℝ (Fin 5)) (u v : Fin 5 → ℝ) :
    (u ⬝ᵥ (A z *ᵥ v)) ^ 2 ≤ ‖z‖ ^ 2 * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let z' := ‖z‖⁻¹ • z
    have hz' : ‖z'‖ = 1 := by
      rw [show z' = ‖z‖⁻¹ • z from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hzn.le), inv_mul_cancel₀ hzn.ne']
    have hz_eq : z = ‖z‖ • z' := by
      dsimp [z']
      rw [smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
    conv_lhs => rw [hz_eq]
    rw [map_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (hA z' hz' u v) (sq_nonneg ‖z‖)

private theorem rotated_crossGram (L R : Matrix.orthogonalGroup (Fin 5) ℝ) (B : M5) :
    (L.valᵀ * B * R.val)ᵀ * (L.valᵀ * B * R.val) = R.valᵀ * (Bᵀ * B) * R.val := by
  have hL := (Matrix.mem_orthogonalGroup_iff _ _).mp L.property
  simp only [transpose_mul, transpose_transpose, mul_assoc,
    ← mul_assoc L.val L.valᵀ, hL, one_mul]

private theorem rotated_energy (L R : Matrix.orthogonalGroup (Fin 5) ℝ) (B : M5) :
    energy (L.valᵀ * B * R.val) = energy B := by
  rw [energy_eq_trace, energy_eq_trace, rotated_crossGram,
    Matrix.trace_mul_comm, ← mul_assoc R.val R.valᵀ,
    (Matrix.mem_orthogonalGroup_iff _ _).mp R.property, one_mul]

private theorem eigenvalue_bounds_of_leadingFactor_closed_middle (G : Matrix (Fin 5) ProductIndex ℝ)
    (l : Fin 5 → ℝ) (hl : Antitone l) (hG : G * Gᵀ = diagonal l)
    (hcontract : ∀ z : EuclideanSpace ℝ (Fin 5), ‖z‖ = 1 → ∀ u v : Fin 5 → ℝ,
      (u ⬝ᵥ (gramSlice G z *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v)) :
    l 0 ≤ 5 ∧ l 1 ≤ 4 ∧ (4 ≤ l 0 → l 4 ≤ 7 - l 0) ∧
      (19 / 5 ≤ l 0 → l 0 < 4 → l 4 ≤ 3 + Real.sqrt (4 - l 0)) := by
  classical
  let A := gramSlice G
  let w := EuclideanSpace.basisFun (Fin 5) ℝ
  have hw : Orthonormal ℝ w := w.orthonormal
  have heig (i : Fin 5) : (G * Gᵀ) *ᵥ (w i).ofLp = l i • (w i).ofLp := by
    rw [hG]
    ext j
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    have he : (w i).ofLp j = if j = i then 1 else 0 := by
      simp [w, EuclideanSpace.basisFun_apply]
    rw [he]
    by_cases hji : j = i <;> simp [hji]
  have hQtrace : energy (A (w 0)) = l 0 := by
    rw [energy_eq_trace]
    change ((rectangularGramSlice G (w 0))ᵀ * rectangularGramSlice G (w 0)).trace = _
    rw [slice_trace, heig, dotProduct_smul, dot_self_of_norm_one _ (hw.norm_eq_one 0),
      smul_eq_mul, mul_one]
  have hsecond : l 1 ≤ 4 := by
    let ws (i : Fin 2) := w (Fin.castLE (by decide : 2 ≤ 5) i)
    have hws : Orthonormal ℝ ws := hw.comp _ (Fin.castLE_injective _)
    have h := le_of_contracting_slice_plane (by decide : Odd 5) G
      (fun y hy => contraction_of_squared_pairing _ (hcontract y hy))
      ws hws (fun i => l (Fin.castLE (by decide : 2 ≤ 5) i))
      (fun i => heig (Fin.castLE (by decide : 2 ≤ 5) i)) (l 1)
      (fun i => hl (by change i.val ≤ 1; omega))
    norm_num at h
    exact h
  obtain ⟨L, R, p, hp0, hdiag⟩ := exists_real_orthogonal_diagonalization (A (w 0))
  let W : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
    { toFun := fun x => ∑ i : Fin 4, x i • w i.succ
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [mul_smul, Finset.smul_sum] }
  let V : Pencil :=
    { toFun := fun x => L.valᵀ * A (W x) * R.val
      map_add' := fun x y => by simp only [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x => by simp only [RingHom.id_apply, map_smul, Matrix.mul_smul,
        Matrix.smul_mul] }
  have hop (O : Matrix.orthogonalGroup (Fin 5) ℝ) (v : Fin 5 → ℝ) :
      (O.val *ᵥ v) ⬝ᵥ (O.val *ᵥ v) = v ⬝ᵥ v := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp O.property, Matrix.one_mulVec]
  have hpair : ∀ x : Fin 4 → ℝ, x ⬝ᵥ x = 1 → pairContraction (diagonal p) (V x) := by
    intro x hx a b u v
    let r : Fin 5 → ℝ := Fin.cons (α := fun _ => ℝ) a (b • x)
    let z := a • w 0 + b • W x
    have hz : z = ∑ i, r i • w i := by
      rw [Fin.sum_univ_succ]
      change a • w 0 + b • (∑ i : Fin 4, x i • w i.succ) =
        a • w 0 + ∑ i : Fin 4, (b * x i) • w i.succ
      simp only [Finset.smul_sum, smul_smul]
    have hn : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [hz, norm_sq_of_orthonormal_sum _ hw r]
      unfold dotProduct
      rw [Fin.sum_univ_succ]
      change a * a + (b • x) ⬝ᵥ (b • x) = _
      rw [smul_dotProduct, dotProduct_smul, hx]
      simp only [smul_eq_mul]
      ring
    have hv : a • diagonal p + b • V x = L.valᵀ * A z * R.val := by
      change _ = L.valᵀ * A (a • w 0 + b • W x) * R.val
      simp only [map_add, map_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul,
        Matrix.smul_mul, hdiag]
      rfl
    rw [hv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    have h := squared_pairing_homogeneous A hcontract z (L.val *ᵥ u) (R.val *ᵥ v)
    rw [hn, hop, hop] at h
    exact h
  have hp1 (i : Fin 5) : p i ≤ 1 := by
    have hq := hcontract (w 0) (hw.norm_eq_one 0) (L.val *ᵥ Pi.single i 1) (R.val *ᵥ Pi.single i 1)
    rw [hop, hop] at hq
    let e : Fin 5 → ℝ := Pi.single i 1
    have hval : ((L.val *ᵥ e) ⬝ᵥ (A (w 0) *ᵥ (R.val *ᵥ e))) = p i := by
      calc
        _ = e ⬝ᵥ ((L.valᵀ * A (w 0) * R.val) *ᵥ e) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
        _ = _ := by simp [hdiag, e, Matrix.mulVec_diagonal, Pi.single_apply, dotProduct]
    rw [hval] at hq
    have hsq : p i ^ 2 ≤ 1 := by simpa [Pi.single_apply, dotProduct] using hq
    exact (sq_le_sq₀ (hp0 i) (by norm_num : (0:ℝ) ≤ 1)).mp (by simpa using hsq)
  have hδ : (∑ i, deficit p i) = 5 - l 0 := by
    have he := rotated_energy L R (A (w 0))
    rw [hdiag, hQtrace] at he
    have hd : energy (diagonal p) = ∑ i, (p i)^2 := by
      simp [energy, Matrix.diagonal_apply, apply_ite (fun x : ℝ => x ^ 2)]
    rw [hd] at he
    simp [deficit, Finset.sum_sub_distrib, he]
  have htop : l 0 ≤ 5 := by
    have hnonneg : 0 ≤ ∑ i, deficit p i := Finset.sum_nonneg fun i _ => by
      have hi : p i ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ (hp0 i) (by norm_num)).2 (hp1 i)
      simpa [deficit] using sub_nonneg.mpr hi
    linarith only [hδ, hnonneg]
  obtain ⟨x, hx, hlow, hmid⟩ := exists_unit_deficit_energy p V hp0 hp1 hpair
  have he : energy (V x) = (W x).ofLp ⬝ᵥ ((G * Gᵀ) *ᵥ (W x).ofLp) := by
    change energy (L.valᵀ * A (W x) * R.val) = _
    rw [rotated_energy, energy_eq_trace]
    exact slice_trace G (W x)
  let ws (i : Fin 4) := w i.succ
  have hws : Orthonormal ℝ ws := hw.comp _ (Fin.succ_injective 4)
  have hy : ‖W x‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    change ‖∑ i, x i • ws i‖ ^ 2 = 1 ^ 2
    rw [norm_sq_of_orthonormal_sum _ hws, hx, one_pow]
  have hRay := rayleigh_of_eigenfamily (G * Gᵀ) ws hws (fun i => l i.succ) x
    (fun i => heig i.succ) (W x) rfl hy (l 4) (fun i => hl (by omega))
  have h5 : l 4 ≤ energy (V x) := he ▸ hRay
  rw [hδ] at hlow hmid
  have hlarge (h : 4 ≤ l 0) : l 4 ≤ 7 - l 0 := by
    have hh := h5.trans (hlow (by linarith only [h]))
    linarith only [hh]
  have hmiddle (h : 19 / 5 ≤ l 0) (h' : l 0 < 4) : l 4 ≤ 3 + Real.sqrt (4-l 0) := by
    have hh := h5.trans (hmid (by linarith only [h']) (by linarith only [h]))
    rw [show 5 - l 0 - 1 = 4 - l 0 by ring] at hh
    exact hh
  exact ⟨htop, hsecond, hlarge, hmiddle⟩

private theorem eigenvalue_bounds_of_leadingFactor (G : Matrix (Fin 5) ProductIndex ℝ)
    (l : Fin 5 → ℝ) (hl : Antitone l) (hG : G * Gᵀ = diagonal l)
    (hcontract : ∀ z : EuclideanSpace ℝ (Fin 5), ‖z‖ = 1 → ∀ u v : Fin 5 → ℝ,
      (u ⬝ᵥ (gramSlice G z *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v)) :
    l 0 ≤ 5 ∧ l 1 ≤ 4 ∧ (4 ≤ l 0 → l 4 ≤ 7 - l 0) ∧
      (19 / 5 < l 0 → l 0 < 4 → l 4 ≤ 3 + Real.sqrt (4 - l 0)) := by
  obtain ⟨htop, hsecond, hlarge, hmiddle⟩ :=
    eigenvalue_bounds_of_leadingFactor_closed_middle G l hl hG hcontract
  exact ⟨htop, hsecond, hlarge, fun hlo hhi => hmiddle hlo.le hhi⟩

theorem Internal.exists_contracting_leadingFactor
    (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (hbound : ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
    ∃ G : Matrix (Fin 5) ProductIndex ℝ, G * Gᵀ = diagonal l ∧
      ∀ z : EuclideanSpace ℝ (Fin 5), ‖z‖ = 1 → ∀ u v : Fin 5 → ℝ,
        (u ⬝ᵥ (gramSlice G z *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  obtain ⟨_, G, _, _, hG, hnorm⟩ :=
    D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.Internal.exists_rectangular_prefix_factors
      (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) B hB hbound
  refine ⟨G, hG, ?_⟩
  intro z hz x y
  rw [slice_pairing]
  have h := abs_real_inner_le_norm z
    (WithLp.toLp 2 (G *ᵥ productVector x y) : EuclideanSpace ℝ (Fin 5))
  rw [hz, one_mul] at h
  have hs := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 h
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq] at hs
  exact hs.trans (by simpa only [pow_two, dotProduct] using hnorm x y)

/-- Leading and fifth eigenvalue bounds from the raw product cap and PSD completion. -/
theorem Internal.raw_product_bounded_five_by_five_eigenvalue_bounds
    (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (hbound : ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
    l 0 ≤ 5 ∧ l 1 ≤ 4 ∧ (4 ≤ l 0 → l 4 ≤ 7 - l 0) ∧
      (19 / 5 < l 0 → l 0 < 4 → l 4 ≤ 3 + Real.sqrt (4 - l 0)) := by
  obtain ⟨G, hG, hcontract⟩ := Internal.exists_contracting_leadingFactor B hB hbound
  exact eigenvalue_bounds_of_leadingFactor G _
    (fun _ _ h => hB.isHermitian.eigenvalues₀_antitone h) hG hcontract

/-- The fifth eigenvalue bound includes a largest eigenvalue of nineteen fifths. -/
theorem Internal.raw_product_bounded_five_by_five_fifth_eigenvalue_le_of_top_middle
    (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (hbound : ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
    19 / 5 ≤ l 0 → l 0 < 4 → l 4 ≤ 3 + Real.sqrt (4 - l 0) := by
  obtain ⟨G, hG, hcontract⟩ := Internal.exists_contracting_leadingFactor B hB hbound
  exact (eigenvalue_bounds_of_leadingFactor_closed_middle G _
    (fun _ _ h => hB.isHermitian.eigenvalues₀_antitone h) hG hcontract).2.2.2

theorem raw_product_bounded_five_by_five_prefix_le_305_div_16
    (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (hbound : ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
    ((∑ i, l i) ≤ 305 / 16) ∧ (4 ≤ l 0 → (∑ i, l i) ≤ 19) := by
  let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
    (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
  change ((∑ i, l i) ≤ 305 / 16) ∧ (4 ≤ l 0 → (∑ i, l i) ≤ 19)
  have hl : Antitone l := fun _ _ h => hB.isHermitian.eigenvalues₀_antitone h
  obtain ⟨_, hsecond, hlarge, hmiddle⟩ :=
    Internal.raw_product_bounded_five_by_five_eigenvalue_bounds B hB hbound
  have h13 : l 2 ≤ 4 := (hl (by decide : (1 : Fin 5) ≤ 2)).trans hsecond
  have h14 : l 3 ≤ 4 := (hl (by decide : (1 : Fin 5) ≤ 3)).trans hsecond
  rw [Fin.sum_univ_five]
  exact ⟨prefix_le_305_div_16 (l 0) (l 1) (l 2) (l 3) (l 4)
    ⟨hl (by decide), hl (by decide), hl (by decide), hl (by decide)⟩
    ⟨hsecond, h13, h14⟩ hlarge hmiddle,
    fun h => by linarith only [hsecond, h13, h14, hlarge h]⟩

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFivePrefixBound

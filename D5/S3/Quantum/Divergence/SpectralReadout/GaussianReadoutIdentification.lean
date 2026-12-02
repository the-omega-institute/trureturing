/- GID: D5/S3/Quantum/Divergence/SpectralReadout/GaussianReadoutIdentification
   generality: G
   mirror-B: D5/B/S3/Quantum/Divergence/SpectralReadout/GaussianReadoutIdentification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite Gaussian spectral readouts determine absolute eigenvalue multiplicities. -/

import D5.S3.Analytic.ExponentialSum.DescartesRule
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact Gaussian spectral readout identification

In Liu and Shi, arXiv:2611.37539v1, Eq. (5), the inverse width is
`x = 1 / (2 * sqrt η)`. The readout is a sum over the eigenvalues of
`H = ρ - γ • σ`, counted with multiplicity. For trace-one inputs at fixed `γ`,
the eigenvalue sum is `1 - γ` for both pairs. Their readout difference thus
depends only on the multiplicity difference on the common positive magnitude
support. For dimensions bounded by `d`, this support has at most `2 * d` elements.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace D5.S3.Quantum.Divergence.SpectralReadout.GaussianReadoutIdentification

open D5.S3.Analytic.ExponentialSum.DescartesRule (exponentialSum zero_bound)

/-- The error function in Eq. (5), given by the width-one Gaussian primitive. -/
def erf (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))

private theorem erf_zero : erf 0 = 0 := by
  simp [erf]

private theorem erf_neg (x : ℝ) : erf (-x) = -erf x := by
  have hreflect := intervalIntegral.integral_comp_neg
    (f := fun t : ℝ => Real.exp (-(t ^ 2))) (a := 0) (b := x)
  simp only [neg_sq, neg_zero] at hreflect
  unfold erf
  rw [intervalIntegral.integral_symm (-x) 0, ← hreflect, mul_neg]

private theorem hasDerivAt_erf (x : ℝ) :
    HasDerivAt erf ((2 / Real.sqrt Real.pi) * Real.exp (-(x ^ 2))) x := by
  have hGaussian : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have hPrimitive := intervalIntegral.integral_hasDerivAt_right
    (hGaussian.intervalIntegrable (0 : ℝ) x)
    hGaussian.aestronglyMeasurable.stronglyMeasurableAtFilter hGaussian.continuousAt
  exact hPrimitive.const_mul (2 / Real.sqrt Real.pi)

/-- The weighted Gaussian reading at inverse width `x`, with the trace term omitted. -/
def gaussianReadout {N : ℕ} (z a : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i, a i * z i * erf (x * z i)

private theorem hasDerivAt_gaussianReadout {N : ℕ} (z a : Fin N → ℝ) (x : ℝ) :
    HasDerivAt (gaussianReadout z a)
      (exponentialSum (fun i => a i * ((2 / Real.sqrt Real.pi) * z i ^ 2))
        (fun i => -(z i ^ 2)) (x ^ 2)) x := by
  unfold gaussianReadout exponentialSum
  apply HasDerivAt.fun_sum
  intro i _
  have hlinear : HasDerivAt (fun y : ℝ => y * z i) (z i) x := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id x).mul_const (z i)
  convert ((hasDerivAt_erf (x * z i)).comp x hlinear).const_mul (a i * z i) using 1
  · rfl
  · dsimp only
    rw [show -((x * z i) ^ 2) = -(z i ^ 2) * x ^ 2 by ring]
    ring

/-- At least `N` distinct positive inverse widths identify arbitrary real weights
on `N` distinct positive magnitudes. The automatic zero at the origin supplies
the left endpoint of the first Rolle interval. -/
private theorem weights_eq_zero_of_readouts_eq_zero {N : ℕ} (z a : Fin N → ℝ)
    (hz : StrictMono z) (hzpos : ∀ i, 0 < z i) (X : Finset ℝ)
    (hcount : N ≤ X.card) (hxpos : ∀ x ∈ X, 0 < x)
    (hzero : ∀ x ∈ X, gaussianReadout z a x = 0) : a = 0 := by
  classical
  funext i
  change a i = 0
  by_contra hi
  let b : Fin N → ℝ := fun j => a j * ((2 / Real.sqrt Real.pi) * z j ^ 2)
  let μ : Fin N → ℝ := fun j => -(z j ^ 2)
  have hμ : StrictAnti μ := by
    intro j k hjk
    exact neg_lt_neg ((sq_lt_sq₀ (hzpos j).le (hzpos k).le).2 (hz hjk))
  have hb : ∃ j, b j ≠ 0 := by
    have hscale : 0 < (2 / Real.sqrt Real.pi) * z i ^ 2 :=
      mul_pos (div_pos (by norm_num) (Real.sqrt_pos.2 Real.pi_pos)) (pow_pos (hzpos i) _)
    exact ⟨i, mul_ne_zero hi hscale.ne'⟩
  have hderiv (x : ℝ) :
      HasDerivAt (gaussianReadout z a) (exponentialSum b μ (x ^ 2)) x :=
    hasDerivAt_gaussianReadout z a x
  have hcont : Continuous (gaussianReadout z a) :=
    continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have h0 : (0 : ℝ) ∉ X := fun h => (lt_irrefl 0) (hxpos 0 h)
  have hcard : (insert 0 X).card = X.card + 1 := Finset.card_insert_of_notMem h0
  let r : Fin (X.card + 1) ↪o ℝ := (insert 0 X).orderEmbOfFin hcard
  have hrmem (j : Fin (X.card + 1)) : r j ∈ insert 0 X :=
    (insert 0 X).orderEmbOfFin_mem hcard j
  have hrnonneg (j : Fin (X.card + 1)) : 0 ≤ r j := by
    rcases Finset.mem_insert.mp (hrmem j) with hj | hj
    · exact hj.ge
    · exact (hxpos _ hj).le
  have hrzero (j : Fin (X.card + 1)) : gaussianReadout z a (r j) = 0 := by
    rcases Finset.mem_insert.mp (hrmem j) with hj | hj
    · simp [hj, gaussianReadout, erf_zero]
    · exact hzero _ hj
  have hrolle (j : Fin X.card) :
      ∃ c ∈ Ioo (r j.castSucc) (r j.succ), exponentialSum b μ (c ^ 2) = 0 :=
    exists_hasDerivAt_eq_zero
      (r.strictMono (Fin.castSucc_lt_succ_iff.mpr le_rfl)) hcont.continuousOn
      ((hrzero j.castSucc).trans (hrzero j.succ).symm) (fun x _ => hderiv x)
  choose c hc hczero using hrolle
  have hcpos (j : Fin X.card) : 0 < c j :=
    (hrnonneg j.castSucc).trans_lt (hc j).1
  have hcsq : StrictMono (fun j => c j ^ 2) := by
    intro j k hjk
    have hsep : r j.succ ≤ r k.castSucc :=
      r.monotone (Fin.succ_le_castSucc_iff.mpr hjk)
    have hlt : c j < c k := (hc j).2.trans_le (hsep.trans (hc k).1.le)
    exact (sq_lt_sq₀ (hcpos j).le (hcpos k).le).2 hlt
  let Z : Finset ℝ := Finset.univ.image (fun j => c j ^ 2)
  have hZcard : Z.card = X.card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_of_injective Finset.univ hcsq.injective)
  have hbound := zero_bound b μ hμ hb Z (by
    intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    exact hczero j)
  have hvar : (List.ofFn b).signVariations ≤ N - 1 := by
    unfold List.signVariations
    apply Nat.sub_le_sub_right _ 1
    calc
      _ ≤ ((List.ofFn b).map SignType.sign |>.filter (· ≠ 0)).length :=
        (List.destutter_sublist _ _).length_le
      _ ≤ ((List.ofFn b).map SignType.sign).length := List.length_filter_le _ _
      _ = N := by simp
  rw [hZcard] at hbound
  have hiN := i.isLt
  omega

/-- Equation (5) as a sum over the signed eigenvalues of a finite spectrum. -/
def spectralReadout {n : ℕ} (eigsA : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, eigsA i / 2 * (1 + erf (x * eigsA i))

/-- Multiplicity of an absolute eigenvalue, with each index counted once. -/
def absMultiplicity {n : ℕ} (eigsA : Fin n → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => |eigsA i| = t)).card

/-- The union of the two supports of nonzero absolute eigenvalues. -/
def commonSupport {m n : ℕ} (eigsA : Fin m → ℝ) (eigsB : Fin n → ℝ) : Finset ℝ :=
  ((Finset.univ.image (fun i => |eigsA i|)) ∪ (Finset.univ.image (fun j => |eigsB j|))).erase 0

private theorem card_commonSupport_le {m n : ℕ} (eigsA : Fin m → ℝ) (eigsB : Fin n → ℝ) :
    (commonSupport eigsA eigsB).card ≤ m + n := by
  let S₁ := Finset.univ.image (fun i => |eigsA i|)
  let S₂ := Finset.univ.image (fun j => |eigsB j|)
  have hm : S₁.card ≤ m := by simpa [S₁] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := fun i => |eigsA i|))
  have hn : S₂.card ≤ n := by simpa [S₂] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun j => |eigsB j|))
  calc
    (commonSupport eigsA eigsB).card ≤ (S₁ ∪ S₂).card := Finset.card_erase_le
    _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
    _ ≤ m + n := Nat.add_le_add hm hn

private theorem mul_erf_eq_abs (t x : ℝ) :
    t * erf (x * t) = |t| * erf (x * |t|) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg ht, mul_neg, erf_neg, neg_mul_neg]

private theorem spectralReadout_eq_sum_support {n : ℕ} (eigsA : Fin n → ℝ) (S : Finset ℝ)
    (hS : ∀ i, |eigsA i| ≠ 0 → |eigsA i| ∈ S) (x : ℝ) :
    spectralReadout eigsA x =
      ((∑ i, eigsA i) + ∑ t ∈ S, (absMultiplicity eigsA t : ℝ) * t * erf (x * t)) / 2 := by
  classical
  have hgroup : (∑ i, |eigsA i| * erf (x * |eigsA i|)) =
      ∑ t ∈ S, (absMultiplicity eigsA t : ℝ) * t * erf (x * t) := by
    calc
      _ = ∑ i ∈ Finset.univ with |eigsA i| ∈ S, |eigsA i| * erf (x * |eigsA i|) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have hz : |eigsA i| = 0 := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS i hne⟩)
        simp [hz]
      _ = ∑ t ∈ S, ∑ i ∈ Finset.univ with |eigsA i| = t, t * erf (x * t) :=
        (Finset.sum_fiberwise_eq_sum_filter' Finset.univ S
          (fun i => |eigsA i|) (fun t => t * erf (x * t))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t _
        simp only [Finset.sum_const, nsmul_eq_mul, absMultiplicity, mul_assoc]
  rw [← hgroup]
  unfold spectralReadout
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_erf_eq_abs (eigsA i) x]
  ring

/-- Equal trace and agreement at at least as many distinct positive inverse widths
as there are common-support points determine every nonzero absolute multiplicity. -/
private theorem absMultiplicity_eq_of_spectralReadout_eq {m n : ℕ}
    (eigsA : Fin m → ℝ) (eigsB : Fin n → ℝ) (X : Finset ℝ)
    (hcount : (commonSupport eigsA eigsB).card ≤ X.card) (hxpos : ∀ x ∈ X, 0 < x)
    (htrace : (∑ i, eigsA i) = ∑ j, eigsB j)
    (hagree : ∀ x ∈ X, spectralReadout eigsA x = spectralReadout eigsB x) :
    ∀ t : ℝ, t ≠ 0 → absMultiplicity eigsA t = absMultiplicity eigsB t := by
  classical
  let S := commonSupport eigsA eigsB
  have hmemA (i : Fin m) (hi : |eigsA i| ≠ 0) : |eigsA i| ∈ S :=
    Finset.mem_erase.mpr ⟨hi, Finset.mem_union.mpr (Or.inl
      (Finset.mem_image_of_mem (fun j => |eigsA j|) (Finset.mem_univ i)))⟩
  have hmemB (j : Fin n) (hj : |eigsB j| ≠ 0) : |eigsB j| ∈ S :=
    Finset.mem_erase.mpr ⟨hj, Finset.mem_union.mpr (Or.inr
      (Finset.mem_image_of_mem (fun i => |eigsB i|) (Finset.mem_univ j)))⟩
  let z : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  let a : Fin S.card → ℝ := fun i =>
    (absMultiplicity eigsA (z i) : ℝ) - absMultiplicity eigsB (z i)
  have hzpos (i : Fin S.card) : 0 < z i := by
    have hm : z i ∈ S := S.orderEmbOfFin_mem rfl i
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      apply lt_of_le_of_ne _ hne.symm
      rw [← hj]
      exact abs_nonneg _
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      apply lt_of_le_of_ne _ hne.symm
      rw [← hj]
      exact abs_nonneg _
  have hzero (x : ℝ) (hx : x ∈ X) : gaussianReadout z a x = 0 := by
    have hread := hagree x hx
    rw [spectralReadout_eq_sum_support eigsA S hmemA,
      spectralReadout_eq_sum_support eigsB S hmemB, htrace] at hread
    calc
      gaussianReadout z a x = ∑ t ∈ Finset.univ.map z.toEmbedding,
          ((absMultiplicity eigsA t : ℝ) - absMultiplicity eigsB t) * t * erf (x * t) :=
        by
          rw [Finset.sum_map]
          rfl
      _ = ∑ t ∈ S, ((absMultiplicity eigsA t : ℝ) - absMultiplicity eigsB t) * t * erf (x * t) := by
        rw [Finset.map_orderEmbOfFin_univ S rfl]
      _ = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib]
        linarith only [hread]
  have ha := weights_eq_zero_of_readouts_eq_zero z a z.strictMono hzpos X hcount hxpos hzero
  intro t ht
  by_cases hmem : t ∈ S
  · have hrange : Set.range z = (S : Set ℝ) := Finset.range_orderEmbOfFin S rfl
    have ht' : t ∈ Set.range z := by
      rw [hrange]
      exact hmem
    obtain ⟨i, rfl⟩ := ht'
    have hweight := congrFun ha i
    change (absMultiplicity eigsA (z i) : ℝ) - absMultiplicity eigsB (z i) = 0 at hweight
    exact Nat.cast_inj.mp (sub_eq_zero.mp hweight)
  · have hfiberA : (Finset.univ.filter (fun i => |eigsA i| = t)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have he : |eigsA i| = t := (Finset.mem_filter.mp hi).2
      apply hmem
      rw [← he]
      exact hmemA i (by rwa [he])
    have hfiberB : (Finset.univ.filter (fun i => |eigsB i| = t)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have he : |eigsB i| = t := (Finset.mem_filter.mp hi).2
      apply hmem
      rw [← he]
      exact hmemB i (by rwa [he])
    simp [absMultiplicity, hfiberA, hfiberB]

/-- For Hermitian matrices of dimension at most `d` and equal trace, `2 * d`
distinct positive inverse widths identify the nonzero absolute spectrum with
multiplicity. For Eq. (5), take the two matrices to be the contrasts of the
two state pairs at the same threshold. -/
theorem absMultiplicity_eq_of_hermitian_readouts_eq {m n d : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hm : m ≤ d) (hn : n ≤ d)
    (htrace : A.trace = B.trace) (X : Finset ℝ) (hcount : 2 * d ≤ X.card)
    (hxpos : ∀ x ∈ X, 0 < x)
    (hagree : ∀ x ∈ X, spectralReadout hA.eigenvalues x = spectralReadout hB.eigenvalues x) :
    ∀ t : ℝ, t ≠ 0 → absMultiplicity hA.eigenvalues t = absMultiplicity hB.eigenvalues t := by
  have hsupport : (commonSupport hA.eigenvalues hB.eigenvalues).card ≤ X.card := by
    have hdim := card_commonSupport_le hA.eigenvalues hB.eigenvalues
    omega
  have hsum : (∑ i, hA.eigenvalues i) = ∑ j, hB.eigenvalues j := by
    have h (k : ℕ) (C : Matrix (Fin k) (Fin k) ℂ) (hC : C.IsHermitian) :
        (∑ i, hC.eigenvalues i) = C.trace.re := by
      rw [hC.trace_eq_sum_eigenvalues, Complex.re_sum]
      rfl
    rw [h m A hA, h n B hB, htrace]
  exact absMultiplicity_eq_of_spectralReadout_eq hA.eigenvalues hB.eigenvalues X
    hsupport hxpos hsum hagree

end D5.S3.Quantum.Divergence.SpectralReadout.GaussianReadoutIdentification

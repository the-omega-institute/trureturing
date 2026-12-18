/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/JetBoundsBinomial
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Jet Bounds Binomial for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetBoundsOperations
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.FiniteBinomial

open Finset Finsupp MvPowerSeries

namespace NymanTaylor

def JetBounds.sum {ι κ : Type*} (s : Finset κ) (I : κ → JetBounds ι) : JetBounds ι :=
  fun m => boundedSum s fun k => I k m

theorem JetBounds.sum_sound {ι κ : Type*} {s : Finset κ} {I : κ → JetBounds ι}
    {p : κ → MvPowerSeries ι ℝ} {n : ℕ}
    (h : ∀ k ∈ s, (I k).Encloses (p k) n) :
    (JetBounds.sum s I).Encloses (∑ k ∈ s, p k) n := by
  intro m hm
  rw [map_sum]
  change (boundedSum s (fun k => I k m)).Holds (∑ k ∈ s, coeff m (p k))
  unfold boundedSum Bounds.Holds
  push_cast
  exact ⟨sum_le_sum fun k hk => (h k hk m hm).1, sum_le_sum fun k hk => (h k hk m hm).2⟩

def JetBounds.center {ι : Type*} [DecidableEq ι] (I : JetBounds ι) : JetBounds ι :=
  fun m => if m = 0 then constantBounds 0 else I m

theorem JetBounds.center_sound {ι : Type*} [DecidableEq ι]
    {I : JetBounds ι} {p : MvPowerSeries ι ℝ} {n : ℕ}
    (h : I.Encloses p n) :
    I.center.Encloses (p - C p.constantCoeff) n := by
  intro m hm
  rw [map_sub]
  by_cases hz : m = 0
  · subst m
    simpa [JetBounds.center, coeff_zero_eq_constantCoeff] using constantBounds_sound 0
  · simpa [JetBounds.center, hz, coeff_C_of_ne_zero hz] using h m hm

def JetBounds.finiteBinomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : JetBounds ι) (inverse : Bounds) (choose : ℕ → Bounds) (n : ℕ) : JetBounds ι :=
  let q := p.center.scale inverse
  JetBounds.sum (range n) fun j => (q.pow j).scale (choose j)

theorem JetBounds.finiteBinomial_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : JetBounds ι} {inverse : Bounds} {choose : ℕ → Bounds}
    {p : MvPowerSeries ι ℝ} {a : ℝ} {n : ℕ}
    (hp : I.Encloses p n) (hi : inverse.Holds p.constantCoeff⁻¹)
    (hc : ∀ j < n, (choose j).Holds (Ring.choose a j)) :
    (I.finiteBinomial inverse choose n).Encloses (normalizedBinomial p.constantCoeff a p) n := by
  have hq := JetBounds.scale_sound hi (JetBounds.center_sound hp)
  have hq' : (I.center.scale inverse).Encloses
      ((p - C p.constantCoeff) * C p.constantCoeff⁻¹) n := by
    rwa [mul_comm] at hq
  have hSum := JetBounds.sum_sound (s := range n) fun j hj =>
    JetBounds.scale_sound (hc j (mem_range.mp hj)) (JetBounds.pow_sound hq' j)
  intro m hm
  have hEq := congrArg (fun f : MvPolynomial ι ℝ => f.coeff m)
    (normalized_binomial_truncation n a p.constantCoeff p rfl)
  simp only [coeff_truncTotal _ hm] at hEq
  rw [hEq]
  exact hSum m hm


end NymanTaylor

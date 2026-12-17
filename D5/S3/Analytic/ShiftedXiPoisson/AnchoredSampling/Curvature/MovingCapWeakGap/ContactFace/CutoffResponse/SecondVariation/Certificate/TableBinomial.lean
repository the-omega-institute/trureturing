/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/TableBinomial
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Table Binomial for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.TableTaylor

open Finset Finsupp MvPowerSeries
open NymanTaylor (binomialCoefficientBounds_sound)

namespace NymanTaylor
section
variable {d n : ℕ}

private def cache (p : JetBounds (Fin d)) (n : ℕ) : JetBounds (Fin d) :=
  p.materialize (monomialList d n)

private theorem cache_sound {p : MvPowerSeries (Fin d) ℝ} {I : JetBounds (Fin d)}
    (h : I.Encloses p n) : (cache I n).Encloses p n :=
  JetBounds.materialize_sound _ mem_monomialList h

private def cachedPower (q : JetBounds (Fin d)) (n : ℕ) : ℕ → JetBounds (Fin d)
  | 0 => JetBounds.constant (constantBounds 1)
  | j+1 => cache (q.mul (cachedPower q n j)) n

private theorem cachedPower_sound {p : MvPowerSeries (Fin d) ℝ} {I : JetBounds (Fin d)}
    (hp : I.Encloses p n) (j : ℕ) : (cachedPower I n j).Encloses (p^j) n := by
  induction j with
  | zero => simpa [cachedPower] using
      (JetBounds.constant_sound (ι := Fin d) (constantBounds_sound 1) n)
  | succ j ih => exact (pow_succ' p j).symm ▸ cache_sound (JetBounds.mul_sound hp ih)

private def cachedBinomial (p : JetBounds (Fin d)) (choose : ℕ → Bounds) (n : ℕ) :
    JetBounds (Fin d) :=
  let q := cache (p.center.scale (p 0).inv) n
  let powers := (List.range n).map (cachedPower q n)
  JetBounds.sum (range n) fun j =>
    ((powers[j]?).getD (JetBounds.constant (constantBounds 0))).scale (choose j)

private theorem cachedBinomial_sound {I : JetBounds (Fin d)} {choose : ℕ → Bounds}
    {p : MvPowerSeries (Fin d) ℝ} {a : ℝ}
    (hp : I.Encloses p n) (hi : (I 0).inv.Holds p.constantCoeff⁻¹)
    (hc : ∀ j < n, (choose j).Holds (Ring.choose a j)) :
    (cachedBinomial I choose n).Encloses (normalizedBinomial p.constantCoeff a p) n := by
  have hq := cache_sound (JetBounds.scale_sound hi (JetBounds.center_sound hp))
  have hq' : (cache (I.center.scale (I 0).inv) n).Encloses
      ((p - C p.constantCoeff) * C p.constantCoeff⁻¹) n := by
    rwa [mul_comm] at hq
  have hStep (j : ℕ) (hj : j ∈ range n) :
      (let q := cache (I.center.scale (I 0).inv) n
       let powers := (List.range n).map (cachedPower q n)
       ((powers[j]?).getD (JetBounds.constant (constantBounds 0))).scale (choose j)).Encloses
          (C (Ring.choose a j) * ((p - C p.constantCoeff) * C p.constantCoeff⁻¹)^j) n := by
    have hjn := mem_range.mp hj
    simpa [List.getElem?_map, List.getElem?_range, hjn] using
      JetBounds.scale_sound (hc j hjn) (cachedPower_sound hq' j)
  have hSum := JetBounds.sum_sound (s := range n) hStep
  intro m hm
  have hEq := congrArg (fun p : MvPolynomial (Fin d) ℝ => p.coeff m)
    (normalized_binomial_truncation n a p.constantCoeff p rfl)
  simp only [coeff_truncTotal _ hm] at hEq
  rw [hEq]
  exact hSum m hm

private theorem constantCoeff_enclosed {I : JetBounds (Fin d)} {e : TaylorExpression (Fin d)}
    (h : I.Encloses e.series n) (hn : 0 < n) :
    (I 0).Holds e.series.constantCoeff := by
  simpa [coeff_zero_eq_constantCoeff] using h 0 (by simpa using hn)

def CheckableTaylor.cachedInv (a : CheckableTaylor (Fin d) n) (hn : 0 < n)
    (bits : ℕ) : CheckableTaylor (Fin d) n where
  expression := .inv a.expression
  enclosure := a.enclosure.bind fun I =>
    if (I 0).avoidsZero then
      some (cache ((JetBounds.scale (I 0).inv (cachedBinomial I (binomialCoefficientBounds (-1)) n)).dyadic bits) n)
    else none
  sound K hK := by
    obtain ⟨I, hI, hRest⟩ := Option.bind_eq_some_iff.mp hK
    split at hRest
    · next hZero =>
      cases Option.some.inj hRest
      have hi := Bounds.inv_sound (constantCoeff_enclosed (a.sound I hI) hn) hZero
      have hh := cachedBinomial_sound (a.sound I hI) hi (a := -1)
        (choose := binomialCoefficientBounds (-1)) fun j _ => by
          simpa using binomialCoefficientBounds_sound (-1) j
      simpa [TaylorExpression.series, expression_series_constantCoeff] using
        cache_sound (JetBounds.dyadic_sound (JetBounds.scale_sound hi hh) bits)
    · contradiction

def CheckableTaylor.cachedSqrt (a : CheckableTaylor (Fin d) n) (hn : 0 < n)
    (bits : ℕ) : CheckableTaylor (Fin d) n where
  expression := .sqrt a.expression
  enclosure := a.enclosure.bind fun I =>
    if (I 0).avoidsZero then
      (checkedSqrtCandidate (I 0) bits).map fun root =>
        cache ((JetBounds.scale root (cachedBinomial I (binomialCoefficientBounds (1/2)) n)).dyadic bits) n
    else none
  sound K hK := by
    obtain ⟨I, hI, hRest⟩ := Option.bind_eq_some_iff.mp hK
    split at hRest
    · next hZero =>
      obtain ⟨root, hRoot, rfl⟩ := Option.map_eq_some_iff.mp hRest
      have hCheck : (I 0).sqrtCheck root = true := by
        simp only [checkedSqrtCandidate] at hRoot
        split at hRoot
        · rename_i h
          cases Option.some.inj hRoot
          exact h
        · contradiction
      have h0 := constantCoeff_enclosed (a.sound I hI) hn
      have hi := Bounds.inv_sound h0 hZero
      have hh := cachedBinomial_sound (a.sound I hI) hi (a := 1/2)
        (choose := binomialCoefficientBounds (1/2)) fun j _ => by
          simpa using binomialCoefficientBounds_sound (1/2) j
      simpa [TaylorExpression.series, expression_series_constantCoeff] using
        cache_sound (JetBounds.dyadic_sound (JetBounds.scale_sound (Bounds.sqrt_sound h0 hCheck) hh) bits)
    · contradiction


end
end NymanTaylor

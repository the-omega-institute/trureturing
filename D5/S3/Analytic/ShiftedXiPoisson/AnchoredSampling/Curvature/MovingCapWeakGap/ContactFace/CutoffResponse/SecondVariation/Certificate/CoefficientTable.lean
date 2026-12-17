/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/CoefficientTable
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Coefficient Table for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetSubstitution

open Finset Finsupp MvPowerSeries

namespace NymanTaylor

@[noinline] def JetBounds.coefficientTable {ι : Type*}
    (I : JetBounds ι) (monomials : List (ι →₀ ℕ)) : List ((ι →₀ ℕ) × Bounds) :=
  monomials.map fun m => (m, I m)

@[noinline] def lookupCoefficient {ι : Type*} [DecidableEq ι]
    (table : List ((ι →₀ ℕ) × Bounds)) (m : ι →₀ ℕ) : Bounds :=
  (table.lookup m).getD (constantBounds 0)

@[noinline] def JetBounds.materialize {ι : Type*} [DecidableEq ι]
    (I : JetBounds ι) (monomials : List (ι →₀ ℕ)) : JetBounds ι :=
  lookupCoefficient (I.coefficientTable monomials)

theorem JetBounds.materialize_sound {ι : Type*} [DecidableEq ι] {I : JetBounds ι}
    {p : MvPowerSeries ι ℝ} {n : ℕ} (monomials : List (ι →₀ ℕ))
    (covers : ∀ m : ι →₀ ℕ, m.degree < n → m ∈ monomials)
    (h : I.Encloses p n) : (I.materialize monomials).Encloses p n := by
  intro m hm
  simpa only [JetBounds.materialize, JetBounds.coefficientTable, lookupCoefficient, List.lookup_graph I (covers m hm), Option.getD_some] using h m hm

end NymanTaylor

namespace NymanTaylor
open Finset Finsupp

def coordinateLists (bound : ℕ) : (dimension : ℕ) → List (Fin dimension → ℕ)
  | 0 => [Fin.elim0]
  | n+1 => (List.range bound).flatMap fun head =>
      (coordinateLists bound n).map (Fin.cons head)

theorem mem_coordinateLists (bound : ℕ) {n : ℕ} (f : Fin n → ℕ)
    (h : ∀ i, f i < bound) : f ∈ coordinateLists bound n := by
  induction n with
  | zero =>
    simp only [coordinateLists, List.mem_singleton]
    ext j
    exact Fin.elim0 j
  | succ n ih =>
    rw [coordinateLists, List.mem_flatMap]
    refine ⟨f 0, List.mem_range.mpr (h 0), List.mem_map.mpr ?_⟩
    refine ⟨fun j => f j.succ, ih (fun j => f j.succ) (fun j => h j.succ), ?_⟩
    exact Fin.cons_self_tail f

def monomialList (dimension order : ℕ) : List (Fin dimension →₀ ℕ) :=
  ((coordinateLists order dimension).filter fun m => (∑ i, m i) < order).map ofCoordinates

theorem mem_monomialList {dimension order : ℕ} (m : Fin dimension →₀ ℕ)
    (h : m.degree < order) : m ∈ monomialList dimension order := by
  rw [Finsupp.degree_eq_sum] at h
  apply List.mem_map.mpr
  refine ⟨fun i => m i, List.mem_filter.mpr ⟨mem_coordinateLists _ _ ?_, by simpa⟩, ?_⟩
  · intro i
    exact (single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)).trans_lt h
  · ext i
    rfl

end NymanTaylor

/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/DegreeWindow
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Degree Window for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CoefficientTable

open Finsupp Finset
namespace NymanTaylor

def coordinateWindow : (dimension order : ℕ) → List (Fin dimension → ℕ)
  | 0, 0 => []
  | 0, _+1 => [Fin.elim0]
  | dimension+1, order => (List.range order).flatMap fun first =>
      (coordinateWindow dimension (order-first)).map (Fin.cons first)

theorem mem_coordinateWindow {dimension order : ℕ} (m : Fin dimension → ℕ) :
    m ∈ coordinateWindow dimension order ↔ (∑ i, m i) < order := by
  induction dimension generalizing order with
  | zero =>
    cases order with
    | zero => simp [coordinateWindow]
    | succ n =>
      have h : m = Fin.elim0 := by ext i; exact Fin.elim0 i
      simp [coordinateWindow, h]
  | succ d ih =>
    simp only [coordinateWindow, List.mem_flatMap, List.mem_range, List.mem_map, Fin.sum_univ_succ]
    constructor
    · rintro ⟨a, ha, v, hv, rfl⟩
      have hsum := (ih v).mp hv
      simpa [Fin.cons_zero, Fin.cons_succ] using
        (show a + ∑ i, v i < order by omega)
    · intro hm
      have hHead : m 0 < order := by omega
      have hTail : (∑ i : Fin d, m i.succ) < order - m 0 := by omega
      refine ⟨m 0, hHead, fun i => m i.succ, (ih _).mpr hTail, Fin.cons_self_tail m⟩

def monomialWindow (dimension order : ℕ) : List (Fin dimension →₀ ℕ) :=
  (coordinateWindow dimension order).map ofCoordinates

theorem mem_monomialWindow {dimension order : ℕ} (m : Fin dimension →₀ ℕ) :
    m ∈ monomialWindow dimension order ↔ m.degree < order := by
  rw [monomialWindow, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa only [degree_eq_sum, ofCoordinates_apply] using (mem_coordinateWindow a).mp ha
  · intro hm
    refine ⟨fun i => m i, (mem_coordinateWindow _).mpr ?_, ?_⟩
    · simpa only [degree_eq_sum] using hm
    · ext i
      rfl


end NymanTaylor

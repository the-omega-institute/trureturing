/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/SkewPhaseChannel
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/SkewPhaseChannel
   mirror-E: none(waiver:kernel-checked-bloch-and-choi)
   anchors: []
   utility: none
   digest: The axial-skew Bloch map has a sharp complete-positivity region. -/

import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import D5.S3.Quantum.Information.ActualPureQubitGeometry
import D5.S3.QuantumChannels.DalySuperchannelMinimalExtension
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Quantum.AURICOmega.HopfTransport.SkewPhaseChannel

open Matrix Complex
open scoped ComplexOrder
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf.MatrixMap
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum (bloch)
open D5.S3.QuantumChannels.DalySuperchannelMinimalExtension (choiEquiv)

noncomputable section

private abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Ix := Fin 2 × Fin 2

private def cornerChoi (a b : ℝ) (z : ℂ) : Matrix Ix Ix ℂ :=
  fun i j => if i = j then
    if i.1 = i.2 then (a : ℂ) else (b : ℂ)
  else if i = (0, 0) ∧ j = (1, 1) then z
  else if i = (1, 1) ∧ j = (0, 0) then star z
  else 0

private def cornerVector (u s : ℂ) (i : Ix) : ℂ :=
  if i = (0, 0) then u else if i = (1, 1) then s else 0

private def middleVector (p i : Ix) : ℂ := if i = p then 1 else 0

private def outer (v : Ix → ℂ) : Matrix Ix Ix ℂ := vecMulVec v (star v)

private lemma corner_decomp (a b d : ℝ) (u : ℂ) (hu : u * star u = 1) :
    cornerChoi a b ((d : ℂ) * u) =
      ((a+d)/2) • outer (cornerVector u 1) +
      ((a-d)/2) • outer (cornerVector u (-1)) +
      b • outer (middleVector (0,1)) + b • outer (middleVector (1,0)) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  fin_cases i <;> fin_cases p <;> fin_cases j <;> fin_cases q <;>
    simp [cornerChoi, cornerVector, middleVector, outer, vecMulVec,
      Complex.real_smul, Complex.ofReal_div] <;>
    (try simp only [show (starRingEnd ℂ) u = star u from rfl]) <;>
    try (ring; done)
  all_goals (rw [hu]; ring)

private lemma corner_lower_form (a b d : ℝ) (u : ℂ) (hu : u * star u = 1) :
    star (cornerVector u (-1)) ⬝ᵥ
      (cornerChoi a b ((d : ℂ) * u) *ᵥ cornerVector u (-1)) =
    2 * ((a : ℂ) - d) := by
  simp [cornerChoi, cornerVector, dotProduct, mulVec, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  simp only [show (starRingEnd ℂ) u = star u from rfl]
  linear_combination (a - 2*d : ℂ) * hu

private lemma corner_psd (a b d : ℝ) (u : ℂ)
    (hd : 0 ≤ d) (hu : u * star u = 1) :
    (cornerChoi a b ((d : ℂ) * u)).PosSemidef ↔ 0 ≤ b ∧ d ≤ a := by
  constructor
  · intro h
    have hb := h.diag_nonneg (i := (0,1))
    have ha := h.dotProduct_mulVec_nonneg (cornerVector u (-1))
    rw [corner_lower_form a b d u hu] at ha
    constructor
    · simpa [cornerChoi, Complex.nonneg_iff] using hb
    · have hr := (Complex.nonneg_iff.mp ha).1
      simp at hr
      linarith
  · rintro ⟨hb, ha⟩
    rw [corner_decomp a b d u hu]
    have hp : 0 ≤ (a+d)/2 := by linarith
    have hm : 0 ≤ (a-d)/2 := by linarith
    exact ((((posSemidef_vecMulVec_self_star _).smul hp).add
      ((posSemidef_vecMulVec_self_star _).smul hm)).add
      ((posSemidef_vecMulVec_self_star _).smul hb)).add
      ((posSemidef_vecMulVec_self_star _).smul hb)

private def skewCorner (c w : ℝ) : Matrix Ix Ix ℂ :=
  cornerChoi ((1+c)/2) ((1-c)/2) ((c : ℂ) - (w : ℂ)*I)

/-- The trace-preserving qubit map with radial Bloch factor c and skew coefficient w
about the third Bloch axis. -/
def skewMap (c w : ℝ) : MatrixMap (Fin 2) (Fin 2) ℂ :=
  of_choi_matrix (skewCorner c w)

private lemma choi_skewMap (c w : ℝ) : (skewMap c w).choi_matrix = skewCorner c w := by
  -- The existing equivalence indexes input first, whereas MatrixMap indexes output first.
  let inputFirst := (skewCorner c w).submatrix Prod.swap Prod.swap
  have h := (choiEquiv (Fin 2) (Fin 2)).apply_symm_apply inputFirst
  ext ⟨i,p⟩ ⟨j,q⟩
  exact congrArg (fun J : Matrix Ix Ix ℂ => J (p,i) (q,j)) h

private lemma skew_psd_iff (c w : ℝ) :
    (skewCorner c w).PosSemidef ↔
      -1/3 ≤ c ∧ c ≤ 1 ∧ 4*w^2 ≤ (1-c)*(1+3*c) := by
  let d := Real.sqrt (c^2+w^2)
  let z : ℂ := (c : ℂ) - (w : ℂ)*I
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hsq : d^2 = c^2+w^2 := Real.sq_sqrt (by positivity)
  have hz : z * star z = ((d^2 : ℝ) : ℂ) := by
    apply Complex.ext <;> (simp [z, hsq, pow_two, Complex.mul_re, Complex.mul_im]; try ring)
  let u := if d = 0 then (1 : ℂ) else z / (d : ℂ)
  have hdu : (d : ℂ) * u = z := by
    by_cases h : d = 0
    · have hsum : c^2+w^2 = 0 := by simpa [h] using hsq.symm
      have hc : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg w]
      have hw : w = 0 := by nlinarith [sq_nonneg c, sq_nonneg w]
      simp [u, h, z, hc, hw]
    · have h' : (d : ℂ) ≠ 0 := by exact_mod_cast h
      simp [u, h, mul_div_cancel₀, h']
  have hu : u * star u = 1 := by
    by_cases h : d = 0
    · simp [u,h]
    · have h' : (d : ℂ) ≠ 0 := by exact_mod_cast h
      simp [u, h, div_mul_div_comm]
      change z * star z / ((d : ℂ) * (d : ℂ)) = 1
      rw [hz]
      push_cast
      rw [pow_two, div_self (mul_ne_zero h' h')]
  change (cornerChoi ((1+c)/2) ((1-c)/2) z).PosSemidef ↔ _
  rw [← hdu, corner_psd _ _ _ _ hd hu]
  constructor
  · rintro ⟨hb, ha⟩
    have ha0 : 0 ≤ (1+c)/2 := hd.trans ha
    have hs : d^2 ≤ ((1+c)/2)^2 := by gcongr
    have hprod : 0 ≤ (1-c)*(1+3*c) := by nlinarith [sq_nonneg w]
    have hc : c ≤ 1 := by linarith
    have hl : -1/3 ≤ c := by
      by_cases he : c = 1
      · linarith
      · have hleft : 0 < 1-c := by grind
        exact (nonneg_of_mul_nonneg_right hprod hleft)
          |> fun hh => by linarith
    exact ⟨hl, hc, by nlinarith⟩
  · rintro ⟨hl, hc, hw⟩
    refine ⟨by linarith, ?_⟩
    have ha : 0 ≤ (1+c)/2 := by linarith
    have hs : d^2 ≤ ((1+c)/2)^2 := by nlinarith
    exact (sq_le_sq₀ hd ha).mp hs

private lemma skew_apply (c w : ℝ) (A : Qubit) :
    skewMap c w A =
      !![(((1+c)/2 : ℝ) : ℂ) * A 0 0 + (((1-c)/2 : ℝ) : ℂ) * A 1 1,
         ((c : ℂ) - (w : ℂ)*I) * A 0 1;
         ((c : ℂ) + (w : ℂ)*I) * A 1 0,
         (((1-c)/2 : ℝ) : ℂ) * A 0 0 + (((1+c)/2 : ℝ) : ℂ) * A 1 1] := by
  ext i j
  change ∑ x : Fin 2, ∑ y : Fin 2, A x y * skewCorner c w (i,x) (j,y) = _
  fin_cases i <;> fin_cases j <;>
    simp [skewCorner, cornerChoi, Fin.sum_univ_two] <;> ring

private lemma skew_trace (c w : ℝ) (A : Qubit) :
    (skewMap c w A).trace = A.trace := by
  rw [skew_apply]
  simp [Matrix.trace, Fin.sum_univ_two, Complex.ofReal_div]
  ring

private lemma skew_bloch (c w : ℝ) (A : Qubit) :
    bloch (skewMap c w A) =
      WithLp.toLp 2 ![c * (bloch A) 0 - w * (bloch A) 1,
        w * (bloch A) 0 + c * (bloch A) 1, c * (bloch A) 2] := by
  rw [skew_apply]
  ext i
  fin_cases i <;>
    simp [bloch, Complex.mul_re, Complex.mul_im, Complex.ofReal_div] <;> ring

private lemma skewMap_cp_iff (c w : ℝ) :
    (skewMap c w).IsCompletelyPositive ↔
      -1/3 ≤ c ∧ c ≤ 1 ∧ 4*w^2 ≤ (1-c)*(1+3*c) := by
  rw [choi_PSD_iff_CP_map, choi_skewMap, skew_psd_iff]

/-- The two-dimensional corner of the Choi matrix gives the exact complete-positivity
threshold, including the boundary. The same map preserves trace and acts on the
existing Bloch coordinates by radial scaling plus the third-axis skew. -/
theorem skewMap_spec (c w : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ((skewMap c w).IsCompletelyPositive ↔
      -1/3 ≤ c ∧ c ≤ 1 ∧ 4*w^2 ≤ (1-c)*(1+3*c)) ∧
    (skewMap c w A).trace = A.trace ∧
    bloch (skewMap c w A) =
      WithLp.toLp 2 ![c * (bloch A) 0 - w * (bloch A) 1,
        w * (bloch A) 0 + c * (bloch A) 1, c * (bloch A) 2] :=
  ⟨skewMap_cp_iff c w, skew_trace c w A, skew_bloch c w A⟩

end
end D5.S3.Quantum.AURICOmega.HopfTransport.SkewPhaseChannel

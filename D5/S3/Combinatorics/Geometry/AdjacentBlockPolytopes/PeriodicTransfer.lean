/- GID: D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each residue of a repeated capacity word has a rational edge-length series. -/

import D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.WordTransfer
import D5.S1.Recurrence.FiniteTransferSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Expand

/-! Length series for each residue of a periodic capacity word. -/

set_option autoImplicit false

open scoped BigOperators
open Matrix PowerSeries
open D5.S1.Recurrence.FiniteTransferSeries (walks walks_resolvent)

namespace D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes

variable {a H p : ℕ}

/-- A prefix consisting of k full periods followed by r edges. -/
def periodicWord (period : List ℕ) (r k : ℕ) : List ℕ :=
  (List.replicate k period).flatten ++ period.take r

private theorem periodic_product (period : List ℕ) (r k : ℕ) :
    wordProduct a H (periodicWord period r k) =
      wordProduct a H period ^ k * wordProduct a H (period.take r) := by
  rw [periodicWord, wordProduct_append]
  simp only [wordProduct, List.map_flatten, List.map_replicate, List.prod_flatten,
    List.prod_replicate]

private abbrev State (H : ℕ) := Fin (H + 1)

private def periodMatrix (a H : ℕ) (cs : List ℕ) : Matrix (State H) (State H) ℚ :=
  (Nat.castRingHom ℚ).mapMatrix (wordProduct a H cs)

private theorem period_matrix_word (period : List ℕ) (r k : ℕ) :
    periodMatrix a H (periodicWord period r k) =
      periodMatrix a H period ^ k * periodMatrix a H (period.take r) := by
  simp only [periodMatrix, periodic_product, map_mul, map_pow]

noncomputable def pencil (M : Matrix (State H) (State H) ℚ) :
    Matrix (State H) (State H) (Polynomial ℚ) :=
  1 - (Polynomial.X : Polynomial ℚ) • M.map Polynomial.C

/-- The common polynomial denominator in the edge-length variable. -/
noncomputable def periodDenominator (a H : ℕ) (period : List ℕ) : Polynomial ℚ :=
  Polynomial.expand ℚ period.length (pencil (periodMatrix a H period)).det

def scalarSeries (M : Matrix (State H) (State H) ℚ) (u v : State H → ℚ) :
    PowerSeries ℚ :=
  mk fun k => dotProduct u ((M ^ k).mulVec v)

theorem scalarSeries_numerator (M : Matrix (State H) (State H) ℚ)
    (u v : State H → ℚ) :
    let A := pencil M
    A.det.coeff 0 = 1 ∧
      (A.det : PowerSeries ℚ) * scalarSeries M u v =
        (↑(dotProduct (Polynomial.C ∘ u) (A.adjugate.mulVec (Polynomial.C ∘ v))) :
          PowerSeries ℚ) := by
  have h := walks_resolvent M u v
  dsimp only at h ⊢
  have hw : walks M u v = X * scalarSeries M u v := by
    ext (_ | k)
    · simp [walks]
    · rw [coeff_succ_X_mul]
      simp [walks, scalarSeries]
  refine ⟨h.1, mul_left_cancel₀ X_ne_zero ?_⟩
  have hn := h.2.2
  change ((pencil M).det : PowerSeries ℚ) * walks M u v = _ at hn
  rw [hw, mul_left_comm] at hn
  simpa only [pencil, Polynomial.coe_mul, Polynomial.coe_X] using hn

private theorem expand_polynomial (hp : p ≠ 0) (f : Polynomial ℚ) :
    PowerSeries.expand p hp (f : PowerSeries ℚ) =
      (Polynomial.expand ℚ p f : PowerSeries ℚ) := by
  ext k
  simp only [PowerSeries.coeff_expand, Polynomial.coeff_coe,
    Polynomial.coeff_expand (Nat.pos_of_ne_zero hp)]

private def periodObservation (a H : ℕ) (period : List ℕ) (r : Fin period.length)
    (u v : State H → State H → ℚ) : PowerSeries ℚ :=
  ∑ i, scalarSeries (periodMatrix a H period) (u i)
    ((periodMatrix a H (period.take r.val)).mulVec (v i))

private noncomputable def residueObservation (a H : ℕ) (period : List ℕ) (r : Fin period.length)
    (u v : State H → State H → ℚ) : PowerSeries ℚ :=
  X ^ r.val * PowerSeries.expand period.length (Nat.ne_zero_of_lt r.isLt)
    (periodObservation a H period r u v)

private theorem residue_coeff (period : List ℕ) (r : Fin period.length)
    (u v : State H → State H → ℚ) (k : ℕ) :
    coeff (period.length * k + r.val) (residueObservation a H period r u v) =
      ∑ i, dotProduct (u i) ((periodMatrix a H (periodicWord period r.val k)).mulVec (v i)) := by
  simp only [residueObservation, coeff_X_pow_mul, coeff_expand_mul, periodObservation,
    map_sum, scalarSeries, coeff_mk, period_matrix_word, Matrix.mulVec_mulVec]

private theorem residue_coeff_other (period : List ℕ) (r : Fin period.length)
    (u v : State H → State H → ℚ) {d : ℕ}
    (hd : ∀ k, d ≠ period.length * k + r.val) :
    coeff d (residueObservation a H period r u v) = 0 := by
  rw [residueObservation, coeff_X_pow_mul']
  split_ifs with h
  · apply coeff_expand_of_not_dvd
    rintro ⟨k, hk⟩
    exact hd k (by omega)
  · rfl

private theorem residue_numerator (period : List ℕ) (r : Fin period.length)
    (u v : State H → State H → ℚ) :
    (periodDenominator a H period).coeff 0 = 1 ∧
      ∃ N : Polynomial ℚ, (periodDenominator a H period : PowerSeries ℚ) *
        residueObservation a H period r u v = (N : PowerSeries ℚ) := by
  let M := periodMatrix a H period
  let P := periodMatrix a H (period.take r.val)
  let hp := Nat.ne_zero_of_lt r.isLt
  let A := pencil M
  let N : Polynomial ℚ := ∑ i, dotProduct (Polynomial.C ∘ u i)
    (A.adjugate.mulVec (Polynomial.C ∘ P.mulVec (v i)))
  have hN : (A.det : PowerSeries ℚ) * periodObservation a H period r u v =
      (N : PowerSeries ℚ) := by
    change (A.det : PowerSeries ℚ) * (∑ i, scalarSeries M (u i) (P.mulVec (v i))) =
      Polynomial.coeToPowerSeries.ringHom (∑ i, dotProduct (Polynomial.C ∘ u i)
        (A.adjugate.mulVec (Polynomial.C ∘ P.mulVec (v i))))
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (scalarSeries_numerator M (u i) (P.mulVec (v i))).2
  refine ⟨?_, ⟨Polynomial.X ^ r.val * Polynomial.expand ℚ period.length N, ?_⟩⟩
  · simp [periodDenominator, Polynomial.coeff_expand (Nat.pos_of_ne_zero hp),
      (scalarSeries_numerator M (u 0) (v 0)).1, M]
  · have h := congrArg (PowerSeries.expand period.length hp) hN
    rw [map_mul, expand_polynomial, expand_polynomial] at h
    rw [residueObservation, mul_left_comm, periodDenominator, h, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_X]

private def pathStart (a H : ℕ) (i : State H) : State H → ℚ :=
  Pi.single i (initialWeight a H i : ℚ)

private def pathEnd (_i : State H) : State H → ℚ := fun _ => 1

private def cycleEnd (i : State H) : State H → ℚ := Pi.single i 1

noncomputable def clip (minEdges : ℕ) (S : PowerSeries ℚ) : PowerSeries ℚ :=
  S - (S.trunc minEdges : PowerSeries ℚ)

theorem coeff_clip (minEdges d : ℕ) (S : PowerSeries ℚ) :
    coeff d (clip minEdges S) = if d < minEdges then 0 else coeff d S := by
  simp only [clip, map_sub, Polynomial.coeff_coe, coeff_trunc]
  split_ifs <;> simp

theorem clip_numerator (D : Polynomial ℚ) (minEdges : ℕ) (S : PowerSeries ℚ)
    (h : ∃ N : Polynomial ℚ, (D : PowerSeries ℚ) * S = (N : PowerSeries ℚ)) :
    ∃ N : Polynomial ℚ, (D : PowerSeries ℚ) * clip minEdges S = (N : PowerSeries ℚ) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N - D * S.trunc minEdges, ?_⟩
  rw [clip, mul_sub, hN, Polynomial.coe_sub, Polynomial.coe_mul]

/-- Edge-length series for paths in the specified residue, excluding paths without edges. -/
noncomputable def pathResidueSeries (a H : ℕ) (period : List ℕ)
    (r : Fin period.length) : PowerSeries ℚ :=
  clip 1 (residueObservation a H period r (pathStart a H) pathEnd)

/-- Edge-length series for labeled cyclic prefixes, excluding lengths below three. -/
noncomputable def cycleResidueSeries (a H : ℕ) (period : List ℕ)
    (r : Fin period.length) : PowerSeries ℚ :=
  clip 3 (residueObservation a H period r cycleEnd cycleEnd)

/-- Both residue series have the period determinant as a common denominator. -/
theorem periodic_residue_rational (period : List ℕ) (r : Fin period.length) :
    let D := periodDenominator a H period
    D.coeff 0 = 1 ∧
      (∃ N : Polynomial ℚ,
        (D : PowerSeries ℚ) * pathResidueSeries a H period r = (N : PowerSeries ℚ)) ∧
      ∃ N : Polynomial ℚ,
        (D : PowerSeries ℚ) * cycleResidueSeries a H period r = (N : PowerSeries ℚ) := by
  have hp := residue_numerator (a := a) period r (pathStart a H) pathEnd
  have hc := residue_numerator (a := a) (H := H) period r cycleEnd cycleEnd
  exact ⟨hp.1, clip_numerator _ _ _ hp.2, clip_numerator _ _ _ hc.2⟩

/-- At admissible lengths the path residue coefficient evaluates the ordered path count. -/
theorem coeff_pathResidue (period : List ℕ) (r : Fin period.length) (k : ℕ) :
    coeff (period.length * k + r.val) (pathResidueSeries a H period r) =
      if 1 ≤ period.length * k + r.val then
        ((initialWeight a H ᵥ* wordProduct a H (periodicWord period r.val k) ⬝ᵥ
          (fun _ => 1) : ℕ) : ℚ) else 0 := by
  rw [pathResidueSeries, coeff_clip]
  by_cases h : period.length * k + r.val < 1
  · simp [h, Nat.not_le_of_gt h]
  · rw [ite_eq_right h, ite_eq_left (Nat.le_of_not_gt h), residue_coeff]
    let M := wordProduct a H (periodicWord period r.val k)
    change (∑ i, dotProduct (pathStart a H i)
      (((Nat.castRingHom ℚ).mapMatrix M).mulVec (pathEnd i))) =
      ↑((initialWeight a H ᵥ* M) ⬝ᵥ fun _ => 1)
    rw [← Matrix.dotProduct_mulVec]
    simp only [pathStart, single_dotProduct]
    simp [pathEnd, Matrix.mulVec, dotProduct, Nat.cast_sum, Nat.cast_mul]

/-- At admissible lengths the cycle residue coefficient evaluates the labeled cycle count. -/
theorem coeff_cycleResidue (period : List ℕ) (r : Fin period.length) (k : ℕ) :
    coeff (period.length * k + r.val) (cycleResidueSeries a H period r) =
      if 3 ≤ period.length * k + r.val then
        (trace (wordProduct a H (periodicWord period r.val k)) : ℕ) else 0 := by
  rw [cycleResidueSeries, coeff_clip]
  by_cases h : period.length * k + r.val < 3
  · simp [h, Nat.not_le_of_gt h]
  · rw [ite_eq_right h, ite_eq_left (Nat.le_of_not_gt h), residue_coeff]
    simp [cycleEnd, Matrix.mulVec_single, Matrix.trace, periodMatrix, Nat.cast_sum]

/-- Each residue series vanishes away from the corresponding arithmetic progression. -/
theorem coeff_periodicResidue_other (period : List ℕ) (r : Fin period.length) {d : ℕ}
    (hd : ∀ k, d ≠ period.length * k + r.val) :
    coeff d (pathResidueSeries a H period r) = 0 ∧
      coeff d (cycleResidueSeries a H period r) = 0 := by
  simp [pathResidueSeries, cycleResidueSeries, coeff_clip, residue_coeff_other _ _ _ _ hd]

/-- The actual ordered path and cycle word observations in a residue have rational
edge-length series. The coefficient formula includes the minimum admissible length. -/
theorem periodic_wordSeries_rational (period : List ℕ) (r : Fin period.length) :
    let D := periodDenominator a H period
    D.coeff 0 = 1 ∧
      (∃ N : Polynomial ℚ, (D : PowerSeries ℚ) * PowerSeries.mk
        (fun d => if d % period.length = r.val ∧ 1 ≤ d then
          ((initialWeight a H ᵥ* wordProduct a H
            (periodicWord period r.val (d / period.length)) ⬝ᵥ
              (fun _ => 1) : ℕ) : ℚ) else 0) = N) ∧
      ∃ N : Polynomial ℚ, (D : PowerSeries ℚ) * PowerSeries.mk
        (fun d => if d % period.length = r.val ∧ 3 ≤ d then
          ((trace (wordProduct a H (periodicWord period r.val (d / period.length))) : ℕ) : ℚ)
          else 0) = N := by
  have hp : pathResidueSeries a H period r = PowerSeries.mk
      (fun d => if d % period.length = r.val ∧ 1 ≤ d then
        ((initialWeight a H ᵥ* wordProduct a H
          (periodicWord period r.val (d / period.length)) ⬝ᵥ
            (fun _ => 1) : ℕ) : ℚ) else 0) := by
    ext d
    rw [coeff_mk]
    by_cases h : d % period.length = r.val
    · have hd : d = period.length * (d / period.length) + r.val := by
        have := Nat.mod_add_div d period.length
        omega
      nth_rw 1 [hd]
      rw [coeff_pathResidue]
      simp [h, ← hd]
    · have hd : ∀ k, d ≠ period.length * k + r.val := by
        intro k hk
        apply h
        rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      rw [(coeff_periodicResidue_other period r hd).1]
      simp [h]
  have hc : cycleResidueSeries a H period r = PowerSeries.mk
      (fun d => if d % period.length = r.val ∧ 3 ≤ d then
        ((trace (wordProduct a H (periodicWord period r.val (d / period.length))) : ℕ) : ℚ)
        else 0) := by
    ext d
    rw [coeff_mk]
    by_cases h : d % period.length = r.val
    · have hd : d = period.length * (d / period.length) + r.val := by
        have := Nat.mod_add_div d period.length
        omega
      nth_rw 1 [hd]
      rw [coeff_cycleResidue]
      simp [h, ← hd]
    · have hd : ∀ k, d ≠ period.length * k + r.val := by
        intro k hk
        apply h
        rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      rw [(coeff_periodicResidue_other period r hd).2]
      simp [h]
  simpa only [← hp, ← hc] using periodic_residue_rational (a := a) (H := H) period r

end D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes

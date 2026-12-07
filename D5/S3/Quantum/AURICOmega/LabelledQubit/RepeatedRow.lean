/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/RepeatedRow
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/RepeatedRow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Repeating a critical labelled row drives its occupied component to its pole at a uniform geometric rate. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.Dynamics
import Mathlib.Analysis.SpecificLimits.Basic

namespace D5.S3.Quantum.AURICOmega.LabelledQubit
open Filter Topology

private theorem gain (j : Row) {q : Population} (h : physical q) :
    q j * (1 - q j) / 2 ≤ beat j q j - q j := by
  have ha := h.1 j
  have hr := h.2
  have hij : q j ≤ radiusSq q := Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ j)
  have hs : 8 * dampedSq j q = radiusSq q + 7 * q j := by
    fin_cases j <;> simp [dampedSq, radiusSq, attenuation, Fin.sum_univ_three] <;> ring
  have hb : 0 ≤ dampedSq j q := by linarith
  have hu : dampedSq j q ≤ 1 := by linarith
  have hcomp : (1 - q j) / 2 * (1 + dampedSq j q)^2 ≤
      (1 - dampedSq j q) * (3 + dampedSq j q) := by
    calc
      _ ≤ (1 - q j) / 2 * 4 := by
        gcongr
        · linarith
        · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 3 + dampedSq j q by linarith)]
      _ ≤ (1 - dampedSq j q) * 3 := by linarith
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) hb]
  have hd : 0 < (1 + dampedSq j q)^2 := sq_pos_of_pos (by linarith)
  unfold beat
  simp [attenuation]
  rw [le_sub_iff_add_le, le_div_iff₀ hd]
  nlinarith only [mul_le_mul_of_nonneg_left hcomp ha]

/-- A common run length works for every incident physical state with the same
positive lower bound on the retained coordinate. The coordinates are squared. -/
theorem repeat_deficit (j : Row) {q : Population} (h : physical q) (t : ℕ) :
    0 ≤ 1 - orbit (fun _ => j) q t j ∧
    1 - orbit (fun _ => j) q t j ≤ (1 - q j) * (1 - q j / 2)^t := by
  let Q := orbit (fun _ => j) q
  have hp (k : ℕ) : physical (Q k) := (orbit_physical_support _ h k).1
  have hu (k : ℕ) : Q k j ≤ 1 :=
    le_trans (Finset.single_le_sum (fun i _ => (hp k).1 i) (Finset.mem_univ j)) (hp k).2
  have inc (k : ℕ) : Q k j ≤ Q (k+1) j := by
    have a := gain j (hp k)
    change Q k j ≤ beat j (Q k) j
    nlinarith [mul_nonneg ((hp k).1 j) (sub_nonneg.mpr (hu k))]
  have hm : Monotone (fun k => Q k j) := monotone_nat_of_le_succ inc
  have hqj : q j ≤ 1 := hu 0
  refine ⟨sub_nonneg.mpr (hu t), ?_⟩
  change 1 - Q t j ≤ _
  induction t with
  | zero => simp [Q, orbit]
  | succ t ih =>
    have a := gain j (hp t)
    change 1 - beat j (Q t) j ≤ _
    have hle : q j ≤ Q t j := hm (Nat.zero_le t)
    calc
      _ ≤ (1 - Q t j) * (1 - q j / 2) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hu t))]
      _ ≤ _ := by
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ih (by linarith)

/-- Repeating the selected row from any preparation occupying it converges
to the corresponding pole in squared axial population. -/
theorem repeat_tendsto_pole (j : Row) {q : Population} (h : physical q) (ha : 0 < q j) :
    Tendsto (fun t => orbit (fun _ => j) q t j) atTop (𝓝 1) := by
  have hu : q j ≤ 1 :=
    le_trans (Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ j)) h.2
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 1 - q j / 2 by linarith) (show 1 - q j / 2 < 1 by linarith)
  have hzero : Tendsto (fun t => 1 - orbit (fun _ => j) q t j) atTop (𝓝 0) := by
    apply squeeze_zero (fun t => (repeat_deficit j h t).1) (fun t => (repeat_deficit j h t).2)
    simpa using (hz.const_mul (1 - q j))
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hzero

end D5.S3.Quantum.AURICOmega.LabelledQubit

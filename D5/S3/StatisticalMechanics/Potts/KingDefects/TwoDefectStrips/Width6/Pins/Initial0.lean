/- GID: D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Pins/Initial0
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Pins/Initial0
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/StatisticalMechanics/Potts/KingDefects/HardinA229753.result; premises=D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Certificate.transition_counts,D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Forward.structural_certificate
   digest: Coordinate certificates for the width-six transfer. -/
/-
admission_basis: open-problem-resolution (#30655; Proved)
escape_witness: none (consumed helpers on the live path of HardinA229753.result)
certificate: proof_shape=content; consumers=Width6.Forward.structural_certificate
initial_count: proof_shape=content; consumers=certificate,Width6.Pins.Initial1.certificate
-/
import D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
import D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
import Mathlib.Data.Nat.Digits.Lemmas
import D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.TableBridge
/-! Finite coordinate identities for exact-budget transfer. -/
open scoped BigOperators
namespace D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Pins.Initial0
open D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
open D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.TableBridge

private def horizontalCost (r : Row) : ℕ :=
    (if r 0 = r 1 then 1 else 0) + (if r 1 = r 2 then 1 else 0) +
    (if r 2 = r 3 then 1 else 0) + (if r 3 = r 4 then 1 else 0) +
    (if r 4 = r 5 then 1 else 0)

private theorem horizontal_eq (r : Row) : horizontalCost r = bondDefects horizontal r r := by
  symm
  unfold horizontalCost
  unfold bondDefects
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  unfold horizontal D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229584StripData.horizontal
  rw [Finset.sum_image]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero]
    change (if r 0 = r 1 then 1 else 0) +
      ((if r 1 = r 2 then 1 else 0) + ((if r 2 = r 3 then 1 else 0) +
        ((if r 3 = r 4 then 1 else 0) + (if r 4 = r 5 then 1 else 0)))) = _
    ac_rfl
  · intro a _ b _ h
    exact Fin.castSucc_injective _ (congrArg Prod.fst h)

private def labels : List (Fin 96) :=
  (List.ofFn (fun i : Fin (4 ^ 6) => finFunctionFinEquiv.symm i)).filterMap
    (fun r : Row =>
      if horizontalCost r ≤ 2 then
        some (cl r (2 - horizontalCost r)) else none)

private theorem get_initial (s : Fin 96) :
    (∑ r : Row, if bondDefects horizontal r r ≤ 2 ∧
      cl r (2 - bondDefects horizontal r r) = s then (1 : ℤ) else 0) =
      (labels.count s : ℤ) := by
  have counts := count_successors
    (fun r : Row => bondDefects horizontal r r ≤ 2)
    (fun r : Row => cl r (2 - bondDefects horizontal r r)) s
  unfold labels
  simp only [horizontal_eq]
  rw [← (List.perm_insertionSort (· ≤ ·) _).count_eq s]
  have castCounts := congrArg (fun n : ℕ => (n : ℤ)) counts
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using castCounts.symm


private theorem encode_eq_sum (b : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    Nat.ofDigits b (List.ofFn f) = ∑ j, f j * b ^ j.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one]
    apply congrArg (f 0 + ·)
    apply Finset.sum_congr rfl
    intro j _
    simp [pow_succ, Nat.mul_left_comm, Nat.mul_comm]

private theorem sum_labels {n : ℕ} (xs : List (Fin n)) (w : Fin n → ℕ) :
    (xs.map w).sum = ∑ j, xs.count j * w j := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.count_cons, beq_iff_eq, Nat.add_mul, Finset.sum_add_distrib]
    have hs : (∑ j : Fin n, (if i = j then 1 else 0) * w j) = w i := by
      simp
    rw [hs, Nat.add_comm]

private def radix := 4097

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem packed_initial :
    (labels.map (fun s => radix ^ s.val)).sum =
      Nat.ofDigits radix (List.ofFn (fun s : Fin 96 => (initial s).toNat)) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem count_bound (s : Fin 96) : labels.count s < radix := by
  have hlen : labels.length ≤ 4 ^ 6 := by
    unfold labels
    exact (List.length_filterMap_le _ _).trans_eq List.length_ofFn
  exact (List.count_le_length.trans hlen).trans_lt (by decide)

private theorem initial_bounds : ∀ s : Fin 96, 0 ≤ initial s ∧ (initial s).toNat < radix := by
  decide +kernel

private theorem counts_eq_initial (s : Fin 96) : (labels.count s : ℤ) = initial s := by
  let counts := List.ofFn (fun j : Fin 96 => labels.count j)
  let expected := List.ofFn (fun j : Fin 96 => (initial j).toNat)
  have h : Nat.ofDigits radix counts = Nat.ofDigits radix expected := by
    change Nat.ofDigits radix (List.ofFn (fun j : Fin 96 => labels.count j)) = _
    rw [encode_eq_sum, ← sum_labels]
    exact packed_initial
  have all : counts = expected := by
    apply Nat.ofDigits_inj_of_len_eq (show 1 < radix by decide)
    · simp only [counts, expected, List.length_ofFn]
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact count_bound j
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact (initial_bounds j).2
    · exact h
  have hfun : (fun j : Fin 96 => labels.count j) = fun j => (initial j).toNat :=
    List.ofFn_injective (show List.ofFn _ = List.ofFn _ from all)
  have at_s := congrFun hfun s
  exact (congrArg (fun n : ℕ => (n : ℤ)) at_s).trans (Int.toNat_of_nonneg (initial_bounds s).1)

theorem initial_count (s : Fin 96) :
    (∑ r : Row, if bondDefects horizontal r r ≤ 2 ∧
      cl r (2 - bondDefects horizontal r r) = s then (1 : ℤ) else 0) = initial s :=
  (get_initial s).trans (counts_eq_initial s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate : ∀ s : Fin 12,
    (∑ r : Row, if bondDefects horizontal r r ≤ 2 ∧
      cl r (2 - bondDefects horizontal r r) = (⟨0+s.val, by omega⟩ : Fin 96) then (1 : ℤ) else 0) = initial (⟨0+s.val, by omega⟩ : Fin 96) := by
  intro s
  exact D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Pins.Initial0.initial_count _

end D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Pins.Initial0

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

private theorem horizontal_eq (r : Row) : horizontalCost r = bondDefects horizontal r r :=
  (horizontal_eq_sum_adjacent r).symm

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

private def initialWeight (r : Row) : ℕ :=
  if horizontalCost r ≤ 2 then radix ^ (cl r (2 - horizontalCost r)).val else 0

private theorem sum_filterMap_weight {α β : Type} (xs : List α) (label : α → Option β)
    (weight : β → ℕ) :
    ((xs.filterMap label).map weight).sum =
      (xs.map (fun x => (label x).elim 0 weight)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : label x <;> simp [h, ih]

private theorem sum_ofFn {n : ℕ} (f : Fin n → ℕ) : (List.ofFn f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private theorem listed_weight :
    (labels.map (fun s => radix ^ s.val)).sum = ∑ r : Row, initialWeight r := by
  rw [labels, sum_filterMap_weight]
  simp only [List.map_ofFn, Function.comp_def]
  rw [show (fun i : Fin (4 ^ 6) =>
      (if horizontalCost (finFunctionFinEquiv.symm i) ≤ 2 then
        some (cl (finFunctionFinEquiv.symm i) (2 - horizontalCost (finFunctionFinEquiv.symm i)))
        else none).elim 0 (fun s : Fin 96 => radix ^ s.val)) =
      (fun i => initialWeight (finFunctionFinEquiv.symm i)) by
    funext i
    unfold initialWeight
    split <;> simp_all]
  rw [sum_ofFn]
  exact finFunctionFinEquiv.symm.sum_comp initialWeight

private theorem initialWeight_relabel (e : Equiv.Perm (Fin 4)) (r : Row) :
    initialWeight (e ∘ r) = initialWeight r := by
  have cost : horizontalCost (e ∘ r) = horizontalCost r := by
    simp only [horizontalCost, Function.comp_apply, e.injective.eq_iff]
  have label : cl (e ∘ r) (2 - horizontalCost r) = cl r (2 - horizontalCost r) := by
    simp only [cl, Function.comp_apply, e.injective.eq_iff]
  simp only [initialWeight, cost, label]

set_option maxRecDepth 10000 in
private theorem initialWeight_sum :
    (∑ r : Row, initialWeight r) = 4 * ∑ t : Fin 5 → Fin 4, initialWeight (Fin.cons 0 t) := by
  let cons := Fin.consEquiv (fun _ : Fin 6 => Fin 4)
  rw [← cons.sum_comp initialWeight, Fintype.sum_prod_type]
  have fiber (a : Fin 4) :
      (∑ t : Fin 5 → Fin 4, initialWeight (Fin.cons a t)) =
        ∑ t : Fin 5 → Fin 4, initialWeight (Fin.cons 0 t) := by
    let e := Equiv.swap a 0
    let tails := Equiv.arrowCongr (Equiv.refl (Fin 5)) e
    calc
      _ = ∑ t : Fin 5 → Fin 4, initialWeight (e ∘ Fin.cons a t) :=
        Finset.sum_congr rfl (fun t _ => (initialWeight_relabel e _).symm)
      _ = ∑ t : Fin 5 → Fin 4, initialWeight (Fin.cons 0 (tails t)) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Fin.comp_cons]
        simp only [e, Equiv.swap_apply_left]
        rfl
      _ = _ := tails.sum_comp (fun t => initialWeight (Fin.cons 0 t))
  change (∑ a : Fin 4, ∑ t : Fin 5 → Fin 4, initialWeight (Fin.cons a t)) = _
  simp_rw [fiber]
  simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem packed_initial :
    (labels.map (fun s => radix ^ s.val)).sum =
      Nat.ofDigits radix (List.ofFn (fun s : Fin 96 => (initial s).toNat)) := by
  rw [listed_weight, initialWeight_sum]
  have hnormal :
      4 * (List.ofFn (fun i : Fin (4 ^ 5) =>
        initialWeight (Fin.cons 0 (finFunctionFinEquiv.symm i)))).sum =
        Nat.ofDigits radix (List.ofFn (fun s : Fin 96 => (initial s).toNat)) := by
    decide +kernel
  rw [sum_ofFn, finFunctionFinEquiv.symm.sum_comp (fun t => initialWeight (Fin.cons 0 t))] at hnormal
  exact hnormal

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

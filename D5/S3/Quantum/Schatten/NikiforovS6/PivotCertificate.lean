/- GID: D5/S3/Quantum/Schatten/NikiforovS6/PivotCertificate
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/PivotCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Polynomial integer pivots certify the actual real signature. -/

import D5.S3.QuadraticForms.ActualSignature

/-! Integer certificates for the signature of a real symmetric matrix. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

open Matrix
open D5.S3.QuadraticForms.ActualSignature

/-- Indices of successive principal pivots in their current residual matrices. -/
inductive Pivot where
  | one (i : ℕ)
  | two (i j : ℕ)

/-- Replay the polynomial pivot recurrence over integers. -/
def pivotSignature : (n : ℕ) → Mat ℤ n → List Pivot → Option ℤ
  | 0, _, _ => some 0
  | n + 1, A, .one i :: rest =>
    if hi : i < n + 1 then
      let k : Fin (n + 1) := ⟨i, hi⟩
      let a := A k k
      if a = 0 then none
      else (pivotSignature n (residualOne A k) rest).map (fun z => z + if 0 < a then 1 else -1)
    else none
  | n + 2, A, .two i j :: rest =>
    if hi : i < n + 2 then
      if hj : j < n + 1 then
        let k : Fin (n + 2) := ⟨i, hi⟩
        let l : Fin (n + 1) := ⟨j, hj⟩
        if (List.finRange (n + 2)).all (fun x => A x x == 0) && A k (k.succAbove l) != 0 then
          pivotSignature n (residualTwo A k l) rest
        else none
      else none
    else none
  | _, _, _ => none

private theorem residual_one_cast {n : ℕ} (A : Mat ℤ (n + 1)) (i : Fin (n + 1)) :
    (residualOne A i).map (Int.castRingHom ℝ) =
      residualOne (A.map (Int.castRingHom ℝ)) i := by
  ext r s
  simp [residualOne]

private theorem residual_two_cast {n : ℕ} (A : Mat ℤ (n + 2)) (i : Fin (n + 2))
    (j : Fin (n + 1)) :
    (residualTwo A i j).map (Int.castRingHom ℝ) =
      residualTwo (A.map (Int.castRingHom ℝ)) i j := by
  ext r s
  simp [residualTwo]

private theorem pivot_signature_realizes (n : ℕ) (A : Mat ℤ n) (p : List Pivot) (z : ℤ)
    (h : pivotSignature n A p = some z) :
    Realizes n (A.map (Int.castRingHom ℝ)) z := by
  induction n using Nat.strong_induction_on generalizing z p with
  | h n ih =>
    cases n with
    | zero =>
      simpa [pivotSignature, Realizes, eq_comm] using h
    | succ n =>
      cases p with
      | nil => cases n <;> simp [pivotSignature] at h
      | cons step rest =>
        cases step with
        | one i =>
          by_cases hi : i < n + 1
          · let k : Fin (n + 1) := ⟨i, hi⟩
            have hh : pivotSignature (n + 1) A (.one i :: rest) =
                if A k k = 0 then none else
                  (pivotSignature n (residualOne A k) rest).map
                    (fun z => z + if 0 < A k k then 1 else -1) := by
              cases n <;> simp [pivotSignature, hi, k]
            rw [hh] at h
            by_cases ha : A k k = 0
            · simp [ha] at h
            · simp only [ha, if_false] at h
              cases hp : pivotSignature n (residualOne A k) rest with
              | none => simp [hp] at h
              | some w =>
                have hrec := ih n (Nat.lt_succ_self n) (residualOne A k) rest w hp
                rw [residual_one_cast] at hrec
                simp only [hp, Option.map_some, Option.some.injEq] at h
                rw [Realizes.eq_def]
                refine Or.inr (Or.inl ⟨k, ?_⟩)
                rcases lt_or_gt_of_ne ha with hn | hpos
                · have hnp : ¬ 0 < A k k := not_lt.mpr hn.le
                  simp only [if_neg hnp] at h
                  exact Or.inr ⟨by simpa using hn, by rwa [show z + 1 = w by omega]⟩
                · simp only [if_pos hpos] at h
                  exact Or.inl ⟨by simpa using hpos, by rwa [show z - 1 = w by omega]⟩
          · cases n <;> simp [pivotSignature, hi] at h
        | two i j =>
          cases n with
          | zero => simp [pivotSignature] at h
          | succ n =>
            by_cases hi : i < n + 2
            · by_cases hj : j < n + 1
              · let k : Fin (n + 2) := ⟨i, hi⟩
                let l : Fin (n + 1) := ⟨j, hj⟩
                have hh : pivotSignature (n + 2) A (.two i j :: rest) =
                    if (List.finRange (n + 2)).all (fun x => A x x == 0) &&
                        A k (k.succAbove l) != 0 then
                      pivotSignature n (residualTwo A k l) rest
                    else none := by simp [pivotSignature, hi, hj, k, l]
                rw [hh] at h
                split at h
                · rename_i hguard
                  have hg := Bool.and_eq_true_iff.mp hguard
                  have hdiag i : A i i = 0 :=
                    beq_iff_eq.mp (List.all_eq_true.mp hg.1 i (List.mem_finRange i))
                  have hedge : A k (k.succAbove l) ≠ 0 := by simpa using hg.2
                  have hrec := ih n (by omega) (residualTwo A k l) rest z h
                  rw [residual_two_cast] at hrec
                  exact Or.inr (Or.inr ⟨fun i => by simpa using hdiag i, k, l,
                    by simpa using hedge, hrec⟩)
                · simp at h
              · simp [pivotSignature, hi, hj] at h
            · simp [pivotSignature, hi] at h

/-- The integer checker calculates the signature defined by positive and
negative definite subspaces over the reals. -/
theorem pivot_signature_sound {n : ℕ} (A : Mat ℤ n) (p : List Pivot) (z : ℤ)
    (hs : (A.map (Int.castRingHom ℝ)).IsSymm) (h : pivotSignature n A p = some z) :
    signature (A.map (Int.castRingHom ℝ)).toQuadraticForm' = z :=
  (realizes_iff_signature n _ (fun i j => hs.apply j i) z).mp (pivot_signature_realizes n A p z h)

end D5.S3.Quantum.Schatten.NikiforovS6

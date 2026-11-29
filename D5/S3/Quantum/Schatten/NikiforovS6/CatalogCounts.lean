/- GID: D5/S3/Quantum/Schatten/NikiforovS6/CatalogCounts
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/CatalogCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The checked catalog has 169 eligible cases and 2827 extensions. -/

import D5.S3.Quantum.Schatten.NikiforovS6.AllWitnesses
import Mathlib.Data.List.Chain

/-! Exact counts for the catalog of normalized cores and compatible extensions. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6


set_option maxRecDepth 3000

private def eligible : CoreEvidence → Bool
  | .eligible _ _ _ => true
  | _ => false

private def extensions : CoreEvidence → List ExtensionData
  | .eligible _ _ entries => entries
  | _ => []

private def count (rows : List CatalogRow) : ℕ × ℕ × ℕ × ℕ :=
  let es := rows.flatMap (fun r => extensions r.evidence)
  (rows.length, (rows.filter (fun r => eligible r.evidence)).length,
    (es.filter (fun e => e.tests.isEmpty)).length, (es.filter (fun e => !e.tests.isEmpty)).length)

private theorem count_B00 : count rowsB00 = (18, 0, 0, 0) := by
  decide

private theorem count_B01 : count rowsB01 = (18, 1, 1, 0) := by
  decide

private theorem count_B02 : count rowsB02 = (18, 0, 0, 0) := by
  decide

private theorem count_B03 : count rowsB03 = (18, 0, 0, 0) := by
  decide

private theorem count_B04 : count rowsB04 = (13, 6, 0, 146) := by
  decide

private theorem count_B05 : count rowsB05 = (10, 7, 1, 141) := by
  decide

private theorem count_B06 : count rowsB06 = (18, 3, 0, 68) := by
  decide

private theorem count_B07 : count rowsB07 = (18, 0, 0, 0) := by
  decide

private theorem count_B08 : count rowsB08 = (18, 0, 0, 0) := by
  decide

private theorem count_B09 : count rowsB09 = (12, 5, 0, 136) := by
  decide

private theorem count_B10 : count rowsB10 = (11, 5, 0, 129) := by
  decide

private theorem count_B11 : count rowsB11 = (18, 6, 1, 111) := by
  decide

private theorem count_B12 : count rowsB12 = (18, 9, 2, 121) := by
  decide

private theorem count_B13 : count rowsB13 = (18, 8, 1, 120) := by
  decide

private theorem count_B14 : count rowsB14 = (18, 6, 1, 111) := by
  decide

private theorem count_B15 : count rowsB15 = (18, 11, 0, 95) := by
  decide

private theorem count_B16 : count rowsB16 = (18, 2, 0, 18) := by
  decide

private theorem count_B17 : count rowsB17 = (17, 5, 0, 139) := by
  decide

private theorem count_B18 : count rowsB18 = (7, 5, 0, 135) := by
  decide

private theorem count_B19 : count rowsB19 = (18, 9, 0, 124) := by
  decide

private theorem count_B20 : count rowsB20 = (18, 8, 0, 74) := by
  decide

private theorem count_B21 : count rowsB21 = (18, 7, 0, 132) := by
  decide

private theorem count_B22 : count rowsB22 = (18, 8, 0, 133) := by
  decide

private theorem count_B23 : count rowsB23 = (18, 10, 0, 135) := by
  decide

private theorem count_B24 : count rowsB24 = (15, 9, 0, 125) := by
  decide

private theorem count_B25 : count rowsB25 = (18, 5, 0, 45) := by
  decide

private theorem count_B26 : count rowsB26 = (18, 5, 0, 112) := by
  decide

private theorem count_B27 : count rowsB27 = (18, 5, 0, 109) := by
  decide

private theorem count_B28 : count rowsB28 = (18, 6, 0, 86) := by
  decide

private theorem count_B29 : count rowsB29 = (18, 8, 0, 124) := by
  decide

private theorem count_B30 : count rowsB30 = (18, 4, 2, 33) := by
  decide

private theorem count_B31 : count rowsB31 = (18, 2, 0, 52) := by
  decide

private theorem count_B32 : count rowsB32 = (9, 4, 1, 63) := by
  decide


private def addCounts (x y : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

private theorem count_append (a b : List CatalogRow) :
    count (a ++ b) = addCounts (count a) (count b) := by
  simp [count, addCounts, List.filter_append]

/-- There are 544 normalized core representatives, of which 169 are eligible.
The eligible cases have 10 deficient sign classes and 2817 strict separators. -/
theorem catalog_counts : count catalog = (544, 169, 10, 2817) := by
  simp only [catalog, count_append,
    count_B00, count_B01, count_B02, count_B03, count_B04, count_B05,
    count_B06, count_B07, count_B08, count_B09, count_B10, count_B11,
    count_B12, count_B13, count_B14, count_B15, count_B16, count_B17,
    count_B18, count_B19, count_B20, count_B21, count_B22, count_B23,
    count_B24, count_B25, count_B26, count_B27, count_B28, count_B29,
    count_B30, count_B31, count_B32]
  decide

private def increasingFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: tail => decide (a < b) && increasingFrom b tail

private theorem isChain_of_increasing (a : ℕ) (tail : List ℕ)
    (h : increasingFrom a tail = true) : (a :: tail).IsChain (· < ·) := by
  induction tail generalizing a with
  | nil => exact List.isChain_singleton a
  | cons b tail ih =>
    have h' := Bool.and_eq_true_iff.mp h
    exact List.isChain_cons_cons.mpr ⟨of_decide_eq_true h'.1, ih b h'.2⟩

private def increasing : List ℕ → Bool
  | [] => true
  | a :: tail => increasingFrom a tail

private theorem distinct_of_increasing (codes : List ℕ) (h : increasing codes = true) :
    codes.Nodup := by
  cases codes with
  | nil => exact List.nodup_nil
  | cons a tail =>
    exact (List.isChain_iff_pairwise.mp (isChain_of_increasing a tail h)).nodup

/-- Every listed representative has a different core code. -/
theorem catalog_core_codes_distinct : (catalog.map CatalogRow.code).Nodup := by
  apply distinct_of_increasing
  decide

end D5.S3.Quantum.Schatten.NikiforovS6

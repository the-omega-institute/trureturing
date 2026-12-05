/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15Units8Size3
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderEight/Second3.check15_8_size3_second3; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15Units8Size3.rows3_exact
   digest: Exact cover lists for the order-eight first-triple checks. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEightCovers

/-! The balanced covers with a first triple at order eight and length fifteen. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

namespace OrderEight

private def rows2 : List (List (List ℕ × List ℕ)) := [
  [([1, 2], [11]), ([3, 4], [15]), ([5, 6, 8], [13, 14]), ([7, 12], [9, 10])]]

private theorem rows2_exact : (rows 2).Perm rows2 := by
  decide +kernel

def rows3 : List (List (List ℕ × List ℕ)) := [
  [([1, 3], [12]), ([2, 4], [14]), ([5, 6, 9], [13, 15]), ([7, 11], [8, 10])],
  [([1, 3], [12]), ([2, 5], [15]), ([4, 6, 9], [13, 14]), ([7, 11], [8, 10])]]

theorem rows3_exact : (rows 3).Perm rows3 := by
  decide +kernel

def rows4 : List (List (List ℕ × List ℕ)) := [
  [([1, 4], [13]), ([2, 5], [15]), ([3, 6, 9], [12, 14]), ([7, 11], [8, 10])],
  [([1, 4], [13]), ([2, 5], [15]), ([3, 6, 8], [11, 14]), ([7, 12], [9, 10])],
  [([1, 4], [13]), ([2, 5], [15]), ([3, 6, 7], [10, 14]), ([8, 12], [9, 11])]]

theorem rows4_exact : (rows 4).Perm rows4 := by
  decide +kernel

def rows5 : List (List (List ℕ × List ℕ)) := [
  [([1, 5], [14]), ([2, 3], [13]), ([4, 6, 9], [12, 15]), ([7, 11], [8, 10])],
  [([1, 5], [14]), ([2, 3], [13]), ([4, 6, 8], [11, 15]), ([7, 12], [9, 10])],
  [([1, 5], [14]), ([2, 3], [13]), ([4, 6, 7], [10, 15]), ([8, 12], [9, 11])],
  [([1, 5], [14]), ([2, 6, 9], [12, 13]), ([3, 4], [15]), ([7, 11], [8, 10])],
  [([1, 5], [14]), ([2, 6, 8], [11, 13]), ([3, 4], [15]), ([7, 12], [9, 10])],
  [([1, 5], [14]), ([2, 6, 7], [10, 13]), ([3, 4], [15]), ([8, 12], [9, 11])]]

theorem rows5_exact : (rows 5).Perm rows5 := by
  decide +kernel

def rows6 : List (List (List ℕ × List ℕ)) := [
  [([1, 6], [15]), ([2, 3], [13]), ([4, 5, 9], [12, 14]), ([7, 11], [8, 10])],
  [([1, 6], [15]), ([2, 3], [13]), ([4, 5, 8], [11, 14]), ([7, 12], [9, 10])],
  [([1, 6], [15]), ([2, 3], [13]), ([4, 5, 7], [10, 14]), ([8, 12], [9, 11])],
  [([1, 6], [15]), ([2, 4], [14]), ([3, 5, 9], [12, 13]), ([7, 11], [8, 10])],
  [([1, 6], [15]), ([2, 4], [14]), ([3, 5, 8], [11, 13]), ([7, 12], [9, 10])],
  [([1, 6], [15]), ([2, 4], [14]), ([3, 5, 7], [10, 13]), ([8, 12], [9, 11])]]

theorem rows6_exact : (rows 6).Perm rows6 := by
  decide +kernel

-- The five nonempty shards exhaust the 18 distinct signed covers.
private theorem rows_total :
    ((List.range' 2 5).flatMap rows).length = 18 ∧
    ((List.range' 2 5).flatMap rows).Nodup := by
  change (rows 2 ++ (rows 3 ++ (rows 4 ++ (rows 5 ++ rows 6)))).length = 18 ∧
    (rows 2 ++ (rows 3 ++ (rows 4 ++ (rows 5 ++ rows 6)))).Nodup
  have all := (rows2_exact.append (rows3_exact.append (rows4_exact.append
    (rows5_exact.append rows6_exact))))
  have unique : (rows2 ++ (rows3 ++ (rows4 ++ (rows5 ++ rows6)))).Nodup := by decide
  exact ⟨all.length_eq.trans (by decide), all.symm.nodup unique⟩

end OrderEight

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

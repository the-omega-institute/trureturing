/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisOnsetComplementary
   generality: I
   mirror-B: none(waiver:covered-by-six-axis-sharp-onset-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisSharpOnset.physical_step120_from_iff; instance=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisOnsetComplementary.masks
   digest: Complementary rows of different parity certify a constant gap of one. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetDisjointGrid
namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetComplementary

open Finset FourAxisOddRadiusOnset FiniteOddRadiusOnset ParityScoreRounding
open SixAxisStructuralArguments

private structure Certificate where
  id : ℕ
  masks : List ℕ
  evenMask : ℕ
  oddMask : ℕ
  onset : ℕ
  realLabels : Fin 6 → ℤ
  gridLabels : Fin 6 → ℤ
  deriving DecidableEq

private def row (mask : ℕ) : Finset (Fin 6) :=
  univ.filter fun i => mask.testBit i.val

private def cover (c : Certificate) : Finset (Finset (Fin 6)) :=
  c.masks.toFinset.image row

private def certificates : List Certificate := [
  ⟨392, [60, 58, 54, 49, 14, 9, 5, 3], 60, 49, 5, ![4, 2, 2, 2, 1, 1], ![5, 3, 3, 3, 3, 1]⟩,
  ⟨393, [58, 54, 49, 14, 9, 5, 3], 58, 49, 5, ![5, 3, 2, 2, 1, 1], ![5, 5, 1, 1, 1, 1]⟩,
  ⟨394, [54, 49, 14, 9, 5, 3], 54, 49, 5, ![5, 3, 2, 2, 1, 1], ![5, 5, 1, 1, 1, 1]⟩,
  ⟨460, [60, 58, 49, 41, 38, 25, 22, 14, 5, 3], 60, 49, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 1, 1, 1]⟩,
  ⟨461, [58, 49, 41, 38, 25, 22, 14, 5, 3], 58, 49, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 1, 1, 1]⟩,
  ⟨463, [60, 58, 41, 38, 25, 22, 14, 5, 3], 60, 41, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 3, 1, 1]⟩,
  ⟨464, [58, 41, 38, 25, 22, 14, 5, 3], 58, 41, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 3, 1, 1]⟩,
  ⟨466, [60, 58, 38, 25, 22, 14, 5, 3], 60, 38, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 3, 1, 1]⟩,
  ⟨467, [58, 38, 25, 22, 14, 5, 3], 58, 38, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 3, 1, 1]⟩,
  ⟨469, [60, 58, 49, 41, 25, 22, 14, 5, 3], 60, 49, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 1, 1, 1]⟩,
  ⟨470, [58, 49, 41, 25, 22, 14, 5, 3], 58, 49, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 1, 1, 1]⟩,
  ⟨472, [60, 58, 41, 25, 22, 14, 5, 3], 60, 41, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 3, 1, 1]⟩,
  ⟨473, [58, 41, 25, 22, 14, 5, 3], 58, 41, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 3, 1, 1]⟩,
  ⟨486, [60, 58, 54, 49, 41, 25, 14, 5, 3], 60, 49, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 1, 1, 1]⟩,
  ⟨487, [58, 54, 49, 41, 25, 14, 5, 3], 58, 49, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 1, 1, 1]⟩,
  ⟨552, [60, 50, 49, 42, 41, 38, 37, 26, 25, 22, 21, 14, 13, 3], 60, 50, 3, ![2, 2, 1, 1, 1, 1], ![3, 3, 3, 1, 1, 1]⟩,
  ⟨554, [60, 49, 42, 41, 38, 37, 26, 25, 22, 21, 14, 13, 3], 60, 49, 3, ![2, 2, 1, 1, 1, 1], ![3, 3, 3, 1, 1, 1]⟩,
  ⟨556, [60, 42, 41, 38, 37, 26, 25, 22, 21, 14, 13, 3], 60, 42, 3, ![3, 3, 2, 2, 1, 1], ![3, 3, 3, 3, 1, 1]⟩,
  ⟨558, [60, 49, 41, 38, 37, 26, 25, 22, 21, 14, 13, 3], 60, 49, 3, ![2, 2, 1, 1, 1, 1], ![3, 3, 3, 1, 1, 1]⟩,
  ⟨560, [60, 41, 38, 37, 26, 25, 22, 21, 14, 13, 3], 60, 41, 3, ![3, 3, 2, 2, 1, 1], ![3, 3, 3, 3, 1, 1]⟩,
  ⟨562, [60, 38, 37, 26, 25, 22, 21, 14, 13, 3], 60, 38, 3, ![3, 3, 2, 2, 1, 1], ![3, 3, 3, 3, 1, 1]⟩,
  ⟨564, [60, 49, 41, 37, 26, 25, 22, 21, 14, 13, 3], 60, 49, 3, ![2, 2, 1, 1, 1, 1], ![3, 3, 3, 1, 1, 1]⟩,
  ⟨566, [60, 41, 37, 26, 25, 22, 21, 14, 13, 3], 60, 41, 3, ![3, 3, 2, 2, 1, 1], ![3, 3, 3, 3, 1, 1]⟩,
  ⟨568, [60, 37, 26, 25, 22, 21, 14, 13, 3], 60, 37, 3, ![3, 3, 2, 2, 1, 1], ![3, 3, 3, 3, 1, 1]⟩,
  ⟨572, [60, 58, 49, 41, 38, 37, 25, 22, 21, 14, 13, 3], 60, 49, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 1, 1, 1]⟩,
  ⟨575, [60, 58, 41, 38, 37, 25, 22, 21, 14, 13, 3], 60, 41, 3, ![3, 3, 2, 2, 1, 1], ![3, 3, 3, 3, 1, 1]⟩,
  ⟨578, [60, 58, 38, 37, 25, 22, 21, 14, 13, 3], 60, 38, 3, ![3, 3, 2, 2, 1, 1], ![3, 3, 3, 3, 1, 1]⟩,
  ⟨581, [60, 58, 49, 41, 37, 25, 22, 21, 14, 13, 3], 60, 49, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 1, 1, 1]⟩,
  ⟨584, [60, 58, 41, 37, 25, 22, 21, 14, 13, 3], 60, 41, 3, ![3, 3, 2, 2, 1, 1], ![3, 3, 3, 3, 1, 1]⟩,
  ⟨605, [60, 58, 54, 49, 41, 37, 25, 21, 14, 13, 3], 60, 49, 3, ![3, 2, 2, 1, 1, 1], ![3, 3, 3, 1, 1, 1]⟩,
]

private def Verified (c : Certificate) : Prop :=
  let M := cover c
  let S := row c.evenMask
  let T := row c.oddMask
  S ∈ M ∧ Sᶜ ∈ M ∧ T ∈ M ∧ Tᶜ ∈ M ∧ S.card % 2 ≠ T.card % 2 ∧
    (∀ i, 1 ≤ c.realLabels i ∧ c.realLabels i ≤ (c.onset : ℤ)) ∧
    (∀ U ∈ M, 0 ≤ signedAxisScore U c.realLabels) ∧
    (∀ i, parityOK 1 c.onset (c.gridLabels i)) ∧
    (∀ U ∈ M, -2 ≤ signedAxisScore U c.gridLabels)

private instance (c : Certificate) : Decidable (Verified c) := by
  unfold Verified parityOK
  infer_instance

private theorem all_verified : ∀ c ∈ certificates.toFinset, Verified c := by
  decide +kernel

theorem gap_one_for_all_certificates (c : Certificate) (member : c ∈ certificates.toFinset)
    {m : ℕ} (rows : Fin (m + 1) → ↥(cover c)) (complete : Function.Surjective rows) :
    ∀ r ≥ c.onset, r % 2 = 1 → floorGap (cover c) rows r = 1 := by
  obtain ⟨s, sc, t, tc, different, realBox, realRows, gridBox, gridRows⟩ := all_verified c member
  refine gap_one_of_complementary_parities (cover c) rows complete (by decide)
    (row c.evenMask) (row c.oddMask) s sc t tc different c.onset (fun i => (c.realLabels i : ℝ))
    ?_ ?_ c.gridLabels gridBox gridRows
  · intro i
    obtain ⟨lo, hi⟩ := realBox i
    exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
  · intro U hU
    have h := realRows U hU
    have casted : ((signedAxisScore U c.realLabels : ℤ) : ℝ) =
        signedAxisScore U (fun i => (c.realLabels i : ℝ)) := by
      unfold signedAxisScore
      push_cast
      apply sum_congr rfl
      intro i _
      by_cases member : i ∈ U <;> simp [member]
    rw [← casted]
    exact_mod_cast h


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetComplementary

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding
open SixAxisOnset
namespace SixAxisOnsetComplementary

def masks : List (List ℕ) := certificates.map Certificate.masks

private theorem all_starts : certificates.all (fun c => decide (c.onset ≤ 7)) = true := by
  decide +kernel

theorem certifiedMasks : CertifiedMasks masks := by
  intro ms mem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
  intro m rows complete n hn
  have first : c.onset ≤ 7 := of_decide_eq_true (List.all_eq_true.mp all_starts c hc)
  have one := gap_one_for_all_certificates c (List.mem_toFinset.mpr hc) rows complete
  exact (one _ (by omega) (by omega)).trans (one _ (by omega) (by omega)).symm

end SixAxisOnsetComplementary
end D5.S3.Combinatorics.Polycubes.GroupedRounding

/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCertificateEligibility
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finite order filter retains all listings with the required column budget. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisProjectionBudget
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisMembershipMasks
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset

/-! The finite order filter retains all listings with the required column budget. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

namespace SevenEligibility

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open SevenBudget SevenPackedGroup

theorem read_projected (packed : Nat) (keep : Fin 128) :
    projectedBits packed keep.val = projectFold keep.val (List.finRange 7) packed := by
  have axes : List.range 7 = (List.finRange 7).map Fin.val := by decide
  unfold projectedBits projectFold
  rw [axes, List.foldl_map]
  rfl

theorem project_fold_bounded (keep : Nat) (axes : List (Fin 7))
    (packed : Nat) (bound : packed < 2^128) :
    projectFold keep axes packed < 2^128 := by
  induction axes generalizing packed with
  | nil => exact bound
  | cons g tail ih =>
    change projectFold keep tail (if keep.testBit g.val then packed else eraseColumn g packed) < 2^128
    apply ih
    split
    · exact bound
    · exact eraseColumn_bounded g packed bound

theorem packed_seq_eligible {n : Nat} (packed : Nat) (bound : packed < 2^128)
    (rows : Fin (n+1) → Fin 128) (full : univ.image rows = verticesOf packed)
    (axis : Fin 7)
    (flips : ∀ g : Fin 7, (∃ row ∈ verticesOf packed, readMask row g ≠ readMask row axis) →
      (univ.filter fun i : Fin n => readMask (rows i.castSucc) g ≠ readMask (rows i.succ) g).card ≤ 2) :
    let signatures := columnMasks.map (fun column => column &&& packed)
    axisBudgetPasses packed (ordinaryMask signatures axis.val) = true := by
  intro signatures
  let keep : Fin 128 := ⟨ordinaryMask signatures axis.val, by
    unfold ordinaryMask
    exact build_mask_bounded _⟩
  let restrict (row : Fin 128) : Fin 128 := ⟨row.val &&& keep.val, Nat.and_le_right.trans_lt keep.isLt⟩
  have image : univ.image (restrict ∘ rows) = verticesOf (projectedBits packed keep.val) := by
    rw [← image_image, full, read_projected]
    ext a
    rw [mem_image, mem_vertices, project_exact packed bound keep a]
    constructor
    · rintro ⟨b, present, eq⟩
      exact ⟨b, (mem_vertices _ _).mp present, congrArg Fin.val eq⟩
    · rintro ⟨b, set, eq⟩
      exact ⟨b, (mem_vertices _ _).mpr set, Fin.ext eq⟩
  have pbound : projectedBits packed keep.val < 2^128 := by
    rw [read_projected]; exact project_fold_bounded _ _ _ bound
  apply packed_budget_sound (restrict ∘ rows) packed keep pbound image
  · intro g active
    have different := representative_mask_sound packed bound axis g active
    obtain ⟨row, bit, distinct⟩ := different
    have contra : readMask row g ≠ readMask row axis := Ne.symm distinct
    have h := flips g ⟨row, (mem_vertices _ _).mpr bit, contra⟩
    have changesEq :
        (univ.filter (fun i : Fin n => readMask ((restrict ∘ rows) i.castSucc) g ≠
          readMask ((restrict ∘ rows) i.succ) g)) =
        univ.filter (fun i : Fin n => readMask (rows i.castSucc) g ≠ readMask (rows i.succ) g) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [mem_univ, true_and, Function.comp_apply, readMask, restrict, Nat.testBit_and,
        show keep.val.testBit g.val = true from active, Bool.and_true]
    rwa [changesEq]
  · intro g inactive i
    simp only [Function.comp_apply, readMask, restrict, Nat.testBit_and,
      show keep.val.testBit g.val = false from inactive, Bool.and_false]

theorem varying_implies_certificate (family : Nat) (axis : Fin 7)
    (passed : compactValid family = true)
    (varies : let packed := minimalPacked family
      let pattern := (columnMasks.map (fun c => c &&& packed))[axis.val]!
      pattern ≠ 0 ∧ pattern ≠ packed)
    (eligible : let packed := minimalPacked family
      let signatures := columnMasks.map (fun c => c &&& packed)
      axisBudgetPasses packed (ordinaryMask signatures axis.val) = true) :
    certificate (minimalPacked family) (unpackRows 128 (minimalPacked family)) axis.val = true := by
  dsimp only at varies eligible
  let packed := minimalPacked family
  let signatures := columnMasks.map (fun c => c &&& packed)
  let pending := (List.range 7).filter fun g =>
    signatures[g]! != 0 && signatures[g]! != packed &&
      axisBudgetPasses packed (ordinaryMask signatures g)
  have selected : axis.val ∈ pending := by
    apply List.mem_filter.mpr
    simp [List.mem_range.mpr axis.isLt, signatures, packed, varies.1, varies.2, eligible]
  have nonempty : pending.isEmpty = false := by
    cases xs : pending with
    | nil => simp [xs] at selected
    | cons a as => rfl
  change (if pending.isEmpty then true else
    pending.all (fun g => certificate packed (unpackRows 128 packed) g)) = true at passed
  rw [nonempty] at passed
  exact List.all_eq_true.mp passed axis.val selected

end SevenEligibility
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

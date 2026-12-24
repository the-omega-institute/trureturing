/- GID: D5/S3/Arith/FiniteFields/ProjectiveSidon19
   generality: I
   mirror-B: D5/B/S3/Arith/FiniteFields/ProjectiveSidon19
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Field.ZMod, mathlib/module/Mathlib.Data.Finset.Powerset]
   utility: kind=checker; basis=terminal=gid:D5/S3/Arith/FiniteFields/ProjectiveSidon19.result; instance=D5/S3/Arith/FiniteFields/ProjectiveSidon19.certificate_valid; result=D5/S3/Arith/FiniteFields/ProjectiveSidon19.result
   digest: The largest affine projective 2-Sidon set over the field with nineteen elements has size six. -/

import D5.S3.Arith.FiniteFields.ProjectiveSidon
import Mathlib.Algebra.Field.ZMod

/-! # Projective 2-Sidon sets in the affine line over the field with nineteen elements

This is the affine case `q = 19`, `h = 2` of
[Nagy and Weiner, Problem 6.4](https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4).
The lower bound checks the six-element set against all admissible normalized
coefficient triples. The upper bound finds three distinct solution pairs in
every seven-element set containing zero and one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.FiniteFields.ProjectiveSidon19

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private abbrev F := ZMod 19

/-- The affine projective 2-Sidon property over the field with nineteen elements. -/
def IsProjectiveTwoSidon (s : Finset (ZMod 19)) : Prop :=
  ProjectiveSidon.IsProjectiveTwoSidon s

open ProjectiveSidon (rejects card_le_of_certificate checkGood checkGood_sound)

private def remaining : List F := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]

private theorem remaining_univ :
    (remaining : Multiset F) = (((Finset.univ : Finset F).erase 0).erase 1).val := by
  decide +kernel

private theorem all_take_drop {α : Type*} (xs : List α) (p : α → Bool)
    (offset count : Nat)
    (hChunk : ((xs.drop offset).take count).all p = true)
    (hRest : (xs.drop (offset + count)).all p = true) :
    (xs.drop offset).all p = true := by
  have hSplit : (xs.drop offset).take count ++ xs.drop (offset + count) = xs.drop offset := by
    rw [← List.drop_drop (i := count) (j := offset) (l := xs), List.take_append_drop]
  calc
    (xs.drop offset).all p = ((xs.drop offset).take count ++ xs.drop (offset + count)).all p :=
      congrArg (fun ys => ys.all p) hSplit.symm
    _ = true := by rw [List.all_append, hChunk, hRest] <;> rfl

section

-- Check one chunk at a time to limit concurrent kernel evaluation.
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000

-- There are Nat.choose 17 5 = 6188 candidates, with 44 after the twelve full chunks.
private theorem certificate_chunk_0 :
    (((remaining.sublistsLen 5).take 512).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

private theorem certificate_chunk_512 :
    ((((remaining.sublistsLen 5).drop 512).take 512).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

private theorem certificate_chunk_1024 :
    ((((remaining.sublistsLen 5).drop 1024).take 512).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

private theorem certificate_chunk_1536 :
    ((((remaining.sublistsLen 5).drop 1536).take 512).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

private theorem certificate_chunk_2048 :
    ((((remaining.sublistsLen 5).drop 2048).take 512).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

private theorem certificate_chunk_2560 :
    ((((remaining.sublistsLen 5).drop 2560).take 512).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

private theorem certificate_chunk_3072 :
    ((((remaining.sublistsLen 5).drop 3072).take 512).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

private theorem certificate_chunk_3584 :
    ((((remaining.sublistsLen 5).drop 3584).take 512).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

private theorem certificate_chunk_4096 :
    ((((remaining.sublistsLen 5).drop 4096).take 512).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

private theorem certificate_chunk_4608 :
    ((((remaining.sublistsLen 5).drop 4608).take 512).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

private theorem certificate_chunk_5120 :
    ((((remaining.sublistsLen 5).drop 5120).take 512).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

private theorem certificate_chunk_5632 :
    ((((remaining.sublistsLen 5).drop 5632).take 512).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

-- Check the entire remaining tail, without truncation.
private theorem certificate_tail :
    (((remaining.sublistsLen 5).drop 6144).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

private theorem certificate_valid :
    ((remaining.sublistsLen 5).all fun l => rejects (0 :: 1 :: l)) = true := by
  let candidates := remaining.sublistsLen 5
  let reject := fun l : List F => rejects (0 :: 1 :: l)
  refine all_take_drop candidates reject 0 512 certificate_chunk_0 ?_
  refine all_take_drop candidates reject 512 512 certificate_chunk_512 ?_
  refine all_take_drop candidates reject 1024 512 certificate_chunk_1024 ?_
  refine all_take_drop candidates reject 1536 512 certificate_chunk_1536 ?_
  refine all_take_drop candidates reject 2048 512 certificate_chunk_2048 ?_
  refine all_take_drop candidates reject 2560 512 certificate_chunk_2560 ?_
  refine all_take_drop candidates reject 3072 512 certificate_chunk_3072 ?_
  refine all_take_drop candidates reject 3584 512 certificate_chunk_3584 ?_
  refine all_take_drop candidates reject 4096 512 certificate_chunk_4096 ?_
  refine all_take_drop candidates reject 4608 512 certificate_chunk_4608 ?_
  refine all_take_drop candidates reject 5120 512 certificate_chunk_5120 ?_
  refine all_take_drop candidates reject 5632 512 certificate_chunk_5632 ?_
  exact certificate_tail

end

private def witness : List F := [0, 1, 2, 3, 4, 9]

set_option maxHeartbeats 5000000 in
private theorem witness_valid : checkGood remaining witness = true := by
  decide +kernel

/-- The listed affine set attains the universal upper bound of six. -/
theorem result :
    ({0, 1, 2, 3, 4, 9} : Finset (ZMod 19)).card = 6 ∧
      IsProjectiveTwoSidon ({0, 1, 2, 3, 4, 9} : Finset (ZMod 19)) ∧
      ∀ s : Finset (ZMod 19), IsProjectiveTwoSidon s → s.card ≤ 6 := by
  exact ⟨by decide +kernel, checkGood_sound remaining remaining_univ witness witness_valid,
    card_le_of_certificate remaining 5 remaining_univ certificate_valid⟩

end D5.S3.Arith.FiniteFields.ProjectiveSidon19

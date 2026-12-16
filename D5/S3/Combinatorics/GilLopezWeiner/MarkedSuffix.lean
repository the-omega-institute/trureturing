/- GID: D5/S3/Combinatorics/GilLopezWeiner/MarkedSuffix
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pattern detection after deleting unmarked suffix blocks. -/

import D5.S3.Combinatorics.Permutation.ClassicalPattern213
import OmegaMath.Combinatorics.MarkedSuffix

namespace MarkedSuffix

export Omega.MarkedSuffix (Has1324 Block render marked word Valid oldOnly
  third_low extend_low_triple delete_middle Desc EndsOld render_high_entry unmarked_high
  render_ends_old ends_old_append oldOnly_mono word_filter_sublist word_high_entry
  filter_preserves_pattern low_word_oldOnly_nil oldOnly_render oldSuffix oldOnly_word)

open D5.S3.Combinatorics.Permutation.ClassicalPattern213 (Has213)

/-- Deleting unmarked suffix blocks preserves 1324 avoidance when the old
suffix avoids 213. -/
theorem marked_suffix_deletion (cut : Nat) (bs : List Block) (trail : List Nat)
    (hv : ∀ b ∈ bs, Valid cut b)
    (hd : bs.Pairwise Desc)
    (htrail : ∀ x ∈ trail, x < cut)
    (ha : ¬ Has213 (oldSuffix bs)) :
    (¬ Has1324 (word (bs.filter marked) ++ trail)) ↔
      (¬ Has1324 (word bs ++ trail)) :=
  Omega.MarkedSuffix.marked_suffix_deletion cut bs trail hv hd htrail ha

end MarkedSuffix

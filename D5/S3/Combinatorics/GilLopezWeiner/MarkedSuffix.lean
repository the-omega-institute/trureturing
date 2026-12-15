/- GID: D5/S3/Combinatorics/GilLopezWeiner/MarkedSuffix
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pattern detection after deleting unmarked suffix blocks. -/

import OmegaMath.Combinatorics.MarkedSuffix

namespace MarkedSuffix

export Omega.MarkedSuffix (Has1324 Has213 Block render marked word Valid oldOnly
  third_low extend_low_triple delete_middle Desc EndsOld render_high_entry unmarked_high
  render_ends_old ends_old_append oldOnly_mono word_filter_sublist word_high_entry
  filter_preserves_pattern low_word_oldOnly_nil oldOnly_render oldSuffix oldOnly_word
  marked_suffix_deletion)

end MarkedSuffix

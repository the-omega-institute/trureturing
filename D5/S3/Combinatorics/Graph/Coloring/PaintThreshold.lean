/- GID: D5/S3/Combinatorics/Graph/Coloring/PaintThreshold
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/PaintThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sikora's Question 9.5 has a linear paint threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.PaintLower
import D5.S3.Combinatorics.Graph.Coloring.PaintUpper

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Coloring.PaintGame

/-- Sikora's Question 9.5. The least clique size for which the paint number of
`K_{m,m} ∨ K_k` is `k + 2` lies between `m - 2` and `42 * m`. These bounds give
linear asymptotic order, since `m - 2 ≥ m / 2` for `m ≥ 4`. -/
theorem sikora_question_9_5 (m : ℕ) (hm : 0 < m) :
    ∃ k : ℕ, IsSikoraThreshold m k ∧ m - 2 ≤ k ∧ k ≤ 42 * m := by
  classical
  have upper : paintNumber (sikoraParts m (42 * m)) = 42 * m + 2 :=
    (sikora_paintable_iff_paintNumber_eq m (42 * m) hm).mp
      (PaintUpper.sikora_paintable_upper m hm)
  have existsSuccess : ∃ k : ℕ, paintNumber (sikoraParts m k) = k + 2 :=
    ⟨42 * m, upper⟩
  let k := Nat.find existsSuccess
  have success : paintNumber (sikoraParts m k) = k + 2 := Nat.find_spec existsSuccess
  refine ⟨k, ⟨success, fun _ hj => Nat.find_min' existsSuccess hj⟩, ?_,
    Nat.find_min' existsSuccess upper⟩
  by_contra! tooSmall
  exact sikora_not_paintable m k (by omega)
    ((sikora_paintable_iff_paintNumber_eq m k hm).mpr success)

end D5.S3.Combinatorics.Graph.Coloring.PaintGame

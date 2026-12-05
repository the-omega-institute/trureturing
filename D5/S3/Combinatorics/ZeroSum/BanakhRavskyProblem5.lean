/- GID: D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5
   generality: I
   mirror-B: D5/B/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5.claim; result=D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5.result; claim=D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5.claim
   digest: A decomposable real set of size ten with minimum zero-sum size six. -/

import D5.S3.Combinatorics.ZeroSum.BanakhRavskyConstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.ZeroSum.BanakhRavskyProblem5
open BanakhRavsky

/-- Banakh and Ravsky, Problem 5. -/
def claim : Prop :=
  ∀ D : Finset ℝ, Decomposable D → (z D : ℝ) ≤ (D.card : ℝ) / 2

theorem result : ¬ claim := by
  intro h
  obtain ⟨hDec, hCard, hMin⟩ := (construction (k := 3) (by decide)).2
  have bound := h (AReal 3) hDec
  norm_num [hMin, hCard] at bound

end D5.S3.Combinatorics.ZeroSum.BanakhRavskyProblem5

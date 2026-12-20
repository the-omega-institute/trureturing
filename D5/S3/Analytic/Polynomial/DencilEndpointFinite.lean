/- GID: D5/S3/Analytic/Polynomial/DencilEndpointFinite
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite23.odd_endpoint_minimum_le_23; instance=D5/S3/Analytic/Polynomial/DencilEndpointFinite.degree_5_checked
   digest: Kernel replay of finite odd degrees of Dencil's endpoint conjecture. -/
import D5.S3.Analytic.Polynomial.DencilEndpointStagedBatch

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum


section Replay

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

private theorem degree_5_checked : checkEndpointMinimum 5 8 = true := by
  decide +kernel

private theorem degree_7_checked : checkEndpointMinimum 7 8 = true := by
  decide +kernel

private theorem degree_9_checked : checkEndpointMinimum 9 8 = true := by
  decide +kernel

private theorem degree_11_checked : checkEndpointMinimum 11 8 = true := by
  decide +kernel

private theorem degree_13_checked : checkEndpointMinimum 13 8 = true := by
  decide +kernel

private theorem degree_15_checked : checkEndpointMinimum 15 8 = true := by
  dencil_staged_check 15 8

private theorem degree_17_checked : checkEndpointMinimum 17 8 = true := by
  dencil_staged_check 17 8

private theorem degree_19_checked : checkEndpointMinimum 19 8 = true := by
  dencil_staged_check 19 8

end Replay

/-- Conjecture 24.1 for odd degrees from three through 19 on the full source intervals. -/
theorem odd_endpoint_minimum_le_19 {n : ℕ} {α x : ℝ}
    (hodd : Odd n) (hn₀ : 3 ≤ n) (hn₁ : n ≤ 19)
    (hα : 1 < α) (hα₂ : α ≤ 2) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    (Q α n).eval (-1) ≤ (Q α n).eval x := by
  obtain ⟨k, hk⟩ := hodd
  have cases_n : n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨
      n = 15 ∨ n = 17 ∨ n = 19 := by omega
  rcases cases_n with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cubic_endpoint_minimum hα hα₂ hx₀
  · exact endpoint_minimum_of_check hn₀ degree_5_checked hα hα₂ hx₀ hx₁
  · exact endpoint_minimum_of_check hn₀ degree_7_checked hα hα₂ hx₀ hx₁
  · exact endpoint_minimum_of_check hn₀ degree_9_checked hα hα₂ hx₀ hx₁
  · exact endpoint_minimum_of_check hn₀ degree_11_checked hα hα₂ hx₀ hx₁
  · exact endpoint_minimum_of_check hn₀ degree_13_checked hα hα₂ hx₀ hx₁
  · exact endpoint_minimum_of_check hn₀ degree_15_checked hα hα₂ hx₀ hx₁
  · exact endpoint_minimum_of_check hn₀ degree_17_checked hα hα₂ hx₀ hx₁
  · exact endpoint_minimum_of_check hn₀ degree_19_checked hα hα₂ hx₀ hx₁

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum

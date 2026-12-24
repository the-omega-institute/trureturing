/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateauResidual
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateauResidual
   mirror-E: none(waiver:specified-deficit-ten-three-sample-law)
   anchors: []
   utility: none
   digest: General rational deletion identity, three exact intervening Pell-knot plateaus, and the matched-law chord-slack total-variation difference. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual
open UrnThreeSamplePlateaus

/-- Polynomial deletion identity on all rational coordinates n,k with n>3,
not only the physical integer interior. -/
theorem delete_uniform (n k : ℚ) (hn : 3<n) :
    scaled n k = blend (k/n) (scaled (n-1) (k-1)) (scaled (n-1) k) := by
  have h0 : n≠0 := by linarith
  have h1 : n-1≠0 := by linarith
  have h2 : n-2≠0 := by linarith
  have h3 : n-3≠0 := by linarith
  have h4 : n-1-1≠0 := by linarith
  have h5 : n-1-2≠0 := by linarith
  apply Count3.ext' <;> unfold scaled blend raw c₂ c₃ <;> dsimp <;>
    field_simp [h0,h1,h2,h3,h4,h5] <;> ring

/-- Three explicit positive Pell-knot examples between the original small
and very large unbounded sequence, using the current strong plateau theorem. -/
theorem three_intervening_plateaus :
    ∀ n ∈ ([54707,769285,8255227] : List ℕ),
      ∃ x, UrnHull n x ∧ UrnHull (n-1) x ∧
        (∀ y, UrnHull n y → tv target x≤tv target y) ∧
        (∀ y, UrnHull (n-1) y → tv target x≤tv target y) := by
  intro n h
  simp at h
  rcases h with rfl | rfl | rfl
  · obtain ⟨x,h₁,h₂,h₃,h₄,_,_⟩ := plateau_at_knot_strong 35427 19278 (by decide) (by decide) (by decide) (by decide) (by norm_num [knotPoly])
    exact ⟨x,h₁,h₂,h₃,h₄⟩
  · obtain ⟨x,h₁,h₂,h₃,h₄,_,_⟩ := plateau_at_knot_strong 498190 271093 (by decide) (by decide) (by decide) (by decide) (by norm_num [knotPoly])
    exact ⟨x,h₁,h₂,h₃,h₄⟩
  · obtain ⟨x,h₁,h₂,h₃,h₄,_,_⟩ := plateau_at_knot_strong 5346110 2909115 (by decide) (by decide) (by decide) (by decide) (by norm_num [knotPoly])
    exact ⟨x,h₁,h₂,h₃,h₄⟩

/-- When both laws match the target's zero and one coordinates, the exact
improvement in TV equals the entire chord slack of the worse law. -/
theorem exact_chord_tv_gap (S B : ℚ) (x y : Count3)
    (hx : mass x=1) (hy : mass y=1)
    (x₀ : x.p₀=target.p₀) (y₀ : y.p₀=target.p₀)
    (x₁ : x.p₁=target.p₁) (y₁ : y.p₁=target.p₁)
    (x₃ : 0≤x.p₃) (y₃ : 0≤y.p₃) (hs : 1<S) (hz : eval S B y=0) :
    tv target x-tv target y = -eval S B x := by
  rw [tv_match_first S B x hx x₀ x₁ x₃ hs,
      tv_match_first S B y hy y₀ y₁ y₃ hs, hz]
  ring

#print axioms delete_uniform
#print axioms three_intervening_plateaus
#print axioms exact_chord_tv_gap
end D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual

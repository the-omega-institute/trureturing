/- GID: D5/S3/Geometry/AngularReadouts/StarCircuitLowerBound
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarCircuitLowerBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The size-preserving permanent projection transfers the imported superpolynomial lower bound to the rational alternating-star slot family. -/
import D5.S3.Geometry.AngularReadouts.StarCutPermanent
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.StarCircuitLowerBound
open FreeSlotPolynomial StarCutPermanent StarCutProjection DiagonalSlotRooks RootedStarCuts
open AlternatingStarColoring FixedSlotColoring MvPolynomial
set_option autoImplicit false

/-- The size transfer holds for every fixed ordering of the gadget edges. -/
theorem computes_permanent {k m s : ℕ} (q : Fin m ≃ Index (boardEdges k)) :
    let es := ordered q (ends (boardEdges k))
    Statement.Computes (unrestricted (3*(spokes es).length) (compile threeSlot (spokes es))) s →
      Statement.Computes (Statement.perm ℚ k) s := by
  classical
  dsimp only
  intro h
  obtain ⟨σ,choices,eval⟩ := generic_projection q
  have mapVar (p) : ∃ v : (Fin k × Fin k) ⊕ ℚ, OmegaMatching.leaf v = σ p := by
    rcases choices p with ⟨r,_,hr⟩|⟨j,hj⟩
    · exact ⟨.inr r,hr.symm⟩
    · exact ⟨.inl j,hj.symm⟩
  choose ρ hρ using mapVar
  have projected := OmegaMatching.computes_project ρ h
  rw [show OmegaMatching.leaf ∘ ρ = σ from funext hρ,← aeval_eq_bind₁,eval] at projected
  exact projected

noncomputable def order (k : ℕ) := (Fintype.equivFin (Index (boardEdges k))).symm
noncomputable def edges (k : ℕ) := ordered (order k) (ends (boardEdges k))
noncomputable def family : Statement.Family ℚ where
  vars k := Frame (edges k) × Name
  poly k := unrestricted _ (compile threeSlot (spokes (edges k)))

theorem frame_bound (k : ℕ) : 3*(spokes (edges k)).length ≤ 6*(8*k^3+5*k^2+k) :=
  frames (order k)

/-- The exponent uses the board order k; its rational coefficient is 1 / 2,560,000. -/
theorem lower_bound : ∃ k₀, ∀ k ≥ k₀, ∀ s, Statement.Computes (family.poly k) s →
    Statement.Beyond (1 / 1600 ^ 2) k s := by
  obtain ⟨k₀,h⟩ := OmegaMatching.rationalPermanentFixed
  exact ⟨k₀,fun k hk s hs => h k hk s (computes_permanent (order k) hs)⟩

theorem not_vp : family ∉ Statement.VP ℚ := by
  rintro ⟨d,hd⟩
  obtain ⟨k₀,h⟩ := lower_bound
  obtain ⟨k,hk,tooSmall⟩ := Paper.exists_beyond_poly (c := (1:ℝ) / 1600^2) (by norm_num) k₀ d
  exact tooSmall (h k hk _ (hd k).2.2)

end D5.S3.Geometry.AngularReadouts.StarCircuitLowerBound

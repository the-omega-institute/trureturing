/- GID: D5/S3/Geometry/AngularReadouts/PrimitiveRayCircuitBound
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PrimitiveRayCircuitBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For every directed palette the rational primitive-ray family lies in VNP outside VP, with a common index threshold for the exact circuit-size lower bound inherited from the permanent. -/
import D5.S3.Geometry.AngularReadouts.PrimitiveGateReduction
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.PrimitiveRayCircuitBound
open FreeSlotPolynomial TwoSlotDifferenceClasses TwoSlotReturnBlock MvPolynomial
set_option autoImplicit false

noncomputable def family (a b : Name) : Statement.Family ℚ where
  vars k := Fin (TwoSlotReturnRook.frames k) × Bool
  poly k := aeval (TwoSlotOrbit.labels a b (X (R:=ℚ)))
    (PrimitiveGateReduction.polynomial (TwoSlotReturnRook.frames k) (TwoSlotReturnRook.windows k))

theorem member (a b : Name) (distinct : a≠b) : family a b ∈ Statement.VNP ℚ := by
  have same : family a b=TwoSlotReturnRook.family a b := by
    unfold family TwoSlotReturnRook.family TwoSlotReturnRook.polynomial
    simp only [TwoSlotReturnRook.windows,TwoSlotReturnRecords.compile,TwoSlotReturnRook.frames,
      PrimitiveGateReduction.guarded]
  rw [same]
  exact TwoSlotReturnRook.member a b distinct

/-- Constants, variables and arithmetic operations all count as gates. The
    projection acts on the existing gate list, with no size increase. -/
theorem size_transfer (a b : Name) (r : Fin 3) (hard : kind a b=directed r) (k s : ℕ)
    (c : Statement.Computes ((family a b).poly k) s) : Statement.Computes (Statement.perm ℚ k) s := by
  let A := Matrix.of (fun i j : Fin k => (X (i,j) : MvPolynomial _ ℚ))
  let σ := TwoSlotReturnRook.compact a b r A
  have choices (p) : ∃ v : (Fin k × Fin k) ⊕ ℚ, OmegaMatching.leaf v=σ p := by
    rcases TwoSlotReturnRook.ordinary a b r A p with ⟨q,eq⟩|⟨i,j,eq⟩
    · exact ⟨.inr q,eq.symm⟩
    · exact ⟨.inl (i,j),eq.symm⟩
  choose ρ hρ using choices
  have projected := OmegaMatching.computes_project ρ c
  have eq : aeval σ ((family a b).poly k)=Statement.perm ℚ k :=
    PrimitiveGateReduction.permanent a b r hard A
  rwa [show OmegaMatching.leaf ∘ ρ=σ from funext hρ,← aeval_eq_bind₁,eq] at projected

theorem lower_bound : ∃ k₀, ∀ k ≥ k₀, ∀ (a b : Name) (r : Fin 3), kind a b=directed r →
    ∀ s, Statement.Computes ((family a b).poly k) s → Statement.Beyond (1 / 1600^2) k s := by
  obtain ⟨k₀,h⟩ := OmegaMatching.rationalPermanentFixed
  exact ⟨k₀,fun k hk a b r hard s c => h k hk s (size_transfer a b r hard k s c)⟩

theorem classification (a b : Name) (r : Fin 3) (hard : kind a b=directed r) :
    family a b ∈ Statement.VNP ℚ \ Statement.VP ℚ := by
  have distinct : a≠b := by
    rintro rfl
    exact (show ∀ a r, kind a a≠directed r by decide +kernel) a r hard
  refine ⟨member a b distinct,?_⟩
  rintro ⟨d,hd⟩
  obtain ⟨k₀,lb⟩ := lower_bound
  obtain ⟨k,hk,small⟩ := Paper.exists_beyond_poly (c := (1:ℝ)/1600^2) (by norm_num) k₀ d
  exact small (lb k hk a b r hard _ (hd k).2.2)

end D5.S3.Geometry.AngularReadouts.PrimitiveRayCircuitBound

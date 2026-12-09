/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPropagatedProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPropagatedProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Global parity propagation reduces the branch parameter without changing any geometric weight. The imported rational permanent bound applies uniformly to the number of clauses remaining after closure. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantObservedCircuit
import D5.S3.Geometry.AngularReadouts.KleinOctantParityClosure

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPropagatedProjection
open KleinOctantParityClosure KleinOctantParityBranches KleinOctantPartialReadings
open KleinOctantMaskedAssignments KleinOctantObservedCircuit ExactOneRookBlocks Nc MvPolynomial
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m) (T : Trace F)

noncomputable def reduced := choosePlan F (unary F T)

theorem fewer : Nat.card (Open (reduced F T)) ≤ Nat.card (Open (plan F T)) := by
  apply Nat.card_le_card_of_injective (f := fun c => ⟨c.val,locally_open F T c.property⟩)
  intro x y h
  exact Subtype.ext (congrArg (fun c : Open (plan F T) => c.val) h)

theorem circuit {V : Type} (W : Fin v → Bool → MvPolynomial V ℚ) (s : ℕ) (hs : 1 ≤ s)
    (gates : ∀ x b, CSize (W x b) s 1) :
    CSize (traceValue F T W) (budget v s (Nat.card (Open (reduced F T)))) v :=
  size_of_excluded F T W s hs gates _ (chart_excluded F T)

theorem obstruction : ∃ n₀ : ℕ, ∀ n≥n₀, ∀ {v m : ℕ} (F : Formula v m) (T : Trace F)
    {V : Type} (W : Fin v → Bool → MvPolynomial V ℚ) (σ : V → (Fin n × Fin n) ⊕ ℚ),
    bind₁ (OmegaMatching.leaf ∘ σ) (traceValue F T W)=Statement.perm ℚ n →
    ∀ s, 1 ≤ s → (∀ x d, CSize (W x d) s 1) →
    Statement.Beyond (1/1600^2) n (budget v s (Nat.card (Open (reduced F T)))) := by
  obtain ⟨n₀,large⟩ := OmegaMatching.rationalPermanentFixed
  refine ⟨n₀,fun n hn {_ _} F T {_} W σ proj s hs hc => large n hn _ ?_⟩
  rw [←proj]
  exact OmegaMatching.computes_project σ (circuit F T W s hs hc).1

end D5.S3.Geometry.AngularReadouts.KleinOctantPropagatedProjection
